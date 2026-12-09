/-!
# LargestRemainder — the largest-remainder (Hamilton) rule, in its strict form

Proportional allocation is usually computed with floating-point
arithmetic and trusted. This file gives the classical
largest-remainder rule — floors first, then the leftover seats one
each to the parties with the largest remainders — a form in which
its three defining guarantees are proved in core Lean 4: the total
comes out exact, every party is at its lower or upper quota, and
the bonus seats really do go to the largest remainders.

## The model

Parties are a list of natural numbers (their votes). For `S` seats
and total `V = Σ votes`, party `v` has exact share `v * S / V`. All
arithmetic is exact integer arithmetic on the scaled share `v * S`
against the total `V`; no rationals and no floating point appear.

* `lowerQuota V S v = (v * S) / V` — the floor of the exact share.
* `shareRem V S v = (v * S) % V` — the remainder of the scaled share.
* `pickMax rems bonus` — the first party, scanning from the head,
  not yet given a bonus whose remainder is largest among the
  unbonused parties. Ties are broken in favour of the earlier party.
* `lrBonus V S votes n` — the bonus list after `n` steps of the
  rule, starting from no bonus seats: each step hands one bonus
  seat to the unbonused party with the largest remainder.
* `lrAlloc V S votes bonus` — every party's lower quota plus its
  bonus seat, if any.

## What is machine-checked

* `leftover_le_countPositive` — the leftover seats after the floor
  stage never outnumber the parties with a positive remainder, so a
  completion inside the quota bounds always exists.
* `lrBonus_sum` — after `n` steps the bonus seats handed out number
  `min n (countPositive V S votes)`: no step is ever wasted, and no
  party ever receives two bonus seats.
* `largestRemainder_total` — with the leftover count set to what
  the floor stage leaves, the allocation hands out exactly `S` seats.
* `largestRemainder_quota` — every party receives its lower quota
  or its upper quota; nothing outside the quota interval is possible.
* `largestRemainder_mono` — if party `j` receives a bonus seat and
  party `k` does not, then `k`'s remainder is no larger than `j`'s:
  the bonus seats go to the largest remainders, and ties are broken
  by list order.

## Honest limits

The file is self-contained (core Lean only, no imports), so the
quota framework — the scaled-share decomposition and the fact that
the leftover never outnumbers the positive remainders — is proved
again here rather than imported from `FairAllocation.lean`. The
theorems assume a positive total vote; a zero total is excluded by
hypothesis, not handled. Ties in the remainders are broken by list
order, which is a choice of this formalization, not a theorem. This
is a formal prototype of the counting rule, not an election system.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace LargestRemainder

/-! ## 1. Quotas, remainders, and counting positive remainders -/

/-- The lower quota: the floor of the exact share `v * S / V`.
    Nat division by zero is zero; every theorem assumes `0 < V`. -/
def lowerQuota (V S v : Nat) : Nat := (v * S) / V

/-- The remainder of the scaled exact share. -/
def shareRem (V S v : Nat) : Nat := (v * S) % V

/-- The upper quota: the ceiling of the exact share. -/
def upperQuota (V S v : Nat) : Nat :=
  if shareRem V S v = 0 then lowerQuota V S v else lowerQuota V S v + 1

/-- How many parties in the list have a positive remainder. -/
def countPositive (V S : Nat) : List Nat → Nat
  | [] => 0
  | v :: t => (if 0 < shareRem V S v then 1 else 0) + countPositive V S t

/-- How many parties have a positive remainder and no bonus seat
    yet. The second list is the bonus list, parallel to the votes. -/
def countUnbonusedPositive (V S : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | v :: vs, b :: bs =>
    (if 0 < shareRem V S v ∧ b = 0 then 1 else 0)
      + countUnbonusedPositive V S vs bs

/-! ## 2. Floor-stage arithmetic: the leftover is bounded by the positive remainders -/

/-- The scaled shares decompose exactly:
    `V * Σ lower quotas + Σ remainders = (Σ votes) * S`. -/
theorem sum_identity (V S : Nat) (l : List Nat) :
    V * (l.map (lowerQuota V S)).sum + (l.map (shareRem V S)).sum = l.sum * S := by
  induction l with
  | nil => simp
  | cons v t ih =>
    have h : V * lowerQuota V S v + shareRem V S v = v * S := Nat.div_add_mod (v * S) V
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.mul_add, Nat.add_mul]
    omega

/-- With no votes at all, every lower quota is zero. -/
theorem floors_sum_eq_zero_of_sum_zero (S : Nat) (l : List Nat) :
    l.sum = 0 → (l.map (lowerQuota 0 S)).sum = 0 := by
  induction l with
  | nil => intro _; rfl
  | cons v t ih =>
    intro h
    have ht : t.sum = 0 := by
      have hsum : (v :: t).sum = v + t.sum := rfl
      omega
    simp [lowerQuota, ih ht]

/-- The floor stage never over-allocates: the lower quotas sum to
    at most the number of seats. -/
theorem floors_le (S : Nat) (l : List Nat) :
    (l.map (lowerQuota l.sum S)).sum ≤ S := by
  rcases Nat.eq_zero_or_pos l.sum with h0 | hpos
  · rw [h0, floors_sum_eq_zero_of_sum_zero S l h0]
    exact Nat.zero_le _
  · have hid := sum_identity l.sum S l
    have hle : l.sum * (l.map (lowerQuota l.sum S)).sum ≤ l.sum * S := by omega
    exact Nat.le_of_mul_le_mul_left hle hpos

/-- The remainders sum to the leftover, scaled by the total. -/
theorem rems_sum_eq (S : Nat) (l : List Nat) :
    (l.map (shareRem l.sum S)).sum
      = l.sum * (S - (l.map (lowerQuota l.sum S)).sum) := by
  have hid := sum_identity l.sum S l
  have hFle := floors_le S l
  have h3 : (l.map (lowerQuota l.sum S)).sum
      + (S - (l.map (lowerQuota l.sum S)).sum) = S := Nat.add_sub_cancel' hFle
  have h4 : l.sum * S = l.sum * (l.map (lowerQuota l.sum S)).sum
      + l.sum * (S - (l.map (lowerQuota l.sum S)).sum) := by
    calc l.sum * S = l.sum * ((l.map (lowerQuota l.sum S)).sum
            + (S - (l.map (lowerQuota l.sum S)).sum)) := by rw [h3]
      _ = l.sum * (l.map (lowerQuota l.sum S)).sum
            + l.sum * (S - (l.map (lowerQuota l.sum S)).sum) :=
          Nat.mul_add _ _ _
  omega

/-- The remainders are together at most `V - 1` per positive one. -/
theorem rems_bound (V S : Nat) (hV : 0 < V) (l : List Nat) :
    (l.map (shareRem V S)).sum ≤ (V - 1) * countPositive V S l := by
  induction l with
  | nil => simp [countPositive]
  | cons v t ih =>
    have hrem : shareRem V S v < V := Nat.mod_lt _ hV
    simp only [List.map_cons, List.sum_cons, countPositive]
    by_cases hr : 0 < shareRem V S v
    · simp only [hr, ite_true]
      have h1 : (V - 1) * (1 + countPositive V S t)
          = (V - 1) + (V - 1) * countPositive V S t := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h1]
      omega
    · have hr0 : shareRem V S v = 0 := Nat.eq_zero_of_not_pos hr
      simp only [hr, ite_false]
      simp only [Nat.zero_add]
      omega

/-- The heart of apportionment: after the floor stage, the leftover
    seats never outnumber the parties with a positive remainder, so
    the upper quota can always be respected. -/
theorem leftover_le_countPositive (S : Nat) (l : List Nat) (hV : 0 < l.sum) :
    S - (l.map (lowerQuota l.sum S)).sum ≤ countPositive l.sum S l := by
  have hR := rems_sum_eq S l
  have hb := rems_bound l.sum S hV l
  by_cases hlt : countPositive l.sum S l
      < S - (l.map (lowerQuota l.sum S)).sum
  · -- If the leftover outnumbered the positive remainders, the
    -- remainders would have to be both too big and too small.
    have hLpos : 0 < S - (l.map (lowerQuota l.sum S)).sum := by omega
    rcases Nat.eq_zero_or_pos (countPositive l.sum S l) with hc0 | hcpos
    · rw [hc0] at hb
      simp at hb
      have hVL : 0 < l.sum * (S - (l.map (lowerQuota l.sum S)).sum) :=
        Nat.mul_pos hV hLpos
      omega
    · have h1 : (l.sum - 1) * countPositive l.sum S l
          < l.sum * countPositive l.sum S l := by
        have h2 : (l.sum - 1) * countPositive l.sum S l + countPositive l.sum S l
            = l.sum * countPositive l.sum S l := by
          have hsub : l.sum - 1 + 1 = l.sum := Nat.sub_add_cancel hV
          calc (l.sum - 1) * countPositive l.sum S l + countPositive l.sum S l
              = ((l.sum - 1) + 1) * countPositive l.sum S l := by
                rw [Nat.add_mul, Nat.one_mul]
            _ = l.sum * countPositive l.sum S l := by rw [hsub]
        omega
      have h2 : l.sum * countPositive l.sum S l
          ≤ l.sum * (S - (l.map (lowerQuota l.sum S)).sum) :=
        Nat.mul_le_mul (Nat.le_refl _) (Nat.le_of_lt hlt)
      omega
  · exact Nat.not_lt.mp hlt

/-! ## 3. Counting unbonused positive remainders -/

/-- The positive remainders are exactly the unbonused positives
    when no bonus seat has been handed out yet. -/
theorem countPositive_eq_countUnbonusedPositive_zero (V S : Nat) (votes : List Nat) :
    countPositive V S votes
      = countUnbonusedPositive V S votes (List.replicate votes.length 0) := by
  induction votes with
  | nil => rfl
  | cons v vs ih =>
    simp only [countPositive, countUnbonusedPositive, List.length_cons,
      List.replicate_succ]
    rw [ih]
    by_cases h : 0 < shareRem V S v <;> simp [h]

/-- If every unbonused party has remainder zero, there is no
    unbonused positive party left. -/
theorem countUnbonusedPositive_eq_zero_of_forall (V S : Nat) (votes bonus : List Nat)
    (h : ∀ (k : Nat), bonus[k]? = some 0 → (votes.map (shareRem V S))[k]? = some 0) :
    countUnbonusedPositive V S votes bonus = 0 := by
  induction votes generalizing bonus with
  | nil => rfl
  | cons v vs ih =>
    cases bonus with
    | nil => rfl
    | cons b bs =>
      have h0 : (if 0 < shareRem V S v ∧ b = 0 then 1 else 0) = 0 := by
        by_cases hb : b = 0
        · have hv := h 0 (by simp [hb])
          simp at hv
          simp [hv]
        · simp [hb]
      simp only [countUnbonusedPositive]
      rw [h0, Nat.zero_add]
      apply ih
      intro k hk
      apply h (k + 1)
      simpa using hk

/-- An unbonused party with a positive remainder contributes at
    least one to the unbonused-positive count. -/
theorem one_le_countUnbonusedPositive_of (V S : Nat) (votes bonus : List Nat)
    (j : Nat) (hj : bonus[j]? = some 0)
    (hpos : ∃ rj, (votes.map (shareRem V S))[j]? = some rj ∧ 0 < rj) :
    1 ≤ countUnbonusedPositive V S votes bonus := by
  induction votes generalizing bonus j with
  | nil => simp at hpos
  | cons v vs ih =>
    cases bonus with
    | nil => simp at hj
    | cons b bs =>
      cases j with
      | zero =>
        obtain ⟨rj, hrj, hlt⟩ := hpos
        have hpos0 : 0 < shareRem V S v := by
          simp at hrj
          omega
        have hb : b = 0 := by simpa using hj
        simp only [countUnbonusedPositive]
        have hterm : (if 0 < shareRem V S v ∧ b = 0 then 1 else 0) = 1 := by
          simp [hpos0, hb]
        rw [hterm]
        omega
      | succ j' =>
        have htail : 1 ≤ countUnbonusedPositive V S vs bs := by
          apply ih bs j'
          · simpa using hj
          · obtain ⟨rj, hrj, hlt⟩ := hpos
            exact ⟨rj, by simpa using hrj, hlt⟩
        simp only [countUnbonusedPositive]
        omega

/-! ## 4. Choosing the largest remainder: `pickMax` and its specification -/

/-- The best unbonused party: scanning from the head, the first
    party not yet given a bonus whose remainder is largest among
    the unbonused parties. Returns its index together with its
    remainder, or `none` when every party already has a bonus.
    Ties are broken in favour of the earlier party. -/
def pickMax : List Nat → List Nat → Option (Nat × Nat)
  | [], _ => none
  | r :: rs, b :: bs =>
    match pickMax rs bs with
    | none => if b = 0 then some (0, r) else none
    | some (j, rj) =>
      if b = 0 ∧ rj < r then some (0, r) else some (j + 1, rj)
  | _, [] => none

/-- What `pickMax` returns: either there is no unbonused party, in
    which case every unbonused party has remainder zero, or it
    returns an unbonused party whose remainder is maximal among
    the unbonused parties. -/
theorem pickMax_spec (rems bonus : List Nat) (hlen : rems.length = bonus.length) :
    (pickMax rems bonus = none ∧
      ∀ (k : Nat), bonus[k]? = some 0 → rems[k]? = some 0)
    ∨ ∃ j rj, pickMax rems bonus = some (j, rj) ∧ j < rems.length ∧
        bonus[j]? = some 0 ∧ rems[j]? = some rj ∧
        ∀ (k : Nat), bonus[k]? = some 0 → ∃ rk, rems[k]? = some rk ∧ rk ≤ rj := by
  induction rems generalizing bonus with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    intro k hk
    cases bonus with
    | nil => simp at hk
    | cons b bs => simp at hlen
  | cons r rs ih =>
    cases bonus with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : rs.length = bs.length := by
        have h1 : (r :: rs).length = (b :: bs).length := hlen
        simp at h1
        exact h1
      rcases ih bs hlen' with ⟨hnone, hzero⟩ | ⟨j, rj, hsome, hjlt, hjb, hjr, hmax⟩
      · by_cases hb : b = 0
        · right
          refine ⟨0, r, ?_, by simp, ?_, ?_, ?_⟩
          · simp [pickMax, hnone, hb]
          · simp [hb]
          · rfl
          · intro k hk
            cases k with
            | zero => exact ⟨r, rfl, Nat.le_refl _⟩
            | succ k' =>
              have hk' : bs[k']? = some 0 := by simpa using hk
              have hz := hzero k' hk'
              exact ⟨0, by simpa using hz, Nat.zero_le _⟩
        · left
          refine ⟨?_, ?_⟩
          · simp [pickMax, hnone, hb]
          · intro k hk
            cases k with
            | zero =>
              have : (b :: bs)[0]? = some b := rfl
              rw [this] at hk
              simp [hb] at hk
            | succ k' =>
              have hk' : bs[k']? = some 0 := by simpa using hk
              have hz := hzero k' hk'
              simpa using hz
      · by_cases hcond : b = 0 ∧ rj < r
        · right
          refine ⟨0, r, ?_, by simp, ?_, rfl, ?_⟩
          · simp [pickMax, hsome, hcond]
          · simp [hcond.1]
          · intro k hk
            cases k with
            | zero => exact ⟨r, rfl, Nat.le_refl _⟩
            | succ k' =>
              have hk' : bs[k']? = some 0 := by simpa using hk
              obtain ⟨rk, hrk, hle⟩ := hmax k' hk'
              exact ⟨rk, by simpa using hrk, Nat.le_trans hle (Nat.le_of_lt hcond.2)⟩
        · right
          refine ⟨j + 1, rj, ?_, ?_, ?_, ?_, ?_⟩
          · simp [pickMax, hsome, hcond]
          · simp
            exact hjlt
          · simpa using hjb
          · simpa using hjr
          · intro k hk
            cases k with
            | zero =>
              have hb0 : b = 0 := by simpa using hk
              have hle : r ≤ rj := Nat.not_lt.mp (fun hlt => hcond ⟨hb0, hlt⟩)
              exact ⟨r, rfl, hle⟩
            | succ k' =>
              have hk' : bs[k']? = some 0 := by simpa using hk
              obtain ⟨rk, hrk, hle⟩ := hmax k' hk'
              exact ⟨rk, by simpa using hrk, hle⟩

/-! ## 5. Bonus-list update lemmas -/

/-- The all-zero bonus list sums to zero. -/
theorem sum_replicate_zero (n : Nat) : (List.replicate n 0).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.zero_add]

/-- Setting one bonus entry from `0` to `1` raises the sum by one. -/
theorem sum_set_one (l : List Nat) (j : Nat) (hj : j < l.length) (h0 : (l[j]'hj) = 0) :
    (l.set j 1).sum = l.sum + 1 := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      have ha : a = 0 := h0
      simp [List.set, ha]
      omega
    | succ j' =>
      have hj' : j' < t.length := by
        have h1 : j' + 1 < (a :: t).length := hj
        simp at h1
        exact h1
      have h0' : (t[j']'hj') = 0 := h0
      simp only [List.set, List.sum_cons]
      rw [ih j' hj' h0']
      omega

/-- Setting one entry to `1` keeps a `0`/`1` list a `0`/`1` list. -/
theorem mem_set_one (l : List Nat) (j : Nat)
    (h01 : ∀ b ∈ l, b = 0 ∨ b = 1) :
    ∀ b ∈ l.set j 1, b = 0 ∨ b = 1 := by
  intro b hb
  rw [List.mem_iff_getElem] at hb
  obtain ⟨k, hk, hkb⟩ := hb
  have hkl : k < l.length := by rw [List.length_set] at hk; exact hk
  rw [List.getElem_set hk] at hkb
  by_cases hkj : j = k
  · subst hkj
    simp at hkb
    exact Or.inr hkb.symm
  · have hkb' : (l[k]'hkl) = b := by
      have h2 := hkb
      simp only [hkj, ite_false] at h2
      exact h2
    have hmem : (l[k]'hkl) ∈ l := List.mem_iff_getElem.mpr ⟨k, hkl, rfl⟩
    have h01k := h01 _ hmem
    rw [hkb'] at h01k
    exact h01k

/-- Facts about the party chosen by `pickMax`, read off from the
    `pickMax` equation. -/
theorem pickMax_some_of_eq (rems bonus : List Nat) (j rj : Nat)
    (hlen : rems.length = bonus.length)
    (hpm : pickMax rems bonus = some (j, rj)) :
    j < rems.length ∧ bonus[j]? = some 0 ∧ rems[j]? = some rj ∧
      ∀ (k : Nat), bonus[k]? = some 0 → ∃ rk, rems[k]? = some rk ∧ rk ≤ rj := by
  rcases pickMax_spec rems bonus hlen with ⟨hnone, _⟩ | ⟨j', rj', hsome, hjlt, hjb, hjr, hmax⟩
  · rw [hpm] at hnone
    simp at hnone
  · have h2 : some (j', rj') = some (j, rj) := by rw [← hsome, hpm]
    have heq : (j', rj') = (j, rj) := Option.some.inj h2
    have hjj : j' = j := congrArg Prod.fst heq
    have hrr : rj' = rj := congrArg Prod.snd heq
    rw [hjj] at hjlt hjb hjr
    rw [hrr] at hjr hmax
    exact ⟨hjlt, hjb, hjr, hmax⟩

/-- If `pickMax` finds no party, every unbonused party has
    remainder zero. -/
theorem pickMax_none_of_eq (rems bonus : List Nat)
    (hlen : rems.length = bonus.length)
    (hpm : pickMax rems bonus = none) :
    ∀ (k : Nat), bonus[k]? = some 0 → rems[k]? = some 0 := by
  rcases pickMax_spec rems bonus hlen with ⟨hnone, hzero⟩ | ⟨j, rj, hsome, _, _, _, _⟩
  · exact hzero
  · rw [hpm] at hsome
    simp at hsome

/-- Handing a bonus seat to an unbonused party with a positive
    remainder drops the unbonused-positive count by exactly one. -/
theorem countUnbonusedPositive_set (V S : Nat) (votes bonus : List Nat)
    (j rj : Nat) (hj : j < votes.length)
    (hb0 : bonus[j]? = some 0)
    (hrj : (votes.map (shareRem V S))[j]? = some rj) (hpos : 0 < rj) :
    countUnbonusedPositive V S votes (bonus.set j 1)
      = countUnbonusedPositive V S votes bonus - 1 := by
  induction votes generalizing bonus j with
  | nil => simp at hj
  | cons v vs ih =>
    cases bonus with
    | nil => simp at hb0
    | cons b bs =>
      cases j with
      | zero =>
        have hv : shareRem V S v = rj := by
          have h0 := hrj
          simp at h0
          exact h0
        have hb : b = 0 := by simpa using hb0
        simp only [countUnbonusedPositive, List.set]
        have h1 : (if 0 < shareRem V S v ∧ (1 : Nat) = 0 then (1 : Nat) else 0) = 0 := by simp
        have h2 : (if 0 < shareRem V S v ∧ b = 0 then (1 : Nat) else 0) = 1 := by
          simp [hv, hb, hpos]
        rw [h1, h2]
        omega
      | succ j' =>
        have hj' : j' < vs.length := by
          have h1 : j' + 1 < (v :: vs).length := hj
          simp at h1
          exact h1
        have hb0' : bs[j']? = some 0 := by simpa using hb0
        have hrj' : (vs.map (shareRem V S))[j']? = some rj := by simpa using hrj
        have hcup : 1 ≤ countUnbonusedPositive V S vs bs :=
          one_le_countUnbonusedPositive_of V S vs bs j' hb0' ⟨rj, hrj', hpos⟩
        simp only [countUnbonusedPositive, List.set]
        rw [ih bs j' hj' hb0' hrj']
        omega

/-! ## 6. The bonus step and its iteration -/

/-- One step of the largest-remainder rule: hand a bonus seat to the
    unbonused party with the largest remainder, if such a party
    exists; otherwise leave the bonus list unchanged. -/
def stepBonus (V S : Nat) (votes bonus : List Nat) : List Nat :=
  match pickMax (votes.map (shareRem V S)) bonus with
  | none => bonus
  | some (j, rj) => if 0 < rj then bonus.set j 1 else bonus

/-- The bonus list after `n` steps, starting from `bonus`. -/
def lrBonusFrom (V S : Nat) (votes bonus : List Nat) : Nat → List Nat
  | 0 => bonus
  | n + 1 => stepBonus V S votes (lrBonusFrom V S votes bonus n)

/-- The bonus list after `n` steps of the largest-remainder rule,
    starting from no bonus seats. -/
def lrBonus (V S : Nat) (votes : List Nat) (n : Nat) : List Nat :=
  lrBonusFrom V S votes (List.replicate votes.length 0) n

/-- One step never changes the length of the bonus list. -/
theorem stepBonus_length (V S : Nat) (votes bonus : List Nat) :
    (stepBonus V S votes bonus).length = bonus.length := by
  cases hpm : pickMax (votes.map (shareRem V S)) bonus with
  | none =>
    have hstep : stepBonus V S votes bonus = bonus := by simp [stepBonus, hpm]
    rw [hstep]
  | some p =>
    obtain ⟨j, rj⟩ := p
    by_cases hrj : 0 < rj
    · have hstep : stepBonus V S votes bonus = bonus.set j 1 := by
        simp [stepBonus, hpm, hrj]
      rw [hstep, List.length_set]
    · have hstep : stepBonus V S votes bonus = bonus := by
        simp [stepBonus, hpm, hrj]
      rw [hstep]

/-- One step keeps a `0`/`1` bonus list a `0`/`1` bonus list. -/
theorem stepBonus_mem01 (V S : Nat) (votes bonus : List Nat)
    (h01 : ∀ b ∈ bonus, b = 0 ∨ b = 1) :
    ∀ b ∈ stepBonus V S votes bonus, b = 0 ∨ b = 1 := by
  intro b hb
  cases hpm : pickMax (votes.map (shareRem V S)) bonus with
  | none =>
    have hstep : stepBonus V S votes bonus = bonus := by simp [stepBonus, hpm]
    rw [hstep] at hb
    exact h01 b hb
  | some p =>
    obtain ⟨j, rj⟩ := p
    by_cases hrj : 0 < rj
    · have hstep : stepBonus V S votes bonus = bonus.set j 1 := by
        simp [stepBonus, hpm, hrj]
      rw [hstep] at hb
      exact mem_set_one bonus j h01 b hb
    · have hstep : stepBonus V S votes bonus = bonus := by
        simp [stepBonus, hpm, hrj]
      rw [hstep] at hb
      exact h01 b hb

/-- One step preserves the balance between handed-out bonus seats
    and parties still waiting with a positive remainder — and it
    either hands out nothing (no positive remainder is left
    unbonused) or exactly one seat. -/
theorem stepBonus_invariant (V S : Nat) (votes bonus : List Nat)
    (hlen : bonus.length = votes.length)
    (hinv : bonus.sum + countUnbonusedPositive V S votes bonus = countPositive V S votes) :
    (stepBonus V S votes bonus).sum + countUnbonusedPositive V S votes (stepBonus V S votes bonus)
      = countPositive V S votes
    ∧ (((stepBonus V S votes bonus).sum = bonus.sum
        ∧ countUnbonusedPositive V S votes bonus = 0)
      ∨ ((stepBonus V S votes bonus).sum = bonus.sum + 1
        ∧ countUnbonusedPositive V S votes (stepBonus V S votes bonus)
          = countUnbonusedPositive V S votes bonus - 1)) := by
  have hlen' : (votes.map (shareRem V S)).length = bonus.length := by simp [hlen]
  cases hpm : pickMax (votes.map (shareRem V S)) bonus with
  | none =>
    have hstep : stepBonus V S votes bonus = bonus := by simp [stepBonus, hpm]
    have hzero := pickMax_none_of_eq _ _ hlen' hpm
    have hcup0 : countUnbonusedPositive V S votes bonus = 0 :=
      countUnbonusedPositive_eq_zero_of_forall V S votes bonus hzero
    rw [hstep]
    exact ⟨hinv, Or.inl ⟨rfl, hcup0⟩⟩
  | some p =>
    obtain ⟨j, rj⟩ := p
    by_cases hrj : 0 < rj
    · have hstep : stepBonus V S votes bonus = bonus.set j 1 := by
        simp [stepBonus, hpm, hrj]
      obtain ⟨hjlt, hjb, hjr, hmax⟩ := pickMax_some_of_eq _ _ j rj hlen' hpm
      have hjv : j < votes.length := by
        have h1 := hjlt
        simp only [List.length_map] at h1
        exact h1
      have hjlen : j < bonus.length := by rw [hlen]; exact hjv
      have hbj : (bonus[j]'hjlen) = 0 := by
        rw [List.getElem?_eq_some_iff] at hjb
        obtain ⟨_, h4⟩ := hjb
        exact h4
      have hsumset : (bonus.set j 1).sum = bonus.sum + 1 :=
        sum_set_one bonus j hjlen hbj
      have hcupset : countUnbonusedPositive V S votes (bonus.set j 1)
          = countUnbonusedPositive V S votes bonus - 1 :=
        countUnbonusedPositive_set V S votes bonus j rj hjv hjb hjr hrj
      have hcup1 : 1 ≤ countUnbonusedPositive V S votes bonus :=
        one_le_countUnbonusedPositive_of V S votes bonus j hjb ⟨rj, hjr, hrj⟩
      rw [hstep, hsumset, hcupset]
      exact ⟨by omega, Or.inr ⟨rfl, rfl⟩⟩
    · have hstep : stepBonus V S votes bonus = bonus := by
        simp [stepBonus, hpm, hrj]
      obtain ⟨hjlt, hjb, hjr, hmax⟩ := pickMax_some_of_eq _ _ j rj hlen' hpm
      have hcup0 : countUnbonusedPositive V S votes bonus = 0 := by
        apply countUnbonusedPositive_eq_zero_of_forall
        intro k hk
        obtain ⟨rk, hrk, hle⟩ := hmax k hk
        have hrj0 : rj = 0 := Nat.eq_zero_of_not_pos hrj
        rw [hrj0] at hle
        have hrk0 : rk = 0 := Nat.eq_zero_of_le_zero hle
        rw [← hrk0]
        exact hrk
      rw [hstep]
      exact ⟨hinv, Or.inl ⟨rfl, hcup0⟩⟩

/-- Steps never change the length of the bonus list. -/
theorem lrBonusFrom_length (V S : Nat) (votes bonus : List Nat) (n : Nat)
    (hlen : bonus.length = votes.length) :
    (lrBonusFrom V S votes bonus n).length = votes.length := by
  induction n generalizing bonus with
  | zero => exact hlen
  | succ n ih =>
    show (stepBonus V S votes (lrBonusFrom V S votes bonus n)).length = votes.length
    rw [stepBonus_length]
    exact ih bonus hlen

/-- Steps keep a `0`/`1` bonus list a `0`/`1` bonus list. -/
theorem lrBonusFrom_mem01 (V S : Nat) (votes bonus : List Nat) (n : Nat)
    (h01 : ∀ b ∈ bonus, b = 0 ∨ b = 1) :
    ∀ b ∈ lrBonusFrom V S votes bonus n, b = 0 ∨ b = 1 := by
  induction n generalizing bonus with
  | zero => exact h01
  | succ n ih =>
    show ∀ b ∈ stepBonus V S votes (lrBonusFrom V S votes bonus n), b = 0 ∨ b = 1
    exact stepBonus_mem01 V S votes (lrBonusFrom V S votes bonus n) (ih bonus h01)

/-- Iterating `stepBonus` one more time from the start is the same
    as iterating from the once-stepped list. -/
theorem lrBonusFrom_succ (V S : Nat) (votes bonus : List Nat) (n : Nat) :
    lrBonusFrom V S votes bonus (n + 1)
      = lrBonusFrom V S votes (stepBonus V S votes bonus) n := by
  induction n generalizing bonus with
  | zero => rfl
  | succ n ih =>
    show stepBonus V S votes (lrBonusFrom V S votes bonus (n + 1))
        = stepBonus V S votes (lrBonusFrom V S votes (stepBonus V S votes bonus) n)
    rw [ih]

/-- After `n` steps, the bonus seats handed out number
    `min (bonus.sum + n) (countPositive V S votes)`: no step is
    ever wasted, and no party ever receives two bonus seats. -/
theorem lrBonusFrom_sum (V S : Nat) (votes bonus : List Nat) (n : Nat)
    (hlen : bonus.length = votes.length)
    (h01 : ∀ b ∈ bonus, b = 0 ∨ b = 1)
    (hinv : bonus.sum + countUnbonusedPositive V S votes bonus = countPositive V S votes) :
    (lrBonusFrom V S votes bonus n).sum = min (bonus.sum + n) (countPositive V S votes) := by
  induction n generalizing bonus with
  | zero =>
    show bonus.sum = min (bonus.sum + 0) (countPositive V S votes)
    omega
  | succ n ih =>
    obtain ⟨hinv', hstep⟩ := stepBonus_invariant V S votes bonus hlen hinv
    have hlen' : (stepBonus V S votes bonus).length = votes.length := by
      rw [stepBonus_length]
      exact hlen
    have h01' : ∀ b ∈ stepBonus V S votes bonus, b = 0 ∨ b = 1 :=
      stepBonus_mem01 V S votes bonus h01
    have hIH := ih (stepBonus V S votes bonus) hlen' h01' hinv'
    rw [lrBonusFrom_succ, hIH]
    rcases hstep with ⟨h0, hcup0⟩ | ⟨h1, _⟩
    · have hsumCP : bonus.sum = countPositive V S votes := by omega
      rw [h0, hsumCP]
      omega
    · rw [h1]
      omega

/-! ## 7. Remainder-monotonicity of the bonus list -/

/-- Remainder-monotone: a bonused party never has a smaller
    remainder than an unbonused one. -/
def MonoBonus (V S : Nat) (votes bonus : List Nat) : Prop :=
  ∀ (j k rj rk : Nat), bonus[j]? = some 1 → bonus[k]? = some 0 →
    (votes.map (shareRem V S))[j]? = some rj →
    (votes.map (shareRem V S))[k]? = some rk → rk ≤ rj

/-- One step preserves remainder-monotonicity: the party that
    receives the new bonus seat has the largest remainder among
    the parties still unbonused. -/
theorem stepBonus_mono (V S : Nat) (votes bonus : List Nat)
    (hlen : bonus.length = votes.length)
    (hmono : MonoBonus V S votes bonus) :
    MonoBonus V S votes (stepBonus V S votes bonus) := by
  intro j k rj rk hb1 hb0 hrj hrk
  have hlen' : (votes.map (shareRem V S)).length = bonus.length := by simp [hlen]
  cases hpm : pickMax (votes.map (shareRem V S)) bonus with
  | none =>
    have hstep : stepBonus V S votes bonus = bonus := by simp [stepBonus, hpm]
    rw [hstep] at hb1 hb0
    exact hmono j k rj rk hb1 hb0 hrj hrk
  | some p =>
    obtain ⟨jstar, rstar⟩ := p
    by_cases hrstar : 0 < rstar
    · have hstep : stepBonus V S votes bonus = bonus.set jstar 1 := by
        simp [stepBonus, hpm, hrstar]
      rw [hstep] at hb1 hb0
      obtain ⟨hjlt, hjb, hjr, hmax⟩ := pickMax_some_of_eq _ _ jstar rstar hlen' hpm
      have hjstarlen : jstar < bonus.length := by
        have h1 := hjlt
        simp only [List.length_map] at h1
        rw [hlen]
        exact h1
      rw [List.getElem?_set] at hb1 hb0
      by_cases hjeq : jstar = j
      · have hrjeq : rj = rstar := by
          have h2 := hrj
          rw [← hjeq] at h2
          rw [hjr] at h2
          exact (Option.some.inj h2).symm
        rw [hrjeq]
        by_cases hkeq : jstar = k
        · simp [hkeq] at hb0
        · have hb0' : bonus[k]? = some 0 := by
            simp only [hkeq, ite_false] at hb0
            exact hb0
          obtain ⟨rk', hrk', hle⟩ := hmax k hb0'
          have hrkeq : rk' = rk := by
            have h2 := hrk
            rw [hrk'] at h2
            exact Option.some.inj h2
          rw [← hrkeq]
          exact hle
      · have hb1' : bonus[j]? = some 1 := by
          simp only [hjeq, ite_false] at hb1
          exact hb1
        by_cases hkeq : jstar = k
        · have hrkeq : rk = rstar := by
            have h2 := hrk
            rw [← hkeq] at h2
            rw [hjr] at h2
            exact (Option.some.inj h2).symm
          rw [hrkeq]
          exact hmono j jstar rj rstar hb1' hjb hrj hjr
        · have hb0' : bonus[k]? = some 0 := by
            simp only [hkeq, ite_false] at hb0
            exact hb0
          exact hmono j k rj rk hb1' hb0' hrj hrk
    · have hstep : stepBonus V S votes bonus = bonus := by
        simp [stepBonus, hpm, hrstar]
      rw [hstep] at hb1 hb0
      exact hmono j k rj rk hb1 hb0 hrj hrk

/-- Steps preserve remainder-monotonicity. -/
theorem lrBonusFrom_mono (V S : Nat) (votes bonus : List Nat) (n : Nat)
    (hlen : bonus.length = votes.length)
    (hmono : MonoBonus V S votes bonus) :
    MonoBonus V S votes (lrBonusFrom V S votes bonus n) := by
  induction n generalizing bonus with
  | zero => exact hmono
  | succ n ih =>
    show MonoBonus V S votes (stepBonus V S votes (lrBonusFrom V S votes bonus n))
    have hlen_n : (lrBonusFrom V S votes bonus n).length = votes.length :=
      lrBonusFrom_length V S votes bonus n hlen
    have hmono_n : MonoBonus V S votes (lrBonusFrom V S votes bonus n) :=
      ih bonus hlen hmono
    exact stepBonus_mono V S votes (lrBonusFrom V S votes bonus n) hlen_n hmono_n

/-- The bonus list has the length of the votes. -/
theorem lrBonus_length (V S : Nat) (votes : List Nat) (n : Nat) :
    (lrBonus V S votes n).length = votes.length :=
  lrBonusFrom_length V S votes (List.replicate votes.length 0) n (by simp)

/-- The bonus list only ever contains `0` and `1`. -/
theorem lrBonus_mem01 (V S : Nat) (votes : List Nat) (n : Nat) :
    ∀ b ∈ lrBonus V S votes n, b = 0 ∨ b = 1 := by
  apply lrBonusFrom_mem01
  intro b hb
  rw [List.mem_replicate] at hb
  exact Or.inl hb.2

/-- After `n` steps the bonus seats handed out number
    `min n (countPositive V S votes)`. -/
theorem lrBonus_sum (V S : Nat) (votes : List Nat) (n : Nat) :
    (lrBonus V S votes n).sum = min n (countPositive V S votes) := by
  have h := lrBonusFrom_sum V S votes (List.replicate votes.length 0) n
    (by simp)
    (by
      intro b hb
      rw [List.mem_replicate] at hb
      exact Or.inl hb.2)
    (by
      rw [sum_replicate_zero, Nat.zero_add,
        countPositive_eq_countUnbonusedPositive_zero])
  rw [sum_replicate_zero, Nat.zero_add] at h
  exact h

/-- The bonus list is remainder-monotone. -/
theorem lrBonus_mono (V S : Nat) (votes : List Nat) (n : Nat) :
    MonoBonus V S votes (lrBonus V S votes n) := by
  apply lrBonusFrom_mono
  · simp
  · intro j k rj rk hb1 hb0 hrj hrk
    exfalso
    rw [List.getElem?_replicate] at hb1
    by_cases hj : j < votes.length
    · simp [hj] at hb1
    · simp [hj] at hb1

/-! ## 8. Bonused parties have positive remainders -/

/-- Bonused parties have a positive remainder, position by
    position. -/
def BonusPositive (V S : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | v :: vs, b :: bs => (b = 1 → 0 < shareRem V S v) ∧ BonusPositive V S vs bs
  | _, _ => False

/-- Handing a bonus seat to an unbonused party with a positive
    remainder keeps every bonused party positive-remaindered. -/
theorem bonusPositive_set (V S : Nat) (votes bonus : List Nat)
    (j rj : Nat) (hj : j < votes.length)
    (hb0 : bonus[j]? = some 0)
    (hrj : (votes.map (shareRem V S))[j]? = some rj) (hpos : 0 < rj)
    (hbp : BonusPositive V S votes bonus) :
    BonusPositive V S votes (bonus.set j 1) := by
  induction votes generalizing bonus j with
  | nil => simp at hj
  | cons v vs ih =>
    cases bonus with
    | nil => simp at hb0
    | cons b bs =>
      cases j with
      | zero =>
        have hv : shareRem V S v = rj := by
          have h0 := hrj
          simp at h0
          exact h0
        simp only [BonusPositive, List.set] at hbp ⊢
        refine ⟨?_, hbp.2⟩
        intro _
        rw [hv]
        exact hpos
      | succ j' =>
        have hj' : j' < vs.length := by
          have h1 : j' + 1 < (v :: vs).length := hj
          simp at h1
          exact h1
        have hb0' : bs[j']? = some 0 := by simpa using hb0
        have hrj' : (vs.map (shareRem V S))[j']? = some rj := by simpa using hrj
        simp only [BonusPositive, List.set] at hbp ⊢
        refine ⟨hbp.1, ih bs j' hj' hb0' hrj' hbp.2⟩

/-- One step keeps every bonused party positive-remaindered. -/
theorem stepBonus_bonusPositive (V S : Nat) (votes bonus : List Nat)
    (hlen : bonus.length = votes.length)
    (hbp : BonusPositive V S votes bonus) :
    BonusPositive V S votes (stepBonus V S votes bonus) := by
  have hlen' : (votes.map (shareRem V S)).length = bonus.length := by simp [hlen]
  cases hpm : pickMax (votes.map (shareRem V S)) bonus with
  | none =>
    have hstep : stepBonus V S votes bonus = bonus := by simp [stepBonus, hpm]
    rw [hstep]
    exact hbp
  | some p =>
    obtain ⟨j, rj⟩ := p
    by_cases hrj : 0 < rj
    · have hstep : stepBonus V S votes bonus = bonus.set j 1 := by
        simp [stepBonus, hpm, hrj]
      rw [hstep]
      obtain ⟨hjlt, hjb, hjr, hmax⟩ := pickMax_some_of_eq _ _ j rj hlen' hpm
      have hjv : j < votes.length := by
        have h1 := hjlt
        simp only [List.length_map] at h1
        exact h1
      exact bonusPositive_set V S votes bonus j rj hjv hjb hjr hrj hbp
    · have hstep : stepBonus V S votes bonus = bonus := by
        simp [stepBonus, hpm, hrj]
      rw [hstep]
      exact hbp

/-- Steps keep every bonused party positive-remaindered. -/
theorem lrBonusFrom_bonusPositive (V S : Nat) (votes bonus : List Nat) (n : Nat)
    (hlen : bonus.length = votes.length)
    (hbp : BonusPositive V S votes bonus) :
    BonusPositive V S votes (lrBonusFrom V S votes bonus n) := by
  induction n generalizing bonus with
  | zero => exact hbp
  | succ n ih =>
    show BonusPositive V S votes (stepBonus V S votes (lrBonusFrom V S votes bonus n))
    have hlen_n : (lrBonusFrom V S votes bonus n).length = votes.length :=
      lrBonusFrom_length V S votes bonus n hlen
    have hbp_n : BonusPositive V S votes (lrBonusFrom V S votes bonus n) :=
      ih bonus hlen hbp
    exact stepBonus_bonusPositive V S votes (lrBonusFrom V S votes bonus n) hlen_n hbp_n

/-- With no bonus seats handed out, every bonused party — there
    is none — trivially has a positive remainder. -/
theorem bonusPositive_replicate_zero (V S : Nat) (votes : List Nat) :
    BonusPositive V S votes (List.replicate votes.length 0) := by
  induction votes with
  | nil => trivial
  | cons v vs ih =>
    simp only [BonusPositive, List.length_cons, List.replicate_succ]
    refine ⟨?_, ih⟩
    intro h
    simp at h

/-- Every bonused party has a positive remainder. -/
theorem lrBonus_bonusPositive (V S : Nat) (votes : List Nat) (n : Nat) :
    BonusPositive V S votes (lrBonus V S votes n) :=
  lrBonusFrom_bonusPositive V S votes (List.replicate votes.length 0) n
    (by simp) (bonusPositive_replicate_zero V S votes)

/-! ## 9. The allocation and quota compliance -/

/-- The largest-remainder allocation: every party's lower quota, plus
    its bonus seat, if any. The second list is the bonus list,
    parallel to the votes. -/
def lrAlloc (V S : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | v :: vs, b :: bs => (lowerQuota V S v + b) :: lrAlloc V S vs bs

/-- The allocation's total is the floors' total plus the bonus
    seats handed out. -/
theorem lrAlloc_sum (V S : Nat) (votes bonus : List Nat)
    (hlen : bonus.length = votes.length) :
    (lrAlloc V S votes bonus).sum
      = (votes.map (lowerQuota V S)).sum + bonus.sum := by
  induction votes generalizing bonus with
  | nil =>
    cases bonus with
    | nil => simp [lrAlloc]
    | cons b bs => simp at hlen
  | cons v vs ih =>
    cases bonus with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = vs.length := by
        have h1 : (b :: bs).length = (v :: vs).length := hlen
        simp at h1
        exact h1
      simp only [lrAlloc, List.map_cons, List.sum_cons]
      rw [ih bs hlen']
      omega

/-- Quota compliance, position by position: every allocated number
    is the party's lower quota or its upper quota. -/
def Within (V S : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | v :: t, a :: as => (a = lowerQuota V S v ∨ a = upperQuota V S v) ∧ Within V S t as
  | _, _ => False

/-- The allocation is quota-compliant at every position, provided
    the bonus list only ever gives seats to parties with a positive
    remainder. -/
theorem lrAlloc_within (V S : Nat) (votes bonus : List Nat)
    (hlen : bonus.length = votes.length)
    (h01 : ∀ b ∈ bonus, b = 0 ∨ b = 1)
    (hbp : BonusPositive V S votes bonus) :
    Within V S votes (lrAlloc V S votes bonus) := by
  induction votes generalizing bonus with
  | nil =>
    cases bonus with
    | nil => trivial
    | cons b bs => simp at hlen
  | cons v vs ih =>
    cases bonus with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = vs.length := by
        have h1 : (b :: bs).length = (v :: vs).length := hlen
        simp at h1
        exact h1
      have hb : b = 0 ∨ b = 1 := h01 b (by simp)
      have h01' : ∀ b' ∈ bs, b' = 0 ∨ b' = 1 := by
        intro b' hb'
        exact h01 b' (by simp [hb'])
      have hbp' : BonusPositive V S vs bs := by
        have h2 := hbp
        simp only [BonusPositive] at h2
        exact h2.2
      have hbp0 : b = 1 → 0 < shareRem V S v := by
        have h2 := hbp
        simp only [BonusPositive] at h2
        exact h2.1
      simp only [lrAlloc, Within]
      refine ⟨?_, ih bs hlen' h01' hbp'⟩
      rcases hb with rfl | rfl
      · left
        simp
      · right
        have hne : shareRem V S v ≠ 0 := Nat.ne_of_gt (hbp0 rfl)
        simp only [upperQuota, hne, ite_false]

/-! ## 10. Headline theorems and worked examples -/

/-- Headline 1: with the leftover count set to what the floor stage
    leaves, the largest-remainder allocation hands out exactly `S` seats. -/
theorem largestRemainder_total (votes : List Nat) (S : Nat) (hV : 0 < votes.sum) :
    (lrAlloc votes.sum S votes
      (lrBonus votes.sum S votes
        (S - (votes.map (lowerQuota votes.sum S)).sum))).sum = S := by
  have h1 : (lrAlloc votes.sum S votes
      (lrBonus votes.sum S votes (S - (votes.map (lowerQuota votes.sum S)).sum))).sum
      = (votes.map (lowerQuota votes.sum S)).sum
        + (lrBonus votes.sum S votes (S - (votes.map (lowerQuota votes.sum S)).sum)).sum :=
    lrAlloc_sum _ _ _ _ (by rw [lrBonus_length])
  have h2 : (lrBonus votes.sum S votes (S - (votes.map (lowerQuota votes.sum S)).sum)).sum
      = min (S - (votes.map (lowerQuota votes.sum S)).sum)
          (countPositive votes.sum S votes) :=
    lrBonus_sum _ _ _ _
  rw [h1, h2]
  have hL := leftover_le_countPositive S votes hV
  have hFle := floors_le S votes
  omega

/-- Headline 2: every party's allocation is its lower quota or its
    upper quota. -/
theorem largestRemainder_quota (votes : List Nat) (S : Nat) :
    Within votes.sum S votes
      (lrAlloc votes.sum S votes
        (lrBonus votes.sum S votes
          (S - (votes.map (lowerQuota votes.sum S)).sum))) :=
  lrAlloc_within votes.sum S votes _
    (by rw [lrBonus_length])
    (lrBonus_mem01 votes.sum S votes _)
    (lrBonus_bonusPositive votes.sum S votes _)

/-- Headline 3: the bonus seats go to the largest remainders — if
    party `j` receives a bonus seat and party `k` does not, then
    `k`'s remainder is no larger than `j`'s. -/
theorem largestRemainder_mono (votes : List Nat) (S : Nat) :
    ∀ (j k rj rk : Nat),
      (lrBonus votes.sum S votes
        (S - (votes.map (lowerQuota votes.sum S)).sum))[j]? = some 1 →
      (lrBonus votes.sum S votes
        (S - (votes.map (lowerQuota votes.sum S)).sum))[k]? = some 0 →
      (votes.map (shareRem votes.sum S))[j]? = some rj →
      (votes.map (shareRem votes.sum S))[k]? = some rk → rk ≤ rj :=
  lrBonus_mono votes.sum S votes _

/-- A worked example: votes 30, 30, 40 for 7 seats give floors
    2, 2, 2 and remainders 10, 10, 80; the single leftover seat
    goes to the third party, whose remainder is largest. The
    list-order rule of `FairAllocation.lean` would instead give it
    to the first party. -/
example : lrAlloc 100 7 [30, 30, 40]
    (lrBonus 100 7 [30, 30, 40] 1) = [2, 2, 3] := by decide

/-- A second example: votes 30, 40, 30 for 7 seats give remainders
    10, 80, 10; the leftover seat goes to the second party. -/
example : lrAlloc 100 7 [30, 40, 30]
    (lrBonus 100 7 [30, 40, 30] 1) = [2, 3, 2] := by decide

#print axioms largestRemainder_total
#print axioms largestRemainder_quota
#print axioms largestRemainder_mono

end LargestRemainder
