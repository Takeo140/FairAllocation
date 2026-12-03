/-!
# DHondt — the d'Hondt (highest-averages) rule, with its monotonicity

Proportional allocation is usually computed with floating-point
arithmetic and trusted. This file gives the classical d'Hondt
method — also called the highest-averages rule or the Jefferson
method — in which the seats are handed out one at a time, each to
the party whose next average `votes / (seats so far + 1)` is
largest, and proves in core Lean 4 what the rule guarantees: the
total comes out exact, the final allocation satisfies the
d'Hondt inequality (no party's next average beats another party's
last average), a party whose votes grow never loses seats, and
growing the house never takes a seat away from any party.

## The model

Parties are a list of natural numbers (their votes). All
comparisons of averages are exact integer comparisons by
cross-multiplication: party `i` with `aᵢ` seats so far has next
average `vᵢ / (aᵢ + 1)`, and `vᵢ / (aᵢ + 1) ≥ vⱼ / (aⱼ + 1)`
is decided as `vᵢ * (aⱼ + 1) ≥ vⱼ * (aᵢ + 1)`; no rationals
and no floating point appear.

* `pickBest votes alloc` — the party with the largest next
  average, scanning from the head; ties are broken in favour of
  the earlier party.
* `stepAlloc votes alloc` — hand one more seat to that party.
* `dAllocFrom votes alloc n` — the allocation after `n` steps,
  starting from `alloc`.
* `dAlloc votes n` — the allocation after `n` steps, starting
  from no seats.

## What is machine-checked

* `dhondt_total` — with `S` seats and at least one party, the
  allocation hands out exactly `S` seats.
* `dhondt_ineq` — the d'Hondt inequality: for every pair of
  parties `i` and `k`, if `k` holds `aₖ > 0` seats then
  `vᵢ * aₖ ≤ vₖ * (aᵢ + 1)`; no party's next average beats
  another party's last average.
* `dhondt_vote_mono` — vote monotonicity: if one party's votes
  grow while every other party's votes stay the same, that
  party's seats do not go down.
* `dhondt_house_mono` — house monotonicity: growing the number
  of seats never takes a seat away from any party. This is the
  sense in which the d'Hondt method avoids the Alabama paradox
  that the largest-remainder rule suffers.

## Honest limits

The file is self-contained (core Lean only, no imports). The
method is the greedy one-seat-at-a-time rule; the equivalence
with the divisor (threshold) form of the d'Hondt method is not
proved here. Ties in the next averages are broken by list order,
which is a choice of this formalization, not a theorem. The
monotonicity theorems compare two vote lists that differ only in
one party's votes; they say nothing about what happens when
several parties' votes change at once. This is a formal prototype
of the counting rule, not an election system.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace DHondt

/-- A value read back through `getElem?`, for positions known to
    be inside the list. -/
theorem getElem?_self (l : List Nat) (i : Nat) (h : i < l.length) :
    l[i]? = some l[i] :=
  List.getElem?_eq_some_iff.mpr ⟨h, rfl⟩

/-- The party that receives the next seat: the one with the
    largest next average `v / (a + 1)`, compared by
    cross-multiplication. Ties are broken in favour of the
    earlier party. -/
def pickBest : List Nat → List Nat → Option (Nat × Nat × Nat)
  | [], _ => none
  | _, [] => none
  | v :: vs, a :: as =>
    match pickBest vs as with
    | none => some (0, v, a)
    | some (j, vj, aj) =>
      if v * (aj + 1) ≥ vj * (a + 1) then some (0, v, a) else some (j + 1, vj, aj)

/-- What `pickBest` returns: either both lists are empty, or it
    returns a party whose next average is largest among all
    parties. -/
theorem pickBest_spec (votes alloc : List Nat) (hlen : votes.length = alloc.length) :
    (pickBest votes alloc = none ∧ votes = [] ∧ alloc = [])
    ∨ ∃ j vj aj, pickBest votes alloc = some (j, vj, aj) ∧ j < votes.length ∧
        votes[j]? = some vj ∧ alloc[j]? = some aj ∧
        ∀ (k vk ak : Nat), votes[k]? = some vk → alloc[k]? = some ak →
          vk * (aj + 1) ≤ vj * (ak + 1) := by
  induction votes generalizing alloc with
  | nil =>
    left
    cases alloc with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    cases alloc with
    | nil => simp at hlen
    | cons a as =>
      have hlen' : vs.length = as.length := by
        have h1 : (v :: vs).length = (a :: as).length := hlen
        simp at h1
        exact h1
      rcases ih as hlen' with ⟨hnone, hvs, has⟩ | ⟨j, vj, aj, hsome, hjlt, hjv, hja, hmax⟩
      · right
        refine ⟨0, v, a, ?_, by simp, rfl, rfl, ?_⟩
        · simp [pickBest, hnone]
        · intro k vk ak hvk hak
          cases k with
          | zero =>
            have hvk0 : vk = v := by
              have h : v = vk := by simpa using hvk
              exact h.symm
            have hak0 : ak = a := by
              have h : a = ak := by simpa using hak
              exact h.symm
            rw [hvk0, hak0]
            exact Nat.le_refl _
          | succ k' =>
            simp [hvs] at hvk
      · by_cases hwin : v * (aj + 1) ≥ vj * (a + 1)
        · right
          refine ⟨0, v, a, ?_, by simp, rfl, rfl, ?_⟩
          · simp [pickBest, hsome, hwin]
          · intro k vk ak hvk hak
            cases k with
            | zero =>
              have hvk0 : vk = v := by
                have h : v = vk := by simpa using hvk
                exact h.symm
              have hak0 : ak = a := by
                have h : a = ak := by simpa using hak
                exact h.symm
              rw [hvk0, hak0]
              exact Nat.le_refl _
            | succ k' =>
              have hvk' : vs[k']? = some vk := by simpa using hvk
              have hak' : as[k']? = some ak := by simpa using hak
              have hle1 := hmax k' vk ak hvk' hak'
              have hmul1 : vk * (aj + 1) * (a + 1) ≤ vj * (ak + 1) * (a + 1) :=
                Nat.mul_le_mul_right _ hle1
              have hmul2 : vj * (a + 1) * (ak + 1) ≤ v * (aj + 1) * (ak + 1) :=
                Nat.mul_le_mul_right _ hwin
              have heq : vj * (ak + 1) * (a + 1) = vj * (a + 1) * (ak + 1) :=
                Nat.mul_right_comm _ _ _
              have hmul1' : vk * (aj + 1) * (a + 1) ≤ vj * (a + 1) * (ak + 1) := by
                rw [← heq]
                exact hmul1
              have hle : vk * (aj + 1) * (a + 1) ≤ v * (aj + 1) * (ak + 1) :=
                Nat.le_trans hmul1' hmul2
              have heq2 : vk * (aj + 1) * (a + 1) = (vk * (a + 1)) * (aj + 1) :=
                Nat.mul_right_comm _ _ _
              have heq3 : v * (aj + 1) * (ak + 1) = (v * (ak + 1)) * (aj + 1) :=
                Nat.mul_right_comm _ _ _
              rw [heq2, heq3] at hle
              exact Nat.le_of_mul_le_mul_right hle (Nat.zero_lt_succ _)
        · right
          refine ⟨j + 1, vj, aj, ?_, ?_, ?_, ?_, ?_⟩
          · simp [pickBest, hsome, hwin]
          · simp only [List.length_cons]
            omega
          · simpa using hjv
          · simpa using hja
          · intro k vk ak hvk hak
            cases k with
            | zero =>
              have hvk0 : vk = v := by
                have h : v = vk := by simpa using hvk
                exact h.symm
              have hak0 : ak = a := by
                have h : a = ak := by simpa using hak
                exact h.symm
              rw [hvk0, hak0]
              exact Nat.le_of_lt (Nat.not_le.mp hwin)
            | succ k' =>
              have hvk' : vs[k']? = some vk := by simpa using hvk
              have hak' : as[k']? = some ak := by simpa using hak
              exact hmax k' vk ak hvk' hak'

/-- Facts about the party chosen by `pickBest`, read off from
    the `pickBest` equation. -/
theorem pickBest_some_of_eq (votes alloc : List Nat) (j vj aj : Nat)
    (hlen : votes.length = alloc.length)
    (hpb : pickBest votes alloc = some (j, vj, aj)) :
    j < votes.length ∧ votes[j]? = some vj ∧ alloc[j]? = some aj ∧
      ∀ (k vk ak : Nat), votes[k]? = some vk → alloc[k]? = some ak →
        vk * (aj + 1) ≤ vj * (ak + 1) := by
  rcases pickBest_spec votes alloc hlen with ⟨hnone, _, _⟩ | ⟨j', vj', aj', hsome, hjlt, hjv, hja, hmax⟩
  · rw [hpb] at hnone
    simp at hnone
  · have h2 : some (j', vj', aj') = some (j, vj, aj) := by rw [← hsome, hpb]
    have heq : (j', vj', aj') = (j, vj, aj) := Option.some.inj h2
    have hjj : j' = j := congrArg Prod.fst heq
    have hrest : (vj', aj') = (vj, aj) := congrArg Prod.snd heq
    have hvv : vj' = vj := congrArg Prod.fst hrest
    have haa : aj' = aj := congrArg Prod.snd hrest
    rw [hjj] at hjlt hjv hja
    rw [hvv] at hjv hmax
    rw [haa] at hja hmax
    exact ⟨hjlt, hjv, hja, hmax⟩

/-- If `pickBest` finds no party, both lists are empty. -/
theorem pickBest_none_of_eq (votes alloc : List Nat)
    (hlen : votes.length = alloc.length)
    (hpb : pickBest votes alloc = none) :
    votes = [] ∧ alloc = [] := by
  rcases pickBest_spec votes alloc hlen with ⟨hnone, hv, ha⟩ | ⟨j, _vj, aj, hsome, _, _, _, _⟩
  · exact ⟨hv, ha⟩
  · rw [hpb] at hsome
    simp at hsome

/-- One step of the d'Hondt rule: hand a seat to the party with
    the largest next average, if there is any party at all;
    otherwise leave the allocation unchanged. -/
def stepAlloc (votes alloc : List Nat) : List Nat :=
  match pickBest votes alloc with
  | none => alloc
  | some (j, _vj, aj) => alloc.set j (aj + 1)

/-- One step never changes the length of the allocation. -/
theorem stepAlloc_length (votes alloc : List Nat) :
    (stepAlloc votes alloc).length = alloc.length := by
  cases hpb : pickBest votes alloc with
  | none =>
    have hstep : stepAlloc votes alloc = alloc := by simp [stepAlloc, hpb]
    rw [hstep]
  | some p =>
    obtain ⟨j, vj, aj⟩ := p
    have hstep : stepAlloc votes alloc = alloc.set j (aj + 1) := by simp [stepAlloc, hpb]
    rw [hstep, List.length_set]

/-- Setting one entry changes the sum by the difference of the
    new and old entries. -/
theorem sum_set (l : List Nat) (j x : Nat) (hj : j < l.length) :
    (l.set j x).sum + l[j] = l.sum + x := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      show x + t.sum + a = a + t.sum + x
      omega
    | succ j' =>
      have hj' : j' < t.length := by
        have h1 : j' + 1 < (a :: t).length := hj
        simp at h1
        exact h1
      have hget : (a :: t)[j' + 1] = t[j'] := rfl
      have h := ih j' hj'
      simp only [List.set, List.sum_cons]
      rw [hget]
      omega

/-- One step hands out exactly one seat. -/
theorem stepAlloc_sum (votes alloc : List Nat)
    (hlen : votes.length = alloc.length) (hne : votes ≠ []) :
    (stepAlloc votes alloc).sum = alloc.sum + 1 := by
  have hsome : ∃ j vj aj, pickBest votes alloc = some (j, vj, aj) := by
    rcases pickBest_spec votes alloc hlen with ⟨hnone, hv, _⟩ | ⟨j, vj, aj, hsome, _, _, _, _⟩
    · exact absurd hv hne
    · exact ⟨j, vj, aj, hsome⟩
  obtain ⟨j, vj, aj, hpb⟩ := hsome
  obtain ⟨hjlt, hjv, hja, hmax⟩ := pickBest_some_of_eq votes alloc j vj aj hlen hpb
  have hjlen : j < alloc.length := by rw [← hlen]; exact hjlt
  have hstep : stepAlloc votes alloc = alloc.set j (aj + 1) := by simp [stepAlloc, hpb]
  have haj : alloc[j] = aj := by
    rw [List.getElem?_eq_some_iff] at hja
    obtain ⟨_, h4⟩ := hja
    exact h4
  have hss := sum_set alloc j (aj + 1) hjlen
  rw [hstep]
  omega

/-- The allocation after `n` steps, starting from `alloc`. -/
def dAllocFrom (votes alloc : List Nat) : Nat → List Nat
  | 0 => alloc
  | n + 1 => stepAlloc votes (dAllocFrom votes alloc n)

/-- The d'Hondt allocation after `n` steps, starting from no seats. -/
def dAlloc (votes : List Nat) (n : Nat) : List Nat :=
  dAllocFrom votes (List.replicate votes.length 0) n

/-- Steps never change the length of the allocation. -/
theorem dAllocFrom_length (votes alloc : List Nat) (n : Nat)
    (hlen : alloc.length = votes.length) :
    (dAllocFrom votes alloc n).length = votes.length := by
  induction n generalizing alloc with
  | zero => exact hlen
  | succ n ih =>
    show (stepAlloc votes (dAllocFrom votes alloc n)).length = votes.length
    rw [stepAlloc_length]
    exact ih alloc hlen

/-- The all-zero allocation sums to zero. -/
theorem sum_replicate_zero (n : Nat) : (List.replicate n 0).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.sum_cons, ih, Nat.zero_add]

/-- After `n` steps, `n` seats have been handed out. -/
theorem dAllocFrom_sum (votes alloc : List Nat) (n : Nat)
    (hlen : votes.length = alloc.length) (hne : votes ≠ []) :
    (dAllocFrom votes alloc n).sum = alloc.sum + n := by
  induction n generalizing alloc with
  | zero => rfl
  | succ n ih =>
    show (stepAlloc votes (dAllocFrom votes alloc n)).sum = alloc.sum + (n + 1)
    have h1 := stepAlloc_sum votes (dAllocFrom votes alloc n)
      (by rw [dAllocFrom_length votes alloc n hlen.symm]) hne
    have h2 := ih alloc hlen
    omega

/-- The allocation has the length of the votes. -/
theorem dAlloc_length (votes : List Nat) (n : Nat) :
    (dAlloc votes n).length = votes.length := by
  show (dAllocFrom votes (List.replicate votes.length 0) n).length = votes.length
  exact dAllocFrom_length votes (List.replicate votes.length 0) n (by simp)

/-- Headline 1: with `S` seats and at least one party, the
    d'Hondt allocation hands out exactly `S` seats. -/
theorem dAlloc_total (votes : List Nat) (S : Nat) (hne : votes ≠ []) :
    (dAlloc votes S).sum = S := by
  show (dAllocFrom votes (List.replicate votes.length 0) S).sum = S
  have h := dAllocFrom_sum votes (List.replicate votes.length 0) S (by simp) hne
  rw [sum_replicate_zero] at h
  omega

/-- The d'Hondt inequality: for every pair of parties `i` and
    `k`, if `k` holds `aₖ > 0` seats then `vᵢ * aₖ ≤ vₖ * (aᵢ + 1)`;
    no party's next average beats another party's last average. -/
def DHondtIneq (votes alloc : List Nat) : Prop :=
  ∀ (i k vi vk ai ak : Nat), votes[i]? = some vi → votes[k]? = some vk →
    alloc[i]? = some ai → alloc[k]? = some ak → 0 < ak →
    vi * ak ≤ vk * (ai + 1)

/-- One step preserves the d'Hondt inequality. -/
theorem stepAlloc_ineq (votes alloc : List Nat)
    (hlen : votes.length = alloc.length)
    (hineq : DHondtIneq votes alloc) :
    DHondtIneq votes (stepAlloc votes alloc) := by
  intro i k vi vk ai ak hvi hvk hai hak hakpos
  cases hpb : pickBest votes alloc with
  | none =>
    have hstep : stepAlloc votes alloc = alloc := by simp [stepAlloc, hpb]
    rw [hstep] at hai hak
    exact hineq i k vi vk ai ak hvi hvk hai hak hakpos
  | some p =>
    obtain ⟨j, vj, aj⟩ := p
    obtain ⟨hjlt, hjv, hja, hmax⟩ := pickBest_some_of_eq votes alloc j vj aj hlen hpb
    have hstep : stepAlloc votes alloc = alloc.set j (aj + 1) := by simp [stepAlloc, hpb]
    rw [hstep] at hai hak
    rw [List.getElem?_set] at hai hak
    have hjlen : j < alloc.length := by rw [← hlen]; exact hjlt
    have hai_val : (j = i ∧ ai = aj + 1) ∨ (j ≠ i ∧ alloc[i]? = some ai) := by
      by_cases h : j = i
      · left
        refine ⟨h, ?_⟩
        rw [ite_eq_left h, ite_eq_left hjlen] at hai
        exact (Option.some.inj hai).symm
      · right
        refine ⟨h, ?_⟩
        rw [ite_eq_right h] at hai
        exact hai
    have hak_val : (j = k ∧ ak = aj + 1) ∨ (j ≠ k ∧ alloc[k]? = some ak) := by
      by_cases h : j = k
      · left
        refine ⟨h, ?_⟩
        rw [ite_eq_left h, ite_eq_left hjlen] at hak
        exact (Option.some.inj hak).symm
      · right
        refine ⟨h, ?_⟩
        rw [ite_eq_right h] at hak
        exact hak
    rcases hai_val with ⟨hij, hai_eq⟩ | ⟨hij, hai_old⟩ <;>
      rcases hak_val with ⟨hkj, hak_eq⟩ | ⟨hkj, hak_old⟩
    · have hvivj : vi = vj := by
        have h1 : votes[j]? = some vi := by rw [hij]; exact hvi
        exact Option.some.inj (h1.symm.trans hjv)
      have hvkvj : vk = vj := by
        have h1 : votes[j]? = some vk := by rw [hkj]; exact hvk
        exact Option.some.inj (h1.symm.trans hjv)
      rw [hvivj, hvkvj, hai_eq, hak_eq]
      exact Nat.mul_le_mul (Nat.le_refl _) (by omega)
    · have hvivj : vi = vj := by
        have h1 : votes[j]? = some vi := by rw [hij]; exact hvi
        exact Option.some.inj (h1.symm.trans hjv)
      have h1 := hineq j k vj vk aj ak hjv hvk hja hak_old hakpos
      rw [hvivj, hai_eq]
      exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_refl _) (by omega))
    · have hvkvj : vk = vj := by
        have h1 : votes[j]? = some vk := by rw [hkj]; exact hvk
        exact Option.some.inj (h1.symm.trans hjv)
      rw [hvkvj, hak_eq]
      exact hmax i vi ai hvi hai_old
    · exact hineq i k vi vk ai ak hvi hvk hai_old hak_old hakpos

/-- Steps preserve the d'Hondt inequality. -/
theorem dAllocFrom_ineq (votes alloc : List Nat) (n : Nat)
    (hlen : votes.length = alloc.length)
    (hineq : DHondtIneq votes alloc) :
    DHondtIneq votes (dAllocFrom votes alloc n) := by
  induction n generalizing alloc with
  | zero => exact hineq
  | succ n ih =>
    show DHondtIneq votes (stepAlloc votes (dAllocFrom votes alloc n))
    have hlen_n : votes.length = (dAllocFrom votes alloc n).length := by
      rw [dAllocFrom_length votes alloc n hlen.symm]
    exact stepAlloc_ineq votes (dAllocFrom votes alloc n) hlen_n (ih alloc hlen hineq)

/-- With no seats handed out, the d'Hondt inequality holds
    vacuously: no party holds a positive number of seats. -/
theorem ineq_replicate_zero (votes : List Nat) :
    DHondtIneq votes (List.replicate votes.length 0) := by
  intro i k vi vk ai ak hvi hvk hai hak hakpos
  rw [List.getElem?_replicate] at hak
  by_cases hk : k < votes.length
  · simp [hk] at hak
    omega
  · simp [hk] at hak

/-- The d'Hondt allocation satisfies the d'Hondt inequality. -/
theorem dAlloc_ineq (votes : List Nat) (n : Nat) :
    DHondtIneq votes (dAlloc votes n) := by
  show DHondtIneq votes (dAllocFrom votes (List.replicate votes.length 0) n)
  exact dAllocFrom_ineq votes (List.replicate votes.length 0) n (by simp)
    (ineq_replicate_zero votes)

/-- If the total of one list is smaller than the total of
    another of the same length, some entry of the first list is
    smaller than the corresponding entry of the second. -/
theorem sum_lt_of_exists (l l' : List Nat) (hlen : l.length = l'.length)
    (hlt : l.sum < l'.sum) :
    ∃ k x y, k < l.length ∧ l[k]? = some x ∧ l'[k]? = some y ∧ x < y := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp at hlt
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l' with
    | nil => simp at hlen
    | cons a' t' =>
      by_cases hhead : a < a'
      · exact ⟨0, a, a', by simp, rfl, rfl, hhead⟩
      · have hlen' : t.length = t'.length := by
          have h1 : (a :: t).length = (a' :: t').length := hlen
          simp at h1
          exact h1
        have htail : t.sum < t'.sum := by
          have hle : a' ≤ a := Nat.le_of_not_gt hhead
          simp only [List.sum_cons] at hlt
          omega
        obtain ⟨k, x, y, hk, hxk, hyk, hxy⟩ := ih t' hlen' htail
        refine ⟨k + 1, x, y, by simp only [List.length_cons]; omega, ?_, ?_, hxy⟩
        · simpa using hxk
        · simpa using hyk

/-- The exchange step for vote monotonicity: if two allocations
    of the same length hand out the same total, and party `j`
    holds fewer seats in the second one, then some other party
    holds more seats in the second one. -/
theorem apportionment_exchange (a a' : List Nat) (hlen : a.length = a'.length)
    (hsum : a.sum = a'.sum) (j : Nat) (hj : j < a.length)
    (hj' : j < a'.length) (hlt : a'[j]'hj' < a[j]'hj) :
    ∃ k u v, k ≠ j ∧ k < a.length ∧ a[k]? = some u ∧ a'[k]? = some v ∧ u < v := by
  have hset := sum_set a j (a'[j]'hj') hj
  have hlt2 : (a.set j (a'[j]'hj')).sum < a'.sum := by omega
  obtain ⟨k, x, y, hk, hxk, hyk, hxy⟩ :=
    sum_lt_of_exists (a.set j (a'[j]'hj')) a' (by rw [List.length_set]; exact hlen) hlt2
  have hk' : k < a.length := by
    have h := hk
    rw [List.length_set] at h
    exact h
  by_cases hkj : k = j
  · have hkj' : j = k := hkj.symm
    subst hkj'
    exfalso
    rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left hj] at hxk
    have hx : x = a'[j]'hj' := (Option.some.inj hxk).symm
    have hy : y = a'[j]'hj' := by
      have h1 := hyk
      rw [List.getElem?_eq_some_iff] at h1
      obtain ⟨_, h2⟩ := h1
      exact h2.symm
    rw [hx, hy] at hxy
    exact Nat.lt_irrefl _ hxy
  · refine ⟨k, x, y, hkj, hk', ?_, hyk, hxy⟩
    rw [List.getElem?_set, ite_eq_right (Ne.symm hkj)] at hxk
    exact hxk

/-- Two lists of the same length with the same entries at every
    position are equal. -/
theorem list_eq_of_getElem?_eq (l l' : List Nat) (hlen : l.length = l'.length)
    (h : ∀ (k : Nat), l[k]? = l'[k]?) : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a t ih =>
    cases l' with
    | nil => simp at hlen
    | cons a' t' =>
      have ha : a = a' := by
        have h0 := h 0
        simpa using h0
      have ht : t = t' := by
        apply ih
        · have h1 : (a :: t).length = (a' :: t').length := hlen
          simp at h1
          exact h1
        · intro k
          have hk := h (k + 1)
          simpa using hk
      rw [ha, ht]

/-- Vote monotonicity, strict form: if one party's votes strictly
    grow while every other party's votes stay the same, that
    party's seats do not go down. Proved from the d'Hondt
    inequality by an exchange argument: if the party lost a seat,
    some other party must have gained one, and the two
    inequalities together would force the party's votes down. -/
theorem vote_mono_strict_aux (votes votes' : List Nat) (S : Nat)
    (hlen : votes.length = votes'.length)
    (j : Nat) (hj : j < votes.length) (hj' : j < votes'.length)
    (hlt : votes[j]'hj < votes'[j]'hj')
    (hsame : ∀ (k : Nat), k ≠ j → votes'[k]? = votes[k]?) :
    ∃ y y', (dAlloc votes S)[j]? = some y ∧ (dAlloc votes' S)[j]? = some y' ∧ y ≤ y' := by
  have hne : votes ≠ [] := by
    intro h
    rw [h] at hj
    simp at hj
  have hne' : votes' ≠ [] := by
    intro h
    have h0 : votes.length = 0 := by
      rw [h] at hlen
      simpa using hlen
    omega
  have hsum : (dAlloc votes S).sum = S := dAlloc_total votes S hne
  have hsum' : (dAlloc votes' S).sum = S := dAlloc_total votes' S hne'
  have hlenA : (dAlloc votes S).length = (dAlloc votes' S).length := by
    rw [dAlloc_length, dAlloc_length, hlen]
  have hjA : j < (dAlloc votes S).length := by rw [dAlloc_length]; exact hj
  have hjA' : j < (dAlloc votes' S).length := by rw [dAlloc_length, ← hlen]; exact hj
  refine ⟨((dAlloc votes S)[j]'hjA), ((dAlloc votes' S)[j]'hjA'),
    getElem?_self _ _ _, getElem?_self _ _ _, ?_⟩
  by_cases hle : (dAlloc votes' S)[j]'hjA' < (dAlloc votes S)[j]'hjA
  · exfalso
    obtain ⟨k, u, v, hkj, hk, hku, hkv, huv⟩ :=
      apportionment_exchange (dAlloc votes S) (dAlloc votes' S) hlenA
        (by rw [hsum, hsum']) j hjA hjA' hle
    have hkV : k < votes.length := by rw [← dAlloc_length votes S]; exact hk
    have hkV' : k < votes'.length := by rw [← hlen]; exact hkV
    have hkA' : k < (dAlloc votes' S).length := by rw [dAlloc_length, ← hlen]; exact hkV
    have hak : (dAlloc votes S)[k]'hk = u := by
      rw [List.getElem?_eq_some_iff] at hku
      obtain ⟨_, h2⟩ := hku
      exact h2
    have hak' : (dAlloc votes' S)[k]'hkA' = v := by
      rw [List.getElem?_eq_some_iff] at hkv
      obtain ⟨_, h2⟩ := hkv
      exact h2
    have hvk : votes'[k]'hkV' = votes[k]'hkV := by
      have h := hsame k hkj
      rw [getElem?_self votes' k hkV', getElem?_self votes k hkV] at h
      exact Option.some.inj h
    have h2 := dAlloc_ineq votes' S j k (votes'[j]'hj') (votes'[k]'hkV')
      ((dAlloc votes' S)[j]'hjA') v
      (getElem?_self votes' j hj') (getElem?_self votes' k hkV')
      (getElem?_self (dAlloc votes' S) j hjA') hkv (by omega)
    have h1 := dAlloc_ineq votes S k j (votes[k]'hkV) (votes[j]'hj)
      ((dAlloc votes S)[k]'hk) ((dAlloc votes S)[j]'hjA)
      (getElem?_self votes k hkV) (getElem?_self votes j hj)
      (getElem?_self (dAlloc votes S) k hk) (getElem?_self (dAlloc votes S) j hjA)
      (by omega)
    rw [hak] at h1
    rw [hvk] at h2
    have hchain1 : votes'[j]'hj' * (u + 1) ≤ votes'[j]'hj' * v :=
      Nat.mul_le_mul (Nat.le_refl _) (by omega)
    have hchain3 : votes[k]'hkV * ((dAlloc votes' S)[j]'hjA' + 1)
        ≤ votes[k]'hkV * (dAlloc votes S)[j]'hjA :=
      Nat.mul_le_mul (Nat.le_refl _) (by omega)
    have hchain : votes'[j]'hj' * (u + 1) ≤ votes[j]'hj * (u + 1) :=
      Nat.le_trans (Nat.le_trans (Nat.le_trans hchain1 h2) hchain3) h1
    have hle_v : votes'[j]'hj' ≤ votes[j]'hj :=
      Nat.le_of_mul_le_mul_right hchain (by omega)
    exact absurd hle_v (Nat.not_le_of_gt hlt)
  · exact Nat.le_of_not_gt hle

/-- Vote monotonicity: if one party's votes grow (or stay the
    same) while every other party's votes stay the same, that
    party's seats do not go down. -/
theorem vote_mono_aux (votes votes' : List Nat) (S : Nat)
    (hlen : votes.length = votes'.length)
    (j : Nat) (hj : j < votes.length) (hj' : j < votes'.length)
    (hge : votes[j]'hj ≤ votes'[j]'hj')
    (hsame : ∀ (k : Nat), k ≠ j → votes'[k]? = votes[k]?) :
    ∃ y y', (dAlloc votes S)[j]? = some y ∧ (dAlloc votes' S)[j]? = some y' ∧ y ≤ y' := by
  rcases Nat.lt_or_eq_of_le hge with hlt | heq
  · exact vote_mono_strict_aux votes votes' S hlen j hj hj' hlt hsame
  · have hveq : votes' = votes := by
      apply list_eq_of_getElem?_eq votes' votes hlen.symm
      intro k
      by_cases hkj : k = j
      · have hkj' : j = k := hkj.symm
        subst hkj'
        rw [getElem?_self votes' j hj', getElem?_self votes j hj, heq]
      · exact hsame k hkj
    rw [hveq]
    refine ⟨((dAlloc votes S)[j]'(by rw [dAlloc_length]; exact hj)),
      ((dAlloc votes S)[j]'(by rw [dAlloc_length]; exact hj)),
      getElem?_self _ _ _, getElem?_self _ _ _, Nat.le_refl _⟩

/-- Headline 2: the d'Hondt inequality, for the allocation of
    `S` seats. -/
theorem dhondt_ineq (votes : List Nat) (S : Nat) :
    DHondtIneq votes (dAlloc votes S) :=
  dAlloc_ineq votes S

/-- Headline 3: vote monotonicity — a party whose votes grow
    while every other party's votes stay the same never loses
    seats. -/
theorem dhondt_vote_mono (votes votes' : List Nat) (S : Nat)
    (hlen : votes.length = votes'.length)
    (j : Nat) (hj : j < votes.length) (hj' : j < votes'.length)
    (hge : votes[j]'hj ≤ votes'[j]'hj')
    (hsame : ∀ (k : Nat), k ≠ j → votes'[k]? = votes[k]?) :
    (dAlloc votes S)[j]'(by rw [dAlloc_length]; exact hj)
      ≤ (dAlloc votes' S)[j]'(by rw [dAlloc_length, ← hlen]; exact hj) := by
  obtain ⟨y, y', hy, hy', hle⟩ := vote_mono_aux votes votes' S hlen j hj hj' hge hsame
  have hy1 : (dAlloc votes S)[j]'(by rw [dAlloc_length]; exact hj) = y := by
    rw [List.getElem?_eq_some_iff] at hy
    obtain ⟨_, h2⟩ := hy
    exact h2
  have hy2 : (dAlloc votes' S)[j]'(by rw [dAlloc_length, ← hlen]; exact hj) = y' := by
    rw [List.getElem?_eq_some_iff] at hy'
    obtain ⟨_, h2⟩ := hy'
    exact h2
  rw [hy1, hy2]
  exact hle

/-- Headline 1: the d'Hondt allocation hands out exactly `S` seats. -/
theorem dhondt_total (votes : List Nat) (S : Nat) (hne : votes ≠ []) :
    (dAlloc votes S).sum = S :=
  dAlloc_total votes S hne

/-- Iterating `stepAlloc` one more time from the start is the same
    as iterating from the once-stepped allocation. -/
theorem dAllocFrom_succ (votes alloc : List Nat) (n : Nat) :
    dAllocFrom votes alloc (n + 1)
      = dAllocFrom votes (stepAlloc votes alloc) n := by
  induction n generalizing alloc with
  | zero => rfl
  | succ n ih =>
    show stepAlloc votes (dAllocFrom votes alloc (n + 1))
        = stepAlloc votes (dAllocFrom votes (stepAlloc votes alloc) n)
    rw [ih]

/-- Steps split over a sum of step counts. -/
theorem dAllocFrom_add (votes alloc : List Nat) (n k : Nat) :
    dAllocFrom votes alloc (n + k) = dAllocFrom votes (dAllocFrom votes alloc n) k := by
  induction k generalizing alloc with
  | zero => rfl
  | succ k ih =>
    show stepAlloc votes (dAllocFrom votes alloc (n + k))
        = stepAlloc votes (dAllocFrom votes (dAllocFrom votes alloc n) k)
    rw [ih]

/-- One step never takes a seat away from any party. -/
theorem stepAlloc_entry_ge (votes alloc : List Nat) (i x : Nat)
    (hlen : votes.length = alloc.length)
    (hx : alloc[i]? = some x) :
    ∃ y, (stepAlloc votes alloc)[i]? = some y ∧ x ≤ y := by
  cases hpb : pickBest votes alloc with
  | none =>
    have hstep : stepAlloc votes alloc = alloc := by simp [stepAlloc, hpb]
    exact ⟨x, by rw [hstep]; exact hx, Nat.le_refl _⟩
  | some p =>
    obtain ⟨j, vj, aj⟩ := p
    obtain ⟨hjlt, hjv, hja, hmax⟩ := pickBest_some_of_eq votes alloc j vj aj hlen hpb
    have hstep : stepAlloc votes alloc = alloc.set j (aj + 1) := by simp [stepAlloc, hpb]
    have hjlen : j < alloc.length := by rw [← hlen]; exact hjlt
    have haj : alloc[j] = aj := by
      rw [List.getElem?_eq_some_iff] at hja
      obtain ⟨_, h4⟩ := hja
      exact h4
    rw [hstep, List.getElem?_set]
    by_cases hij : j = i
    · subst hij
      refine ⟨aj + 1, ?_, ?_⟩
      · rw [ite_eq_left rfl, ite_eq_left hjlen]
      · have hxx : x = aj := Option.some.inj (hx.symm.trans hja)
        rw [hxx]
        omega
    · refine ⟨x, ?_, Nat.le_refl _⟩
      rw [ite_eq_right hij]
      exact hx

/-- Steps never take a seat away from any party. -/
theorem dAllocFrom_entry_ge (votes alloc : List Nat) (n : Nat) (i x : Nat)
    (hlen : votes.length = alloc.length)
    (hx : alloc[i]? = some x) :
    ∃ y, (dAllocFrom votes alloc n)[i]? = some y ∧ x ≤ y := by
  induction n generalizing alloc with
  | zero => exact ⟨x, hx, Nat.le_refl _⟩
  | succ n ih =>
    show ∃ y, (stepAlloc votes (dAllocFrom votes alloc n))[i]? = some y ∧ x ≤ y
    have hlen_n : votes.length = (dAllocFrom votes alloc n).length := by
      rw [dAllocFrom_length votes alloc n hlen.symm]
    obtain ⟨y, hy, hxy⟩ := ih alloc hlen hx
    obtain ⟨z, hz, hyz⟩ := stepAlloc_entry_ge votes (dAllocFrom votes alloc n) i y hlen_n hy
    exact ⟨z, hz, Nat.le_trans hxy hyz⟩

/-- Headline 4: house monotonicity — growing the number of seats
    never takes a seat away from any party. -/
theorem dhondt_house_mono (votes : List Nat) (n m : Nat) (hnm : n ≤ m) (i : Nat)
    (hi : i < votes.length) :
    (dAlloc votes n)[i]'(by rw [dAlloc_length]; exact hi)
      ≤ (dAlloc votes m)[i]'(by rw [dAlloc_length]; exact hi) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnm
  subst hk
  have hadd : dAlloc votes (n + k) = dAllocFrom votes (dAlloc votes n) k := by
    show dAllocFrom votes (List.replicate votes.length 0) (n + k)
        = dAllocFrom votes (dAllocFrom votes (List.replicate votes.length 0) n) k
    exact dAllocFrom_add votes (List.replicate votes.length 0) n k
  have hlen : votes.length = (dAlloc votes n).length := by rw [dAlloc_length]
  obtain ⟨y, hy, hxy⟩ := dAllocFrom_entry_ge votes (dAlloc votes n) k i
    ((dAlloc votes n)[i]'(by rw [dAlloc_length]; exact hi)) hlen
    (getElem?_self (dAlloc votes n) i (by rw [dAlloc_length]; exact hi))
  rw [← hadd] at hy
  have hy2 : (dAlloc votes (n + k))[i]'(by rw [dAlloc_length]; exact hi) = y := by
    rw [List.getElem?_eq_some_iff] at hy
    obtain ⟨_, h2⟩ := hy
    exact h2
  rw [hy2]
  exact hxy

/-- A worked example: votes 100, 60, 40 for 5 seats give the
    d'Hondt allocation 3, 1, 1. -/
example : dAlloc [100, 60, 40] 5 = [3, 1, 1] := by decide

/-- A second example: votes 45, 35, 20 for 5 seats give the
    d'Hondt allocation 2, 2, 1. -/
example : dAlloc [45, 35, 20] 5 = [2, 2, 1] := by decide

#print axioms dhondt_total
#print axioms dhondt_ineq
#print axioms dhondt_vote_mono
#print axioms dhondt_house_mono

end DHondt
