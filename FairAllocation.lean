/-!
# FairAllocation — apportionment that respects the quota

Proportional allocation — seats for votes, shares for contributions —
is usually computed with floating-point arithmetic and trusted. This
file gives the basic framework of apportionment a form in which its
two defining guarantees are proved in core Lean 4: the total comes
out exact, and no party is ever given less than its lower quota or
more than its upper quota.

## The model

Parties are a list of natural numbers (their votes). For `S` seats
and total `V = Σ votes`, party `v` has exact share `v * S / V`. All
arithmetic is exact integer arithmetic on the scaled share `v * S`
against the total `V`; no rationals and no floating point appear.

* `lowerQuota V S v = (v * S) / V` — the floor of the exact share.
* `upperQuota V S v` — the ceiling: the floor when the share is
  exact, the floor plus one otherwise.
* `allocate V S votes L` — give every party its lower quota, then
  hand the `L` leftover seats, one each, to the first parties (in
  list order) whose exact share has a positive remainder.

## What is machine-checked

* `sum_identity` — `V * Σ lower quotas + Σ remainders = V * S`:
  the scaled shares decompose exactly, with nothing lost.
* `leftover_le_countPositive` — the number of leftover seats after
  the floor stage never exceeds the number of parties with a
  positive remainder, so a completion that respects the upper quota
  always exists.
* `apportionment_total` — the allocation sums to exactly `S`.
* `apportionment_quota` — every party receives its lower quota or
  its upper quota; nothing outside the quota interval is possible.

## Honest limits

The completion hands leftover seats to positive-remainder parties in
list order. The classical largest-remainder rule orders them by
remainder size instead; it respects the same quota bounds, and its
formalization is a later file of this repository, as is the D'Hondt
method. The theorems assume a positive total vote; a zero total is
excluded by hypothesis, not handled. This is a formal prototype of
the counting rules, not an election system.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace FairAllocation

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

/-- The allocation: lower quotas everywhere, then the `L` leftover
    seats go one each to the first parties with a positive remainder. -/
def allocate (V S : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | v :: t, L =>
    if 0 < L ∧ 0 < shareRem V S v then (lowerQuota V S v + 1) :: allocate V S t (L - 1)
    else lowerQuota V S v :: allocate V S t L

/-- Quota compliance, position by position: every allocated number
    is the party's lower quota or its upper quota. -/
def Within (V S : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | v :: t, a :: as => (a = lowerQuota V S v ∨ a = upperQuota V S v) ∧ Within V S t as
  | _, _ => False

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
    · rw [ite_eq_left hr]
      have h1 : (V - 1) * (1 + countPositive V S t)
          = (V - 1) + (V - 1) * countPositive V S t := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [h1]
      omega
    · have hr0 : shareRem V S v = 0 := Nat.eq_zero_of_not_pos hr
      rw [ite_eq_right hr]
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

/-- The allocation's total: the floor sum plus the leftover seats
    actually handed out. -/
theorem allocate_sum (V S : Nat) (l : List Nat) (L : Nat) :
    (allocate V S l L).sum
      = (l.map (lowerQuota V S)).sum + min L (countPositive V S l) := by
  induction l generalizing L with
  | nil => simp [allocate, countPositive]
  | cons v t ih =>
    simp only [allocate, countPositive, List.map_cons, List.sum_cons]
    by_cases hcond : 0 < L ∧ 0 < shareRem V S v
    · rw [ite_eq_left hcond, ite_eq_left hcond.2, List.sum_cons, ih (L - 1)]
      omega
    · rw [ite_eq_right hcond, List.sum_cons, ih L]
      by_cases hr : 0 < shareRem V S v
      · rw [ite_eq_left hr]
        have hL0 : L = 0 := by
          rcases Nat.eq_zero_or_pos L with h | h
          · exact h
          · exact absurd ⟨h, hr⟩ hcond
        omega
      · rw [ite_eq_right hr]
        simp only [Nat.zero_add]
        omega

/-- The allocation is quota-compliant at every position, for any
    number of leftover seats. -/
theorem allocate_within (V S : Nat) (l : List Nat) (L : Nat) :
    Within V S l (allocate V S l L) := by
  induction l generalizing L with
  | nil => trivial
  | cons v t ih =>
    simp only [allocate]
    by_cases hcond : 0 < L ∧ 0 < shareRem V S v
    · rw [ite_eq_left hcond]
      simp only [Within]
      refine ⟨Or.inr ?_, ih (L - 1)⟩
      unfold upperQuota
      rw [ite_eq_right (Nat.ne_of_gt hcond.2)]
    · rw [ite_eq_right hcond]
      show (lowerQuota V S v = lowerQuota V S v
          ∨ lowerQuota V S v = upperQuota V S v)
        ∧ Within V S t (allocate V S t L)
      exact ⟨Or.inl rfl, ih L⟩

/-- Headline 1: with the leftover count set to what the floor stage
    leaves, the allocation hands out exactly `S` seats. -/
theorem apportionment_total (votes : List Nat) (S : Nat) (hV : 0 < votes.sum) :
    (allocate votes.sum S votes
      (S - (votes.map (lowerQuota votes.sum S)).sum)).sum = S := by
  have hL := leftover_le_countPositive S votes hV
  have hsum := allocate_sum votes.sum S votes
    (S - (votes.map (lowerQuota votes.sum S)).sum)
  have hFle := floors_le S votes
  omega

/-- Headline 2: every party's allocation is its lower quota or its
    upper quota. -/
theorem apportionment_quota (votes : List Nat) (S : Nat) :
    Within votes.sum S votes
      (allocate votes.sum S votes
        (S - (votes.map (lowerQuota votes.sum S)).sum)) :=
  allocate_within _ _ _ _

/-- A worked example: votes 45, 35, 20 for 10 seats give exact
    shares 4.5, 3.5, 2.0; the floors are 4, 3, 2 and the single
    leftover seat goes to the first positive remainder. -/
example : allocate 100 10 [45, 35, 20] 1 = [5, 3, 2] := by decide

#print axioms apportionment_total
#print axioms apportionment_quota

end FairAllocation
