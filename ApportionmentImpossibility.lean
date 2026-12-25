/-!
# ApportionmentImpossibility — quota and population monotonicity cannot both hold

Every apportionment of seats among states, districts, or parties faces
two demands that each look like the minimum of fairness:

* **Quota.** Each state receives the floor or the ceiling of its exact
  share `h * p i / P` (house size times population over total
  population) — its fair share rounded down or up, never further away.
* **Population monotonicity.** If one state grows (or holds steady)
  while another shrinks (or holds steady), the first does not lose a
  seat to the second. In particular, two states whose populations did
  not change at all cannot trade a seat merely because *other* states
  changed.

The Balinski–Young theorem (1982) says no apportionment method
satisfies both, once there are enough states. This file proves the
smallest form of that impossibility in core Lean 4 — no imports, no
Mathlib: **five states and a house of ten seats already force a
contradiction**, following the short proof of Gölz, Peters and
Procaccia (Operations Research, 2026), which needs no
order-preservation assumption on the method. In fact the proof uses
only the weaker monotonicity that compares states whose populations
are *unchanged* between the two profiles, so the file proves
incompatibility with that weaker property first and derives the
standard statement as a corollary.

## The model

A method `f` maps a population profile `p : Nat → Nat` (only indices
`0` to `4` are the five states) and a state index to a seat count.
The house size is fixed at `10` throughout: the theorem is that quota
plus monotonicity already fail at this one house size.

* `totalPop p` — the total population `p 0 + p 1 + p 2 + p 3 + p 4`.
* `QuotaAt p h i a` — `a` is the floor or the ceiling of the exact
  share `h * p i / totalPop p`, stated with natural-number division:
  `(h * p i) / totalPop p ≤ a` and
  `a ≤ (h * p i + (totalPop p - 1)) / totalPop p`.
  `quotaAt_iff` restates this without division, by cross-multiplication.
* `WeakPopulationMonotone f` — two states with unchanged populations
  never trade a seat between two profiles.
* `PopulationMonotone f` — the standard property: a state that did
  not shrink never loses a seat to a state that did not grow.
  `populationMonotone_weak` shows it implies the weak form.

## What is machine-checked

* `no_quota_weakPopulationMonotone` — no method for five states and a
  house of ten distributes exactly ten seats, stays within quota on
  every profile, and is weakly population monotone. The proof is the
  three-profile argument: at `profileA = (824, 44, 44, 44, 44)` quota
  forces state 0 to 8 or 9 seats and every other state to 0 or 1.
  If state 0 gets 9, exactly one other state `k` gets 1; raising
  `p k` to 222 (`profileB k`) caps state 0 at 7 and `k` at 2, so some
  untouched state rises from 0 to 1 while state 0 falls from 9 —
  a forbidden trade between two unchanged states. If state 0 gets 8,
  exactly two other states get 1 and two get 0; lowering the two
  zero states to population 1 (`profileC`) pushes state 0 to at
  least 9, so one of the two one-seat states falls to 0 — again a
  forbidden trade between unchanged states.
* `no_quota_populationMonotone` — the same with the standard
  population monotonicity.
* Tightness of the hypotheses, in the direction that is cheap:
  `constantMethod` (two seats each) distributes ten seats and is
  population monotone (`constantMethod_sum`,
  `constantMethod_populationMonotone`) but violates quota at
  `profileA` (`constantMethod_not_quota`), so monotonicity alone is
  satisfiable and quota is the binding constraint there. Quota alone
  is satisfiable on each of the three profiles used in the proof
  (`quota_profileA`, `quota_profileB_one`, `quota_profileC` exhibit
  explicit quota allocations); that quota alone is satisfiable on
  *every* profile is Hamilton's largest-remainder method, formalized
  separately in this repository (`LargestRemainder.lean`) and not
  reproved here.
* `quotaAt_iff` — the division-free characterization of the quota
  interval, and `quota_interval_nonempty` — the floor never exceeds
  the ceiling, so the quota interval is never empty.

## Honest reservations

* This is the five-state, house-size-ten case, not the general
  Balinski–Young theorem for every number of states. (For more states
  one pads with zero-population states; that reduction is not
  formalized here. For two and three states both properties *can*
  hold together, so some lower bound on the number of states is
  essential; the four-state case without extra assumptions is
  delicate and is not touched here.)
* The general theorem has been formalized before in Lean 4 with
  Mathlib (Dobranowski's Apportionmentlib). What is placed here is a
  self-contained core-Lean proof — no imports at all — of the finite
  five-state case, in the style of the rest of this repository, so
  the argument can be checked by the bare Lean kernel. A web search
  on 2026-12-25 found no core-Lean (import-free) formalization of
  this impossibility; that is a search result, not a proof of
  absence.
* Nothing here says which property a real apportionment should give
  up. Divisor methods (such as D'Hondt, formalized in `DHondt.lean`)
  keep monotonicity and can break quota; largest-remainder methods
  keep quota and can break monotonicity. The theorem only says the
  choice cannot be avoided. The formalization is neutral between
  states, parties, and policies.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace ApportionmentImpossibility

/-- Total population of the five states (indices `0` to `4`). -/
def totalPop (p : Nat → Nat) : Nat :=
  p 0 + p 1 + p 2 + p 3 + p 4

/-- `a` seats for state `i` lie within quota at house size `h`:
`a` is the floor or the ceiling of the exact share
`h * p i / totalPop p`. The ceiling is written in the usual
integer form `(x + P - 1) / P`. -/
def QuotaAt (p : Nat → Nat) (h i a : Nat) : Prop :=
  (h * p i) / totalPop p ≤ a ∧
    a ≤ (h * p i + (totalPop p - 1)) / totalPop p

/-- Weak population monotonicity: between two profiles, two states
whose populations are both unchanged never trade a seat — one cannot
lose a seat while the other gains one. This is all the proof uses. -/
def WeakPopulationMonotone (f : (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ p q i j, i < 5 → j < 5 → i ≠ j →
    p i = q i → p j = q j →
    ¬ (f q i < f p i ∧ f p j < f q j)

/-- Standard population monotonicity: a state whose population did
not shrink never loses a seat to a state whose population did not
grow. -/
def PopulationMonotone (f : (Nat → Nat) → Nat → Nat) : Prop :=
  ∀ p q i j, i < 5 → j < 5 → i ≠ j →
    p i ≤ q i → q j ≤ p j →
    ¬ (f q i < f p i ∧ f p j < f q j)

/-- Standard population monotonicity implies the weak form:
unchanged populations are the special case of "did not shrink"
and "did not grow". -/
theorem populationMonotone_weak {f : (Nat → Nat) → Nat → Nat}
    (h : PopulationMonotone f) : WeakPopulationMonotone f := by
  intro p q i j hi hj hij hpi hpj
  exact h p q i j hi hj hij (Nat.le_of_eq hpi) (Nat.le_of_eq hpj.symm)

/-- The quota interval, without division: `a` is within quota
exactly when the exact share is below `a + 1` and `a` is at most
the share rounded up, both stated by cross-multiplication. -/
theorem quotaAt_iff {p : Nat → Nat} {h i a : Nat}
    (hP : 0 < totalPop p) :
    QuotaAt p h i a ↔
      h * p i < (a + 1) * totalPop p ∧
        a * totalPop p ≤ h * p i + (totalPop p - 1) := by
  constructor
  · intro hq
    obtain ⟨hlo, hhi⟩ := hq
    constructor
    · -- floor of the share is at most `a`, so the share is below `a + 1`
      by_cases hlt : h * p i < (a + 1) * totalPop p
      · exact hlt
      · exfalso
        have h1 : a + 1 ≤ (h * p i) / totalPop p :=
          (Nat.le_div_iff_mul_le hP).mpr (Nat.le_of_not_lt hlt)
        omega
    · exact (Nat.le_div_iff_mul_le hP).mp hhi
  · intro hq
    obtain ⟨hlt, hle⟩ := hq
    constructor
    · by_cases hle2 : (h * p i) / totalPop p ≤ a
      · exact hle2
      · exfalso
        have h1 : a + 1 ≤ (h * p i) / totalPop p := by omega
        have h2 : (a + 1) * totalPop p ≤ h * p i :=
          (Nat.le_div_iff_mul_le hP).mp h1
        omega
    · exact (Nat.le_div_iff_mul_le hP).mpr hle

/-- The quota interval is never empty: the floor of the exact share
never exceeds its ceiling. -/
theorem quota_interval_nonempty (p : Nat → Nat) (h i : Nat) :
    (h * p i) / totalPop p ≤
      (h * p i + (totalPop p - 1)) / totalPop p :=
  Nat.div_le_div_right (Nat.le_add_right _ _)

/-! ## The three profiles of the proof -/

/-- The base profile: one large state and four small equal states.
Quotas at house size 10: `8.24` for state 0, `0.44` for each other. -/
def profileA : Nat → Nat :=
  fun i => if i = 0 then 824 else 44

/-- `profileA` with state `k` raised from 44 to 222. For `k` in
`1..4` the quotas are about `6.995` for state 0, `1.885` for `k`,
and `0.374` for each untouched small state. -/
def profileB (k : Nat) : Nat → Nat :=
  fun i => if i = k then 222 else profileA i

/-- `profileA` with states `r` and `s` lowered from 44 to 1. For
distinct `r, s` in `1..4` the quota of state 0 is about `9.015`,
the two untouched small states have quota about `0.481`, and the
lowered states about `0.011`. -/
def profileC (r s : Nat) : Nat → Nat :=
  fun i => if i = r then 1 else if i = s then 1 else profileA i

/-- Reordering a five-term sum: if `k, j1, j2, j3` are the four
indices `1, 2, 3, 4` in some order, the sum over `0, k, j1, j2, j3`
is the sum over `0, 1, 2, 3, 4`. -/
theorem sum_cover (g : Nat → Nat) {k j1 j2 j3 : Nat}
    (hk : 1 ≤ k ∧ k ≤ 4) (h1 : 1 ≤ j1 ∧ j1 ≤ 4)
    (h2 : 1 ≤ j2 ∧ j2 ≤ 4) (h3 : 1 ≤ j3 ∧ j3 ≤ 4)
    (hd : k ≠ j1 ∧ k ≠ j2 ∧ k ≠ j3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3) :
    g 0 + g k + g j1 + g j2 + g j3 = g 0 + g 1 + g 2 + g 3 + g 4 := by
  have hk4 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have h14 : j1 = 1 ∨ j1 = 2 ∨ j1 = 3 ∨ j1 = 4 := by omega
  have h24 : j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 := by omega
  have h34 : j3 = 1 ∨ j3 = 2 ∨ j3 = 3 ∨ j3 = 4 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl <;>
    rcases h14 with rfl | rfl | rfl | rfl <;>
    rcases h24 with rfl | rfl | rfl | rfl <;>
    rcases h34 with rfl | rfl | rfl | rfl <;> omega

/-! ## The impossibility -/

-- Case 1: state 0 gets 9 at `profileA`, so exactly one other state
-- `k` gets 1 and the rest get 0. Raising `k` to 222 caps state 0
-- at 7 and `k` at 2, forcing an untouched state from 0 to 1.
theorem impossibility_case_one
    (f : (Nat → Nat) → Nat → Nat)
    (hsum : ∀ p, f p 0 + f p 1 + f p 2 + f p 3 + f p 4 = 10)
    (hquota : ∀ p i, i < 5 → QuotaAt p 10 i (f p i))
    (hmono : WeakPopulationMonotone f) (k j1 j2 j3 : Nat)
    (hk : 1 ≤ k ∧ k ≤ 4) (h1 : 1 ≤ j1 ∧ j1 ≤ 4)
    (h2 : 1 ≤ j2 ∧ j2 ≤ 4) (h3 : 1 ≤ j3 ∧ j3 ≤ 4)
    (hd : k ≠ j1 ∧ k ≠ j2 ∧ k ≠ j3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3)
    (ha0 : f profileA 0 = 9) (hj1 : f profileA j1 = 0)
    (hj2 : f profileA j2 = 0) (hj3 : f profileA j3 = 0) : False := by
  have contra : ∀ (p q : Nat → Nat) (i j : Nat),
      i < 5 → j < 5 → i ≠ j → p i = q i → p j = q j →
      f q i < f p i → f p j < f q j → False := by
    intro p q i j hi hj hij hpi hpj h1 h2
    exact hmono p q i j hi hj hij hpi hpj ⟨h1, h2⟩
  have htot : totalPop (profileB k) = 1178 := by
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      decide
  have hp0 : profileB k 0 = 824 := by
    simp [profileB, profileA, show ¬ (0 = k) by omega]
  have hpk : profileB k k = 222 := by
    simp [profileB]
  have hpj1 : profileB k j1 = 44 := by
    simp [profileB, profileA, show ¬ (j1 = k) by omega,
      show ¬ (j1 = 0) by omega]
  have hpj2 : profileB k j2 = 44 := by
    simp [profileB, profileA, show ¬ (j2 = k) by omega,
      show ¬ (j2 = 0) by omega]
  have hpj3 : profileB k j3 = 44 := by
    simp [profileB, profileA, show ¬ (j3 = k) by omega,
      show ¬ (j3 = 0) by omega]
  have hb0 := hquota (profileB k) 0 (by decide)
  have hbk := hquota (profileB k) k (by omega)
  have hbj1 := hquota (profileB k) j1 (by omega)
  have hbj2 := hquota (profileB k) j2 (by omega)
  have hbj3 := hquota (profileB k) j3 (by omega)
  simp [QuotaAt, htot, hp0] at hb0
  simp [QuotaAt, htot, hpk] at hbk
  simp [QuotaAt, htot, hpj1] at hbj1
  simp [QuotaAt, htot, hpj2] at hbj2
  simp [QuotaAt, htot, hpj3] at hbj3
  have hsumb : f (profileB k) 0 + f (profileB k) k +
      f (profileB k) j1 + f (profileB k) j2 + f (profileB k) j3 = 10 := by
    rw [sum_cover (f (profileB k)) hk h1 h2 h3 hd]
    exact hsum (profileB k)
  -- Some untouched state must hold a seat at `profileB k`.
  have hsome : f (profileB k) j1 = 1 ∨ f (profileB k) j2 = 1 ∨
      f (profileB k) j3 = 1 := by omega
  rcases hsome with h | h | h
  · exact contra profileA (profileB k) 0 j1 (by decide) (by omega)
      (by omega) (by simp [profileA, hp0]) (by simp [profileA, hpj1,
        show ¬ (j1 = 0) by omega]) (by omega) (by omega)
  · exact contra profileA (profileB k) 0 j2 (by decide) (by omega)
      (by omega) (by simp [profileA, hp0]) (by simp [profileA, hpj2,
        show ¬ (j2 = 0) by omega]) (by omega) (by omega)
  · exact contra profileA (profileB k) 0 j3 (by decide) (by omega)
      (by omega) (by simp [profileA, hp0]) (by simp [profileA, hpj3,
        show ¬ (j3 = 0) by omega]) (by omega) (by omega)

-- Case 2: state 0 gets 8 at `profileA`, so exactly two other states
-- get 1 and two get 0. Lowering the two zero states `r, s` to
-- population 1 pushes state 0 to at least 9, forcing one of the
-- two one-seat states `k, m` down to 0.
theorem impossibility_case_two
    (f : (Nat → Nat) → Nat → Nat)
    (hsum : ∀ p, f p 0 + f p 1 + f p 2 + f p 3 + f p 4 = 10)
    (hquota : ∀ p i, i < 5 → QuotaAt p 10 i (f p i))
    (hmono : WeakPopulationMonotone f) (k m r s : Nat)
    (hk : 1 ≤ k ∧ k ≤ 4) (hm : 1 ≤ m ∧ m ≤ 4)
    (hr : 1 ≤ r ∧ r ≤ 4) (hs : 1 ≤ s ∧ s ≤ 4)
    (hd : k ≠ m ∧ k ≠ r ∧ k ≠ s ∧ m ≠ r ∧ m ≠ s ∧ r ≠ s)
    (ha0 : f profileA 0 = 8) (hak : f profileA k = 1)
    (ham : f profileA m = 1) : False := by
  have contra : ∀ (p q : Nat → Nat) (i j : Nat),
      i < 5 → j < 5 → i ≠ j → p i = q i → p j = q j →
      f q i < f p i → f p j < f q j → False := by
    intro p q i j hi hj hij hpi hpj h1 h2
    exact hmono p q i j hi hj hij hpi hpj ⟨h1, h2⟩
  have htot : totalPop (profileC r s) = 914 := by
    have hcases : (r = 1 ∧ s = 2) ∨ (r = 1 ∧ s = 3) ∨
        (r = 1 ∧ s = 4) ∨ (r = 2 ∧ s = 1) ∨ (r = 2 ∧ s = 3) ∨
        (r = 2 ∧ s = 4) ∨ (r = 3 ∧ s = 1) ∨ (r = 3 ∧ s = 2) ∨
        (r = 3 ∧ s = 4) ∨ (r = 4 ∧ s = 1) ∨ (r = 4 ∧ s = 2) ∨
        (r = 4 ∧ s = 3) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> decide
  have hp0 : profileC r s 0 = 824 := by
    simp [profileC, profileA, show ¬ (0 = r) by omega,
      show ¬ (0 = s) by omega]
  have hpk : profileC r s k = 44 := by
    simp [profileC, profileA, show ¬ (k = r) by omega,
      show ¬ (k = s) by omega, show ¬ (k = 0) by omega]
  have hpm : profileC r s m = 44 := by
    simp [profileC, profileA, show ¬ (m = r) by omega,
      show ¬ (m = s) by omega, show ¬ (m = 0) by omega]
  have hc0 := hquota (profileC r s) 0 (by decide)
  have hck := hquota (profileC r s) k (by omega)
  have hcm := hquota (profileC r s) m (by omega)
  simp [QuotaAt, htot, hp0] at hc0
  simp [QuotaAt, htot, hpk] at hck
  simp [QuotaAt, htot, hpm] at hcm
  have hsumc : f (profileC r s) 0 + f (profileC r s) k +
      f (profileC r s) m + f (profileC r s) r +
      f (profileC r s) s = 10 := by
    rw [sum_cover (f (profileC r s)) hk hm hr hs
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
    exact hsum (profileC r s)
  -- One of the two one-seat states must fall to 0 at `profileC r s`.
  have hsome : f (profileC r s) k = 0 ∨ f (profileC r s) m = 0 := by
    omega
  rcases hsome with h | h
  · exact contra profileA (profileC r s) k 0 (by omega) (by decide)
      (by omega) (by simp [profileA, hpk, show ¬ (k = 0) by omega])
      (by simp [profileA, hp0]) (by omega) (by omega)
  · exact contra profileA (profileC r s) m 0 (by omega) (by decide)
      (by omega) (by simp [profileA, hpm, show ¬ (m = 0) by omega])
      (by simp [profileA, hp0]) (by omega) (by omega)

/-- **Impossibility, weak form.** No method for five states and a
house of ten seats distributes exactly ten seats on every profile,
stays within quota on every profile, and is weakly population
monotone. -/
theorem no_quota_weakPopulationMonotone
    (f : (Nat → Nat) → Nat → Nat)
    (hsum : ∀ p, f p 0 + f p 1 + f p 2 + f p 3 + f p 4 = 10)
    (hquota : ∀ p i, i < 5 → QuotaAt p 10 i (f p i))
    (hmono : WeakPopulationMonotone f) : False := by
  -- Quota bounds at the base profile.
  have hA0 := hquota profileA 0 (by decide)
  have hA1 := hquota profileA 1 (by decide)
  have hA2 := hquota profileA 2 (by decide)
  have hA3 := hquota profileA 3 (by decide)
  have hA4 := hquota profileA 4 (by decide)
  simp [QuotaAt, totalPop, profileA] at hA0 hA1 hA2 hA3 hA4
  have hsumA := hsum profileA
  -- At `profileA`, state 0 gets 8 or 9; split accordingly.
  have ha0 : f profileA 0 = 8 ∨ f profileA 0 = 9 := by omega
  rcases ha0 with ha0 | ha0
  · -- Exactly two of the small states get 1.
    have hpat :
        (f profileA 1 = 1 ∧ f profileA 2 = 1 ∧
          f profileA 3 = 0 ∧ f profileA 4 = 0) ∨
        (f profileA 1 = 1 ∧ f profileA 2 = 0 ∧
          f profileA 3 = 1 ∧ f profileA 4 = 0) ∨
        (f profileA 1 = 1 ∧ f profileA 2 = 0 ∧
          f profileA 3 = 0 ∧ f profileA 4 = 1) ∨
        (f profileA 1 = 0 ∧ f profileA 2 = 1 ∧
          f profileA 3 = 1 ∧ f profileA 4 = 0) ∨
        (f profileA 1 = 0 ∧ f profileA 2 = 1 ∧
          f profileA 3 = 0 ∧ f profileA 4 = 1) ∨
        (f profileA 1 = 0 ∧ f profileA 2 = 0 ∧
          f profileA 3 = 1 ∧ f profileA 4 = 1) := by omega
    rcases hpat with ⟨h1, h2, -, -⟩ | ⟨h1, -, h3, -⟩ |
      ⟨h1, -, -, h4⟩ | ⟨-, h2, h3, -⟩ | ⟨-, h2, -, h4⟩ |
      ⟨-, -, h3, h4⟩
    · exact impossibility_case_two f hsum hquota hmono 1 2 3 4 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h1 h2
    · exact impossibility_case_two f hsum hquota hmono 1 3 2 4 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h1 h3
    · exact impossibility_case_two f hsum hquota hmono 1 4 2 3 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h1 h4
    · exact impossibility_case_two f hsum hquota hmono 2 3 1 4 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h2 h3
    · exact impossibility_case_two f hsum hquota hmono 2 4 1 3 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h2 h4
    · exact impossibility_case_two f hsum hquota hmono 3 4 1 2 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h3 h4
  · -- Exactly one of the small states gets 1.
    have hpat :
        (f profileA 1 = 1 ∧ f profileA 2 = 0 ∧
          f profileA 3 = 0 ∧ f profileA 4 = 0) ∨
        (f profileA 1 = 0 ∧ f profileA 2 = 1 ∧
          f profileA 3 = 0 ∧ f profileA 4 = 0) ∨
        (f profileA 1 = 0 ∧ f profileA 2 = 0 ∧
          f profileA 3 = 1 ∧ f profileA 4 = 0) ∨
        (f profileA 1 = 0 ∧ f profileA 2 = 0 ∧
          f profileA 3 = 0 ∧ f profileA 4 = 1) := by omega
    rcases hpat with ⟨-, h2, h3, h4⟩ | ⟨h1, -, h3, h4⟩ |
      ⟨h1, h2, -, h4⟩ | ⟨h1, h2, h3, -⟩
    · exact impossibility_case_one f hsum hquota hmono 1 2 3 4 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h2 h3 h4
    · exact impossibility_case_one f hsum hquota hmono 2 1 3 4 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h1 h3 h4
    · exact impossibility_case_one f hsum hquota hmono 3 1 2 4 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h1 h2 h4
    · exact impossibility_case_one f hsum hquota hmono 4 1 2 3 (by omega) (by omega) (by omega)
        (by omega) (by omega) ha0 h1 h2 h3

/-- **Impossibility, standard form.** No method for five states and
a house of ten seats distributes exactly ten seats on every
profile, stays within quota on every profile, and is population
monotone. -/
theorem no_quota_populationMonotone
    (f : (Nat → Nat) → Nat → Nat)
    (hsum : ∀ p, f p 0 + f p 1 + f p 2 + f p 3 + f p 4 = 10)
    (hquota : ∀ p i, i < 5 → QuotaAt p 10 i (f p i))
    (hmono : PopulationMonotone f) : False :=
  no_quota_weakPopulationMonotone f hsum hquota
    (populationMonotone_weak hmono)

/-! ## Tightness: each hypothesis alone is satisfiable -/

/-- The constant method: two seats for every state, whatever the
populations. It is population monotone and distributes ten seats,
but it is nowhere near quota — monotonicity alone is satisfiable. -/
def constantMethod : (Nat → Nat) → Nat → Nat :=
  fun _ _ => 2

theorem constantMethod_sum (p : Nat → Nat) :
    constantMethod p 0 + constantMethod p 1 + constantMethod p 2 +
      constantMethod p 3 + constantMethod p 4 = 10 := rfl

theorem constantMethod_populationMonotone :
    PopulationMonotone constantMethod := by
  intro p q i j _ _ _ _ _ h
  simp [constantMethod] at h

theorem constantMethod_not_quota :
    ¬ QuotaAt profileA 10 0 (constantMethod profileA 0) := by
  simp [QuotaAt, totalPop, profileA, constantMethod]

/-- Quota alone is satisfiable at the base profile:
`(8, 1, 1, 0, 0)` sums to ten and every entry is within quota. -/
theorem quota_profileA :
    QuotaAt profileA 10 0 8 ∧ QuotaAt profileA 10 1 1 ∧
      QuotaAt profileA 10 2 1 ∧ QuotaAt profileA 10 3 0 ∧
      QuotaAt profileA 10 4 0 := by
  simp [QuotaAt, totalPop, profileA]

/-- Quota alone is satisfiable at `profileB 1`:
`(7, 2, 1, 0, 0)` sums to ten and every entry is within quota. -/
theorem quota_profileB_one :
    QuotaAt (profileB 1) 10 0 7 ∧ QuotaAt (profileB 1) 10 1 2 ∧
      QuotaAt (profileB 1) 10 2 1 ∧ QuotaAt (profileB 1) 10 3 0 ∧
      QuotaAt (profileB 1) 10 4 0 := by
  simp [QuotaAt, totalPop, profileB, profileA]

/-- Quota alone is satisfiable at `profileC 3 4`:
`(9, 1, 0, 0, 0)` sums to ten and every entry is within quota. -/
theorem quota_profileC :
    QuotaAt (profileC 3 4) 10 0 9 ∧ QuotaAt (profileC 3 4) 10 1 1 ∧
      QuotaAt (profileC 3 4) 10 2 0 ∧ QuotaAt (profileC 3 4) 10 3 0 ∧
      QuotaAt (profileC 3 4) 10 4 0 := by
  simp [QuotaAt, totalPop, profileC, profileA]

#print axioms populationMonotone_weak
#print axioms quotaAt_iff
#print axioms quota_interval_nonempty
#print axioms sum_cover
#print axioms no_quota_weakPopulationMonotone
#print axioms no_quota_populationMonotone
#print axioms constantMethod_populationMonotone
#print axioms constantMethod_not_quota
#print axioms quota_profileA
#print axioms quota_profileB_one
#print axioms quota_profileC

end ApportionmentImpossibility
