/-!
# AlabamaParadox — largest remainder is not house-monotone

The largest-remainder (Hamilton) rule in this repository
(`LargestRemainder.lean`) always stays inside the quota interval:
every party receives the floor or the ceiling of its exact share.
This file proves the classical price of that guarantee. When the
house grows by one seat, a party can *lose* a seat. The phenomenon
was found in the apportionment calculations after the 1880 United
States census — Alabama would have received eight seats in a house
of 299 but seven in a house of 300 — and is called the Alabama
paradox. A rule that never does this is called house-monotone.

## The model

Three states with populations `p`, `q`, `r`, total `P = p + q + r`,
and a house of `h` seats. All arithmetic is exact integer
arithmetic on the scaled share `pop * h` against the total `P`;
no rationals and no floating point appear.

* `lowerQuota P h pop = (pop * h) / P` — the floor of the exact
  share `pop * h / P`.
* `shareRem P h pop = (pop * h) % P` — the remainder of the scaled
  share; comparing remainders compares fractional parts, since all
  three shares have the same denominator `P`.
* `IsHamilton3 p q r h a b c` — the allocation `(a, b, c)` is a
  largest-remainder allocation: each state is at its lower quota or
  one above it, an exact share (remainder `0`) is never rounded up,
  the seats sum to `h`, and a state rounded up never has a smaller
  remainder than a state left at its floor. These are the defining
  properties of the rule, stated as a predicate so that the results
  below apply to *every* allocation satisfying them, whatever
  tie-breaking produced it.

## What is machine-checked

* `quota_bounds` — every state is between its lower quota and one
  above it; `exact_share_not_rounded_up` — a remainder of `0`
  forces the lower quota exactly.
* `scaled_share_decomposition` and `shareRem_lt_total` — the exact
  decomposition `P * lowerQuota + shareRem = pop * h`, with the
  remainder below the total.
* `overtaking_mechanism` — the general mechanism of the paradox.
  If the three floors are the same at house sizes `h` and `h + 1`,
  the floors leave exactly one bonus seat at size `h`, the third
  state's remainder is strictly largest at size `h` and strictly
  smallest at size `h + 1`, then in any largest-remainder
  allocations the third state loses exactly one seat and each of
  the other two gains exactly one. Intuition: the added seat
  raises every exact share in proportion to population, so the
  larger states' remainders grow faster and overtake the small
  state's in the queue for bonus seats, while the number of bonus
  seats only grows from one to two.
* `alabama_allocations_10` and `alabama_allocations_11` — for
  populations `6, 6, 2` the allocation is forced: `(4, 4, 2)` at
  `h = 10` and `(5, 5, 1)` at `h = 11`. The witnesses
  `hamilton_6_6_2_10` and `hamilton_6_6_2_11` show both
  allocations really occur.
* `alabama_paradox` — the same statement as a transfer: going from
  10 to 11 seats, the first two states each gain one seat and the
  third loses one.
* `no_house_monotone_hamilton_rule` — consequently there is no
  rule for these populations that returns a largest-remainder
  allocation at every house size and is house-monotone. The
  companion file `DHondt.lean` proves the opposite for the
  D'Hondt divisor rule: divisor rules are house-monotone but can
  leave the quota interval. Together with the impossibility in
  `ApportionmentImpossibility.lean`, this is the standard
  trade-off of apportionment theory, in miniature.

## Honest limits

The predicate `IsHamilton3` characterizes largest-remainder
allocations by their defining properties; this file does not
re-prove that such an allocation exists for arbitrary populations
and house sizes (the constructive algorithm is in
`LargestRemainder.lean`, and existence at the two house sizes used
here is exhibited explicitly). The mechanism theorem is stated for
three states and for the floor pattern that occurs in the
classical example; it is not a classification of all instances of
the paradox. Ties in remainders are not resolved by the predicate,
so with tied remainders several allocations can satisfy it — the
example above has no ties at the cut-off, which is why its
allocations are forced. The populations `6, 6, 2` are the standard
small example, not census data. A web search on 2026-12-31 found
no core-Lean formalization of the Alabama paradox; the
Balinski–Young theorem in general form has been formalized in
Lean 4 with Mathlib (Dobranowski's Apportionmentlib), which this
file does not use. That search is not a proof of absence. This is
a formal prototype of the counting rule's behaviour, not an
election system, and it takes no position on which apportionment
rule any legislature should adopt.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace AlabamaParadox

/-- The floor of the exact share `pop * h / total`. -/
def lowerQuota (total house pop : Nat) : Nat :=
  (pop * house) / total

/-- The remainder of the scaled share `pop * house` against `total`.
Comparing remainders compares fractional parts of exact shares. -/
def shareRem (total house pop : Nat) : Nat :=
  (pop * house) % total

/-- `(a, b, c)` is a largest-remainder (Hamilton) allocation for
populations `p, q, r` and a house of `h` seats: quota bounds,
exact shares not rounded up, exact total, and bonus seats only to
states whose remainder is at least as large as every unbonused
state's remainder. -/
def IsHamilton3 (p q r h a b c : Nat) : Prop :=
  (a = lowerQuota (p + q + r) h p ∨ a = lowerQuota (p + q + r) h p + 1) ∧
  (b = lowerQuota (p + q + r) h q ∨ b = lowerQuota (p + q + r) h q + 1) ∧
  (c = lowerQuota (p + q + r) h r ∨ c = lowerQuota (p + q + r) h r + 1) ∧
  a + b + c = h ∧
  (shareRem (p + q + r) h p = 0 → a = lowerQuota (p + q + r) h p) ∧
  (shareRem (p + q + r) h q = 0 → b = lowerQuota (p + q + r) h q) ∧
  (shareRem (p + q + r) h r = 0 → c = lowerQuota (p + q + r) h r) ∧
  (a = lowerQuota (p + q + r) h p + 1 → b = lowerQuota (p + q + r) h q →
    shareRem (p + q + r) h q ≤ shareRem (p + q + r) h p) ∧
  (a = lowerQuota (p + q + r) h p + 1 → c = lowerQuota (p + q + r) h r →
    shareRem (p + q + r) h r ≤ shareRem (p + q + r) h p) ∧
  (b = lowerQuota (p + q + r) h q + 1 → a = lowerQuota (p + q + r) h p →
    shareRem (p + q + r) h p ≤ shareRem (p + q + r) h q) ∧
  (b = lowerQuota (p + q + r) h q + 1 → c = lowerQuota (p + q + r) h r →
    shareRem (p + q + r) h r ≤ shareRem (p + q + r) h q) ∧
  (c = lowerQuota (p + q + r) h r + 1 → a = lowerQuota (p + q + r) h p →
    shareRem (p + q + r) h p ≤ shareRem (p + q + r) h r) ∧
  (c = lowerQuota (p + q + r) h r + 1 → b = lowerQuota (p + q + r) h q →
    shareRem (p + q + r) h q ≤ shareRem (p + q + r) h r)

/-- The exact decomposition of a scaled share into lower quota and
remainder. -/
theorem scaled_share_decomposition (total house pop : Nat) :
    total * lowerQuota total house pop + shareRem total house pop
      = pop * house :=
  Nat.div_add_mod (pop * house) total

/-- A remainder is below the total population (when there is one). -/
theorem shareRem_lt_total {total house pop : Nat} (ht : 0 < total) :
    shareRem total house pop < total :=
  Nat.mod_lt _ ht

/-- Every state is at its lower quota or one seat above it. -/
theorem quota_bounds {p q r h a b c : Nat}
    (H : IsHamilton3 p q r h a b c) :
    (lowerQuota (p + q + r) h p ≤ a ∧
      a ≤ lowerQuota (p + q + r) h p + 1) ∧
    (lowerQuota (p + q + r) h q ≤ b ∧
      b ≤ lowerQuota (p + q + r) h q + 1) ∧
    (lowerQuota (p + q + r) h r ≤ c ∧
      c ≤ lowerQuota (p + q + r) h r + 1) := by
  obtain ⟨ha, hb, hc, -⟩ := H
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
    ⟨by omega, by omega⟩⟩

/-- An exact share (remainder `0`) is never rounded up. -/
theorem exact_share_not_rounded_up {p q r h a b c : Nat}
    (H : IsHamilton3 p q r h a b c) :
    (shareRem (p + q + r) h p = 0 → a = lowerQuota (p + q + r) h p) ∧
    (shareRem (p + q + r) h q = 0 → b = lowerQuota (p + q + r) h q) ∧
    (shareRem (p + q + r) h r = 0 → c = lowerQuota (p + q + r) h r) := by
  obtain ⟨-, -, -, -, ha, hb, hc, -⟩ := H
  exact ⟨ha, hb, hc⟩

/-- The seats of a largest-remainder allocation sum to the house
size, by definition of the predicate. -/
theorem total_seats {p q r h a b c : Nat}
    (H : IsHamilton3 p q r h a b c) : a + b + c = h := by
  obtain ⟨-, -, -, htot, -⟩ := H
  exact htot

/-- The overtaking mechanism, in general form.

Suppose the three lower quotas are the same at house sizes `h` and
`h + 1`, that they leave exactly one bonus seat at size `h` (so
exactly two at size `h + 1`), and that the third state's remainder
is strictly the largest at size `h` but strictly the smallest at
size `h + 1`. Then in any largest-remainder allocations at the two
sizes, the third state loses exactly one seat and each of the
other two gains exactly one: the added seat, and one of the third
state's seats, go to the larger states whose remainders overtook
it. -/
theorem overtaking_mechanism {p q r h a b c a' b' c' : Nat}
    (H : IsHamilton3 p q r h a b c)
    (H' : IsHamilton3 p q r (h + 1) a' b' c')
    (hfloorp : lowerQuota (p + q + r) h p
      = lowerQuota (p + q + r) (h + 1) p)
    (hfloorq : lowerQuota (p + q + r) h q
      = lowerQuota (p + q + r) (h + 1) q)
    (hfloorr : lowerQuota (p + q + r) h r
      = lowerQuota (p + q + r) (h + 1) r)
    (hone : lowerQuota (p + q + r) h p + lowerQuota (p + q + r) h q
      + lowerQuota (p + q + r) h r + 1 = h)
    (hremp : shareRem (p + q + r) h p < shareRem (p + q + r) h r)
    (hremq : shareRem (p + q + r) h q < shareRem (p + q + r) h r)
    (hremp' : shareRem (p + q + r) (h + 1) r
      < shareRem (p + q + r) (h + 1) p)
    (hremq' : shareRem (p + q + r) (h + 1) r
      < shareRem (p + q + r) (h + 1) q) :
    a' = a + 1 ∧ b' = b + 1 ∧ c' + 1 = c := by
  obtain ⟨ha, hb, hc, htot, -, -, -, -, hac, -, hbc, -, -⟩ := H
  obtain ⟨ha', hb', hc', htot', -, -, -, -, -, -, -, hc'a, hc'b⟩ := H'
  -- At size `h` there is exactly one bonus seat, and the third
  -- state, having the strictly largest remainder, must hold it:
  -- if the first or second state held a bonus seat while the
  -- third sat at its floor, the bonus order would be violated.
  have hcbonus : c = lowerQuota (p + q + r) h r + 1 := by
    by_cases hcc : c = lowerQuota (p + q + r) h r + 1
    · exact hcc
    · have hcfloor : c = lowerQuota (p + q + r) h r := by omega
      have hbonus : a = lowerQuota (p + q + r) h p + 1 ∨
          b = lowerQuota (p + q + r) h q + 1 := by omega
      rcases hbonus with hab | hbb
      · have := hac hab hcfloor
        omega
      · have := hbc hbb hcfloor
        omega
  -- At size `h + 1` there are exactly two bonus seats. The third
  -- state cannot hold one: then one of the other two would sit at
  -- its floor with a strictly larger remainder, again violating
  -- the bonus order.
  have hc'floor : c' = lowerQuota (p + q + r) (h + 1) r := by
    by_cases hcc : c' = lowerQuota (p + q + r) (h + 1) r + 1
    · have hunbonus : a' = lowerQuota (p + q + r) (h + 1) p ∨
          b' = lowerQuota (p + q + r) (h + 1) q := by omega
      rcases hunbonus with haf | hbf
      · have := hc'a hcc haf
        omega
      · have := hc'b hcc hbf
        omega
    · omega
  -- The floors did not move, so the third state drops from one
  -- above its floor to its floor. The other two states between
  -- them gain two seats and neither can gain more than one, so
  -- each gains exactly one.
  have ha_lo : lowerQuota (p + q + r) h p ≤ a := by omega
  have ha_hi : a ≤ lowerQuota (p + q + r) h p + 1 := by omega
  have hb_lo : lowerQuota (p + q + r) h q ≤ b := by omega
  have hb_hi : b ≤ lowerQuota (p + q + r) h q + 1 := by omega
  have ha'_lo : lowerQuota (p + q + r) (h + 1) p ≤ a' := by omega
  have ha'_hi : a' ≤ lowerQuota (p + q + r) (h + 1) p + 1 := by omega
  have hb'_lo : lowerQuota (p + q + r) (h + 1) q ≤ b' := by omega
  have hb'_hi : b' ≤ lowerQuota (p + q + r) (h + 1) q + 1 := by omega
  omega

/-- The floors and remainders of the classical example at house
size 10: exact shares `60/14`, `60/14`, `20/14`. -/
theorem example_table_10 :
    lowerQuota 14 10 6 = 4 ∧ lowerQuota 14 10 2 = 1 ∧
    shareRem 14 10 6 = 4 ∧ shareRem 14 10 2 = 6 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The floors and remainders at house size 11: exact shares
`66/14`, `66/14`, `22/14`. The floors are unchanged, but the
larger states' remainders have overtaken the small state's. -/
theorem example_table_11 :
    lowerQuota 14 11 6 = 4 ∧ lowerQuota 14 11 2 = 1 ∧
    shareRem 14 11 6 = 10 ∧ shareRem 14 11 2 = 8 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The allocation `(4, 4, 2)` really is a largest-remainder
allocation for populations `6, 6, 2` at house size 10. -/
theorem hamilton_6_6_2_10 : IsHamilton3 6 6 2 10 4 4 2 := by
  unfold IsHamilton3
  decide

/-- The allocation `(5, 5, 1)` really is a largest-remainder
allocation for populations `6, 6, 2` at house size 11. -/
theorem hamilton_6_6_2_11 : IsHamilton3 6 6 2 11 5 5 1 := by
  unfold IsHamilton3
  decide

/-- At house size 10 the allocation for populations `6, 6, 2` is
forced to be `(4, 4, 2)`: the single bonus seat goes to the third
state, whose remainder `6` beats `4` and `4`. -/
theorem alabama_allocations_10 {a b c : Nat}
    (H : IsHamilton3 6 6 2 10 a b c) : a = 4 ∧ b = 4 ∧ c = 2 := by
  obtain ⟨ha, hb, hc, htot, -, -, -, -, hac, -, hbc, -, -⟩ := H
  have ha' : a = 4 ∨ a = 5 := ha
  have hb' : b = 4 ∨ b = 5 := hb
  have hc' : c = 1 ∨ c = 2 := hc
  have hac' : a = 5 → c = 1 → 6 ≤ 4 := hac
  have hbc' : b = 5 → c = 1 → 6 ≤ 4 := hbc
  by_cases hcc : c = 2
  · omega
  · have hc1 : c = 1 := by omega
    have hab : a = 5 ∨ b = 5 := by omega
    rcases hab with h5 | h5
    · have := hac' h5 hc1
      omega
    · have := hbc' h5 hc1
      omega

/-- At house size 11 the allocation for populations `6, 6, 2` is
forced to be `(5, 5, 1)`: there are two bonus seats, and the
third state's remainder `8` now trails `10` and `10`. -/
theorem alabama_allocations_11 {a b c : Nat}
    (H : IsHamilton3 6 6 2 11 a b c) : a = 5 ∧ b = 5 ∧ c = 1 := by
  obtain ⟨ha, hb, hc, htot, -, -, -, -, -, -, -, hca, hcb⟩ := H
  have ha' : a = 4 ∨ a = 5 := ha
  have hb' : b = 4 ∨ b = 5 := hb
  have hc' : c = 1 ∨ c = 2 := hc
  have hca' : c = 2 → a = 4 → 10 ≤ 8 := hca
  have hcb' : c = 2 → b = 4 → 10 ≤ 8 := hcb
  by_cases hcc : c = 1
  · omega
  · have hc2 : c = 2 := by omega
    have hab : a = 4 ∨ b = 4 := by omega
    rcases hab with h4 | h4
    · have := hca' hc2 h4
      omega
    · have := hcb' hc2 h4
      omega

/-- The Alabama paradox for populations `6, 6, 2`: enlarging the
house from 10 to 11 seats takes a seat away from the third state
and gives one to each of the other two. This is the
`overtaking_mechanism` at the classical numbers; the forced
allocations above say the same thing state by state. -/
theorem alabama_paradox {a b c a' b' c' : Nat}
    (H : IsHamilton3 6 6 2 10 a b c)
    (H' : IsHamilton3 6 6 2 11 a' b' c') :
    a' = a + 1 ∧ b' = b + 1 ∧ c' + 1 = c :=
  overtaking_mechanism H H' rfl rfl rfl rfl (by decide) (by decide)
    (by decide) (by decide)

/-- A rule is house-monotone if no state ever loses a seat when
the house grows. -/
def HouseMonotone3 (f : Nat → Nat × Nat × Nat) : Prop :=
  ∀ h h' : Nat, h ≤ h' →
    (f h).1 ≤ (f h').1 ∧ (f h).2.1 ≤ (f h').2.1 ∧
      (f h).2.2 ≤ (f h').2.2

/-- No rule for populations `6, 6, 2` can return a
largest-remainder allocation at every house size and be
house-monotone. The largest-remainder rule, however ties are
broken, is not house-monotone. -/
theorem no_house_monotone_hamilton_rule :
    ¬ ∃ f : Nat → Nat × Nat × Nat,
      (∀ h : Nat, IsHamilton3 6 6 2 h (f h).1 (f h).2.1 (f h).2.2) ∧
      HouseMonotone3 f := by
  rintro ⟨f, hf, hm⟩
  have hpar := alabama_paradox (hf 10) (hf 11)
  have hmono := hm 10 11 (by decide)
  omega

end AlabamaParadox

#print axioms AlabamaParadox.overtaking_mechanism
#print axioms AlabamaParadox.alabama_paradox
#print axioms AlabamaParadox.no_house_monotone_hamilton_rule
