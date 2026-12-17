/-!
# FairLottery — a weighted lottery whose fairness is exact, not approximate

Lotteries decide real allocations: tied seats after an apportionment,
places in an oversubscribed school, jury and citizens'-assembly
selection by lot (sortition), scarce permits. The fairness claim made
for such a draw is that each entrant's chance is exactly proportional
to their weight — equal weights, equal chances. This file formalizes
that claim in core Lean 4 as exact natural-number arithmetic and
proves it, including the form in which lotteries are actually run
from a published seed: over one complete cycle of seeds, every
entrant wins exactly as many times as their weight. No rationals and
no floating point appear; proportionality is stated by
cross-multiplication.

## The model

An entrant list is a list of pairs `(i, w)`: entrant identifier `i`
with weight `w` (tickets, votes, population share scaled to an
integer, or simply `1` for an unweighted draw). The same identifier
may appear in several entries; its weight is the sum.

* `totalWeight es` — the sum of all weights: the number of tickets.
* `weightOf i es` — entrant `i`'s total weight.
* `expand es` — the ticket drum: each identifier repeated as many
  times as its weight. Drawing is picking a position in this list.
* `draw es r` — the winner at ticket position `r`, or `none` past
  the end of the drum.
* `seedDraw es s` — the seeded draw used in practice: the winner at
  position `s % totalWeight es`, so any published seed number names
  a winner deterministically and anyone can recompute it.
* `winsInCycle es i` — how many seeds in one complete cycle
  `0, …, totalWeight es - 1` make entrant `i` the winner.

## What is machine-checked

* `expand_length`, `countIn_expand` — the drum holds exactly
  `totalWeight es` tickets, and entrant `i` holds exactly
  `weightOf i es` of them. This is the whole fairness content in
  counting form.
* `winsInCycle_eq_weightOf` — over one complete cycle of seeds,
  entrant `i` wins exactly `weightOf i es` times. A seed chosen
  uniformly from a complete cycle therefore gives each entrant a
  chance exactly proportional to their weight, with no rounding.
* `wins_proportional` — the same statement cross-multiplied:
  `wins i * weight j = wins j * weight i` for any two entrants.
* `wins_eq_of_weight_eq` — equal weights win equally often; in
  particular an unweighted draw is exactly even.
* `zero_weight_never_wins` and `exists_seed_of_weight_pos` — an
  entrant with weight zero can never win, and every entrant with
  positive weight wins for some seed: nobody is silently excluded
  and nobody weightless slips in.
* `seedDraw_ne_none` — when the total weight is positive, every
  seed names a winner; the draw never falls through.
* `seedDraw_periodic` — seeds repeat with period `totalWeight es`,
  so the complete-cycle count is the whole story for seeded draws.
* `tieBreak_wins` — the unweighted special case used for tie-breaks
  and sortition: with one ticket each and no duplicate identifiers,
  every listed candidate wins for exactly one seed in the cycle, and
  an unlisted identifier wins for none.
* `weightOf_scale`, `totalWeight_scale` — multiplying every weight
  by the same factor multiplies every win count and the cycle length
  by that factor, so refining the ticket unit does not change the
  shares.

## Honest limits

The file is self-contained (core Lean only, no imports). It proves
fairness of the counting rule, not of the randomness: that the seed
is uniform over a complete cycle, unpredictable, and not chosen
after seeing the entrant list are properties of the seed ceremony
(public randomness beacons, commit-and-reveal, physical draws),
outside this layer. If seeds are drawn uniformly from a range whose
size is not a multiple of the total weight, the modulo reduction
leaves a bias of at most one seed per entrant; the exact statement
proved here is the complete-cycle one, and a careful operator
chooses the seed range accordingly. Weights are natural numbers, so
shares must be scaled to integers before the draw; how that scaling
rounds is a policy choice the theorems take as given. Identifiers
are natural numbers taken at face value. This is a formal prototype
of the lottery rule, not a lottery system.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace FairLottery

/-- How many times identifier `i` occurs in a list. -/
def countIn (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if a = i then 1 else 0) + countIn i l

/-- How many entries of a list satisfy a boolean test. -/
def countWhere (p : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => (if p a then 1 else 0) + countWhere p l

/-- Total weight of an entrant list: the number of tickets. -/
def totalWeight : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: es => w + totalWeight es

/-- Total weight of entrant `i`, summed over all its entries. -/
def weightOf (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (j, w) :: es => (if j = i then w else 0) + weightOf i es

/-- The ticket drum: each identifier repeated as many times as its
weight, entry by entry. -/
def expand : List (Nat × Nat) → List Nat
  | [] => []
  | (i, w) :: es => List.replicate w i ++ expand es

/-- The winner at ticket position `r`; `none` past the end. -/
def draw (es : List (Nat × Nat)) (r : Nat) : Option Nat :=
  (expand es)[r]?

/-- The seeded draw: seed `s` names the ticket at position
`s % totalWeight es`. -/
def seedDraw (es : List (Nat × Nat)) (s : Nat) : Option Nat :=
  draw es (s % totalWeight es)

/-- How many seeds in one complete cycle make entrant `i` win. -/
def winsInCycle (es : List (Nat × Nat)) (i : Nat) : Nat :=
  countWhere (fun s => decide (seedDraw es s = some i))
    (List.range (totalWeight es))

theorem countIn_append (i : Nat) (l₁ l₂ : List Nat) :
    countIn i (l₁ ++ l₂) = countIn i l₁ + countIn i l₂ := by
  induction l₁ with
  | nil => simp [countIn]
  | cons a l ih => simp [countIn, ih, Nat.add_assoc]

theorem countIn_replicate (i j w : Nat) :
    countIn i (List.replicate w j) = if j = i then w else 0 := by
  induction w with
  | zero => simp [countIn]
  | succ w ih =>
    by_cases h : j = i
    · subst h
      simp [List.replicate_succ, countIn, ih, Nat.add_comm]
    · simp [List.replicate_succ, countIn, ih, h]

theorem countIn_eq_zero_of_not_mem {i : Nat} {l : List Nat}
    (h : i ∉ l) : countIn i l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a ≠ i := fun he => h (he ▸ List.Mem.head l)
    have hl : i ∉ l := fun hm => h (List.mem_cons_of_mem a hm)
    simp [countIn, ha, ih hl]

theorem countIn_pos_iff_mem (i : Nat) (l : List Nat) :
    0 < countIn i l ↔ i ∈ l := by
  induction l with
  | nil => simp [countIn]
  | cons a l ih =>
    by_cases h : a = i
    · subst h
      constructor
      · intro _
        exact List.Mem.head l
      · intro _
        have hcc : countIn a (a :: l) = 1 + countIn a l := by
          simp [countIn]
        omega
    · have : countIn i (a :: l) = countIn i l := by simp [countIn, h]
      rw [this]
      constructor
      · intro hp
        exact List.mem_cons_of_mem a (ih.mp hp)
      · intro hm
        cases hm with
        | head => exact absurd rfl h
        | tail _ hm => exact ih.mpr hm

theorem countWhere_congr {p q : Nat → Bool} {l : List Nat}
    (h : ∀ a ∈ l, p a = q a) : countWhere p l = countWhere q l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (List.Mem.head l)
    have hl : ∀ x ∈ l, p x = q x :=
      fun x hx => h x (List.mem_cons_of_mem a hx)
    simp [countWhere, ha, ih hl]

theorem countWhere_all {p : Nat → Bool} {l : List Nat}
    (h : ∀ a ∈ l, p a = true) : countWhere p l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (List.Mem.head l)
    have hl : ∀ x ∈ l, p x = true :=
      fun x hx => h x (List.mem_cons_of_mem a hx)
    simp [countWhere, ha, ih hl, Nat.add_comm]

theorem range_succ_map (n : Nat) :
    List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 1 + 1)
        = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = (0 :: (List.range n).map (· + 1)) ++ [n + 1] := by rw [ih]
      _ = 0 :: ((List.range n).map (· + 1) ++ [n + 1]) := rfl
      _ = 0 :: ((List.range (n + 1)).map (· + 1)) := by
          simp [List.range_succ]

theorem countWhere_map_succ (p : Nat → Bool) (l : List Nat) :
    countWhere p (l.map (· + 1)) = countWhere (fun r => p (r + 1)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [countWhere, ih]

/-- Counting the positions of a list that hold `i` gives the number
of occurrences of `i`: the bridge between seeds and tickets. -/
theorem countWhere_range_get (l : List Nat) (i : Nat) :
    countWhere (fun r => decide (l[r]? = some i))
        (List.range l.length)
      = countIn i l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hlen : (a :: l).length = l.length + 1 := rfl
    rw [hlen, range_succ_map]
    simp only [countWhere]
    rw [countWhere_map_succ]
    have hstep : (fun r => decide ((a :: l)[r + 1]? = some i))
        = (fun r => decide (l[r]? = some i)) := rfl
    rw [hstep, ih]
    by_cases h : a = i <;> simp [countIn, h]

theorem expand_length (es : List (Nat × Nat)) :
    (expand es).length = totalWeight es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨i, w⟩ := e
    simp [expand, totalWeight, ih]

theorem countIn_expand (es : List (Nat × Nat)) (i : Nat) :
    countIn i (expand es) = weightOf i es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    simp [expand, weightOf, countIn_append, countIn_replicate, ih]

theorem weightOf_le_total (es : List (Nat × Nat)) (i : Nat) :
    weightOf i es ≤ totalWeight es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    by_cases h : j = i <;> simp [weightOf, totalWeight, h] <;> omega

theorem mem_expand_iff (es : List (Nat × Nat)) (i : Nat) :
    i ∈ expand es ↔ 0 < weightOf i es := by
  rw [← countIn_expand, countIn_pos_iff_mem]

theorem mem_of_get {l : List Nat} {r i : Nat}
    (h : l[r]? = some i) : i ∈ l := by
  induction l generalizing r with
  | nil => simp at h
  | cons a l ih =>
    cases r with
    | zero =>
      have : a = i := by simpa using h
      subst this
      exact List.Mem.head l
    | succ r => exact List.mem_cons_of_mem a (ih h)

theorem exists_get_of_mem {l : List Nat} {i : Nat} (h : i ∈ l) :
    ∃ r, r < l.length ∧ l[r]? = some i := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨0, by simp, rfl⟩
    | tail _ hm =>
      obtain ⟨r, hr, hg⟩ := ih hm
      exact ⟨r + 1, by simp [hr], hg⟩

theorem get_ne_none_of_lt {l : List Nat} {r : Nat}
    (h : r < l.length) : l[r]? ≠ none := by
  induction l generalizing r with
  | nil => simp at h
  | cons a l ih =>
    cases r with
    | zero => simp
    | succ r =>
      have : r < l.length := by simpa using h
      exact ih this

/-- A winner always has positive weight. -/
theorem weight_pos_of_draw {es : List (Nat × Nat)} {r i : Nat}
    (h : draw es r = some i) : 0 < weightOf i es :=
  (mem_expand_iff es i).mp (mem_of_get h)

/-- An entrant with weight zero can never win, for any ticket
position and hence for any seed. -/
theorem zero_weight_never_wins {es : List (Nat × Nat)} {i : Nat}
    (h : weightOf i es = 0) (r : Nat) : draw es r ≠ some i := by
  intro hd
  have := weight_pos_of_draw hd
  omega

/-- Every entrant with positive weight wins for some ticket
position inside the drum: nobody with tickets is excluded. -/
theorem exists_draw_of_weight_pos {es : List (Nat × Nat)} {i : Nat}
    (h : 0 < weightOf i es) :
    ∃ r, r < totalWeight es ∧ draw es r = some i := by
  obtain ⟨r, hr, hg⟩ :=
    exists_get_of_mem ((mem_expand_iff es i).mpr h)
  rw [expand_length] at hr
  exact ⟨r, hr, hg⟩

/-- When the total weight is positive, every seed names a winner. -/
theorem seedDraw_ne_none {es : List (Nat × Nat)}
    (h : 0 < totalWeight es) (s : Nat) : seedDraw es s ≠ none := by
  unfold seedDraw draw
  apply get_ne_none_of_lt
  rw [expand_length]
  exact Nat.mod_lt s h

/-- Seeds repeat with period the total weight. -/
theorem seedDraw_periodic (es : List (Nat × Nat)) (s : Nat) :
    seedDraw es (s + totalWeight es) = seedDraw es s := by
  unfold seedDraw
  rw [Nat.add_mod_right]

/-- The fairness theorem: over one complete cycle of seeds, entrant
`i` wins exactly `weightOf i es` times. -/
theorem winsInCycle_eq_weightOf (es : List (Nat × Nat)) (i : Nat) :
    winsInCycle es i = weightOf i es := by
  unfold winsInCycle
  have hcongr : countWhere (fun s => decide (seedDraw es s = some i))
        (List.range (totalWeight es))
      = countWhere (fun s => decide (draw es s = some i))
        (List.range (totalWeight es)) := by
    apply countWhere_congr
    intro s hs
    have hslt : s < totalWeight es := List.mem_range.mp hs
    unfold seedDraw
    rw [Nat.mod_eq_of_lt hslt]
  rw [hcongr, ← expand_length es]
  show countWhere (fun s => decide ((expand es)[s]? = some i))
      (List.range (expand es).length) = weightOf i es
  rw [countWhere_range_get, countIn_expand]

/-- Proportionality cross-multiplied, with no division anywhere:
win counts stand in exactly the ratio of the weights. -/
theorem wins_proportional (es : List (Nat × Nat)) (i j : Nat) :
    winsInCycle es i * weightOf j es
      = winsInCycle es j * weightOf i es := by
  rw [winsInCycle_eq_weightOf, winsInCycle_eq_weightOf,
    Nat.mul_comm]

/-- Equal weights win equally often. -/
theorem wins_eq_of_weight_eq {es : List (Nat × Nat)} {i j : Nat}
    (h : weightOf i es = weightOf j es) :
    winsInCycle es i = winsInCycle es j := by
  rw [winsInCycle_eq_weightOf, winsInCycle_eq_weightOf, h]

/-- More weight never means fewer wins in the cycle. -/
theorem wins_mono_weight {es es' : List (Nat × Nat)} {i : Nat}
    (h : weightOf i es ≤ weightOf i es') :
    winsInCycle es i ≤ winsInCycle es' i := by
  rw [winsInCycle_eq_weightOf, winsInCycle_eq_weightOf]
  exact h

/-- Every seed in the cycle names some winner, so the win counts
over the cycle account for the whole cycle. -/
theorem cycle_all_decided {es : List (Nat × Nat)}
    (h : 0 < totalWeight es) :
    countWhere (fun s => decide (seedDraw es s ≠ none))
        (List.range (totalWeight es))
      = totalWeight es := by
  rw [countWhere_all (fun s _ => by
    simp [seedDraw_ne_none h s]), List.length_range]

theorem totalWeight_map_one (cs : List Nat) :
    totalWeight (cs.map (fun i => (i, 1))) = cs.length := by
  induction cs with
  | nil => rfl
  | cons a cs ih => simp [totalWeight, ih, Nat.add_comm]

theorem weightOf_map_one (cs : List Nat) (i : Nat) :
    weightOf i (cs.map (fun j => (j, 1))) = countIn i cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    by_cases h : a = i <;> simp [weightOf, countIn, ih, h]

theorem countIn_eq_one_of_nodup_mem {cs : List Nat} {i : Nat}
    (hnd : cs.Nodup) (hm : i ∈ cs) : countIn i cs = 1 := by
  induction cs with
  | nil => cases hm
  | cons a cs ih =>
    rw [List.nodup_cons] at hnd
    by_cases h : a = i
    · subst h
      have : countIn a cs = 0 := countIn_eq_zero_of_not_mem hnd.1
      simp [countIn, this]
    · have hm' : i ∈ cs := by
        cases hm with
        | head => exact absurd rfl h
        | tail _ hm => exact hm
      have := ih hnd.2 hm'
      simp [countIn, h, this]

/-- The unweighted draw used for tie-breaks and sortition: one
ticket each, no duplicate identifiers, and every listed candidate
wins for exactly one seed in the cycle — exactly even chances. -/
theorem tieBreak_wins {cs : List Nat} (hnd : cs.Nodup) {i : Nat}
    (hm : i ∈ cs) :
    winsInCycle (cs.map (fun j => (j, 1))) i = 1 := by
  rw [winsInCycle_eq_weightOf, weightOf_map_one]
  exact countIn_eq_one_of_nodup_mem hnd hm

/-- An identifier not on the candidate list wins for no seed. -/
theorem tieBreak_not_listed {cs : List Nat} {i : Nat}
    (hm : i ∉ cs) :
    winsInCycle (cs.map (fun j => (j, 1))) i = 0 := by
  rw [winsInCycle_eq_weightOf, weightOf_map_one]
  exact countIn_eq_zero_of_not_mem hm

/-- Scaling every weight by `k` scales each entrant's weight by
`k`, so refining the ticket unit leaves the shares unchanged. -/
theorem weightOf_scale (es : List (Nat × Nat)) (k i : Nat) :
    weightOf i (es.map (fun e => (e.1, k * e.2)))
      = k * weightOf i es := by
  induction es with
  | nil => simp [weightOf]
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    by_cases h : j = i <;>
      simp [weightOf, ih, h, Nat.mul_add]

theorem totalWeight_scale (es : List (Nat × Nat)) (k : Nat) :
    totalWeight (es.map (fun e => (e.1, k * e.2)))
      = k * totalWeight es := by
  induction es with
  | nil => simp [totalWeight]
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    simp [totalWeight, ih, Nat.mul_add]

example : expand [(0, 2), (1, 1)] = [0, 0, 1] := by decide

example : winsInCycle [(0, 2), (1, 1)] 0 = 2 := by decide

example : winsInCycle [(0, 2), (1, 1)] 1 = 1 := by decide

example : seedDraw [(0, 2), (1, 1)] 5 = some 1 := by decide

example : winsInCycle ([10, 20, 30].map (fun j => (j, 1))) 20 = 1 := by
  decide

#print axioms winsInCycle_eq_weightOf
#print axioms wins_proportional
#print axioms zero_weight_never_wins
#print axioms seedDraw_ne_none
#print axioms tieBreak_wins
#print axioms weightOf_scale

end FairLottery
