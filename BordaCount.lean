/-!
# BordaCount — the Borda count, with its basic properties proved

Ranked ballots are tallied everywhere: committee and board elections,
citizens' assemblies, award shortlists, prioritisation exercises, and
the aggregation of ranked lists in recommender and search systems.
The Borda count is the classical positional rule for such ballots:
with `m` candidates, a ballot awards `m - 1` points to its first
candidate, `m - 2` to the second, and so on down to `0`. This file
formalizes the rule in core Lean 4 and proves its basic properties,
including the equivalent pairwise form: a candidate's Borda score is
exactly the number of pairwise comparisons it wins, summed over all
opponents and all ballots.

## The model

Candidates are natural-number identifiers. A ballot is a list of
identifiers, best first; a profile is a list of ballots. The
candidate list `cs` fixes the field.

* `points ballot a` — the positional points `a` receives from one
  ballot: the number of candidates ranked below its first occurrence
  (`0` if `a` is absent). On a complete ballot of length `m` this is
  `m - 1, m - 2, …, 0` by position.
* `positionalScore profile a` — the sum of `points` over all ballots:
  the Borda score as usually computed.
* `beatsB ballot a b` — whether `a` is ranked strictly above `b` on
  one ballot.
* `pairwise profile a b` — the number of ballots ranking `a` above
  `b`: the head-to-head tally.
* `bordaScore cs profile a` — the sum of `pairwise profile a d` over
  all opponents `d` in `cs`: the Borda score in pairwise form.
* `IsWinner`, `IsStrictWinner` — highest score (ties allowed), and
  strictly highest score, among the candidate list.

## What is machine-checked

* `positional_eq_borda` — the two definitions agree: when every
  ballot is a permutation of the candidate list (complete ballots, no
  duplicates), the positional score equals the pairwise score. The
  per-ballot step is `points_eq_sum_beats`.
* `two_mul_total_score` — the points are all accounted for: twice the
  sum of all candidates' scores is
  `(#ballots) * m * (m - 1)`, i.e. each ballot distributes exactly
  `m * (m - 1) / 2` points, no more and no less.
* `pareto_lt` — Pareto (unanimity): if every ballot ranks `a` above
  `b` and there is at least one ballot, then `b`'s score is strictly
  below `a`'s; in particular `b` cannot win (`pareto_not_winner`).
  The proof goes through transitivity and antisymmetry of `beatsB`
  on a single ballot.
* `bordaScore_append`, `winner_append_of_winner`,
  `strictWinner_append_of_strictWinner` — reinforcement
  (consistency): scores add over a union of two electorates, so a
  candidate who wins in each part wins in the whole.
* `bordaScore_profile_perm`, `bordaScore_cs_perm` — anonymity and
  candidate-order irrelevance: permuting the ballots, or permuting
  the candidate list, changes no score.
* `bordaScore_rename` — neutrality: renaming every candidate by an
  injective map renames the scores accordingly; the rule treats
  labels even-handedly.
* `exists_winner` — a winner always exists when the field is
  nonempty.
* `bordaScore_add_le` — no score exceeds `(m - 1) * #ballots`, the
  unanimous-first-place maximum.
* Two worked counterexamples, checked by `decide` at the end: the
  Borda winner need not be the Condorcet winner (a candidate beating
  every rival head-to-head can still lose), and removing a losing
  candidate can flip the winner (independence of irrelevant
  alternatives fails). These are properties of the rule, stated
  neutrally; whether they matter is a policy choice the theorems
  take as given.

## Honest limits

The file is self-contained (core Lean only, no imports). Ballots in
the main theorems are complete rankings of the candidate list
(permutations of `cs`); truncated ballots, tied ranks, and
equal-rank points conventions are not covered. Identifiers are
natural numbers taken at face value. Strategic voting, clone
independence, and computational questions are outside this layer.
This is a formal prototype of the tallying rule, not a voting
system.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace BordaCount

/-- Sum of `f` over a list, in list order. -/
def sumOver {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + sumOver xs f

/-- No duplicate entries, stated directly so the file needs no
library lemmas about it. -/
def Nodup : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Nodup xs

/-- Boolean membership test for candidate identifiers. -/
def containsB : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, a => (x == a) || containsB xs a

/-- Whether `a` is ranked strictly above `b` on one ballot: the
first of the two to appear is `a`, and `b` appears below it. -/
def beatsB : List Nat → Nat → Nat → Bool
  | [], _, _ => false
  | x :: xs, a, b =>
      if a = b then false
      else if x = a then containsB xs b
      else if x = b then false
      else beatsB xs a b

/-- Positional Borda points from one ballot: the number of entries
below the first occurrence of `a`, and `0` if `a` is absent. -/
def points : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, a => if x = a then xs.length else points xs a

/-- Head-to-head tally: the number of ballots ranking `a` above
`b`. -/
def pairwise (profile : List (List Nat)) (a b : Nat) : Nat :=
  sumOver profile (fun ballot => if beatsB ballot a b then 1 else 0)

/-- The Borda score in pairwise form: pairwise wins summed over all
opponents in the candidate list. -/
def bordaScore (cs : List Nat) (profile : List (List Nat)) (a : Nat) :
    Nat :=
  sumOver cs (fun d => pairwise profile a d)

/-- The Borda score in positional form: points summed over all
ballots. -/
def positionalScore (profile : List (List Nat)) (a : Nat) : Nat :=
  sumOver profile (fun ballot => points ballot a)

/-- Highest score among the candidate list, ties allowed. -/
def IsWinner (cs : List Nat) (profile : List (List Nat)) (a : Nat) :
    Prop :=
  a ∈ cs ∧ ∀ d ∈ cs, bordaScore cs profile d ≤ bordaScore cs profile a

/-- Strictly highest score among the candidate list. -/
def IsStrictWinner (cs : List Nat) (profile : List (List Nat))
    (a : Nat) : Prop :=
  a ∈ cs ∧ ∀ d ∈ cs, d ≠ a →
    bordaScore cs profile d < bordaScore cs profile a

/-! ## Summation lemmas -/

theorem sumOver_congr_mem {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : sumOver xs f = sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = g x := h x (by simp)
    have ih' : sumOver xs f = sumOver xs g :=
      ih (fun y hy => h y (by simp [hy]))
    simp [sumOver, hx, ih']

theorem sumOver_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumOver (xs ++ ys) f = sumOver xs f + sumOver ys f := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih => simp [sumOver, ih, Nat.add_assoc]

theorem sumOver_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumOver xs (fun x => f x + g x) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]; omega

theorem sumOver_perm {α : Type} {xs ys : List α} (h : xs.Perm ys)
    (f : α → Nat) : sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumOver, ih]
  | swap x y xs => simp [sumOver]; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem sumOver_le {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumOver xs f ≤ sumOver xs g := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    have hx : f x ≤ g x := h x (by simp)
    have ih' : sumOver xs f ≤ sumOver xs g :=
      ih (fun y hy => h y (by simp [hy]))
    simp [sumOver]; omega

theorem sumOver_lt_of_le_of_lt_mem {xs : List Nat} {f g : Nat → Nat}
    {b : Nat} (hb : b ∈ xs) (hle : ∀ d ∈ xs, f d ≤ g d)
    (hlt : f b < g b) : sumOver xs f < sumOver xs g := by
  induction xs with
  | nil => simp at hb
  | cons x xs ih =>
    by_cases hxb : x = b
    · subst hxb
      have htail : sumOver xs f ≤ sumOver xs g :=
        sumOver_le (fun d hd => hle d (by simp [hd]))
      simp [sumOver]; omega
    · have hb' : b ∈ xs := by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact absurd rfl hxb
        · exact hb
      have ih' : sumOver xs f < sumOver xs g :=
        ih hb' (fun d hd => hle d (by simp [hd]))
      have hx : f x ≤ g x := hle x (by simp)
      simp [sumOver]; omega

theorem sumOver_le_const {α : Type} {xs : List α} {f : α → Nat}
    {k : Nat} (h : ∀ x ∈ xs, f x ≤ k) :
    sumOver xs f ≤ xs.length * k := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    have hx : f x ≤ k := h x (by simp)
    have ih' : sumOver xs f ≤ xs.length * k :=
      ih (fun y hy => h y (by simp [hy]))
    simp only [sumOver, List.length_cons, Nat.succ_mul]
    omega

theorem sumOver_const_one {α : Type} (xs : List α) :
    sumOver xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumOver, ih, List.length_cons]
    omega

theorem sumOver_zero {α : Type} (xs : List α) :
    sumOver xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

theorem sumOver_map {α β : Type} (xs : List α) (g : α → β)
    (f : β → Nat) :
    sumOver (xs.map g) f = sumOver xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOver, ih]

theorem sumOver_swap {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    sumOver xs (fun x => sumOver ys (fun y => f x y))
      = sumOver ys (fun y => sumOver xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sumOver, sumOver_zero]
  | cons x xs ih =>
    simp only [sumOver, ih]
    rw [← sumOver_add]

/-! ## Membership, duplicates, and the ranking relation -/

theorem containsB_eq_true_iff {xs : List Nat} {a : Nat} :
    containsB xs a = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [containsB]
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; simp [containsB]
    · have hbeq : (x == a) = false := by
        simp [BEq.beq, hx]
      simp [containsB, hbeq, ih, Ne.symm hx]

theorem nodup_of_perm {xs ys : List Nat} (h : xs.Perm ys)
    (hnd : Nodup ys) : Nodup xs := by
  induction h with
  | nil => exact hnd
  | cons x h ih =>
    obtain ⟨hx, hnd'⟩ := hnd
    refine ⟨?_, ih hnd'⟩
    intro hmem
    exact hx ((List.Perm.mem_iff h).mp hmem)
  | swap x y xs =>
    obtain ⟨hy, hx, hnd'⟩ := hnd
    refine ⟨?_, ?_, hnd'⟩
    · intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hy (by simp)
      · exact hx hmem
    · intro hmem
      exact hy (by simp [hmem])
  | trans _ _ ih1 ih2 => exact ih1 (ih2 hnd)

theorem beatsB_self (ballot : List Nat) (a : Nat) :
    beatsB ballot a a = false := by
  cases ballot with
  | nil => rfl
  | cons x xs => simp [beatsB]

theorem beatsB_fst_mem {ballot : List Nat} {a b : Nat}
    (h : beatsB ballot a b = true) : a ∈ ballot := by
  induction ballot with
  | nil => simp [beatsB] at h
  | cons x xs ih =>
    by_cases hab : a = b
    · subst hab; simp [beatsB_self] at h
    · by_cases hxa : x = a
      · simp [hxa]
      · by_cases hxb : x = b
        · simp [beatsB, hab, Ne.symm hab, hxb] at h
        · have h' : beatsB xs a b = true := by
            simpa [beatsB, hab, hxa, hxb] using h
          simp [ih h']

theorem beatsB_snd_mem {ballot : List Nat} {a b : Nat}
    (h : beatsB ballot a b = true) : b ∈ ballot := by
  induction ballot with
  | nil => simp [beatsB] at h
  | cons x xs ih =>
    by_cases hab : a = b
    · subst hab; simp [beatsB_self] at h
    · by_cases hxa : x = a
      · have h' : containsB xs b = true := by
          simpa [beatsB, hab, hxa] using h
        simp [containsB_eq_true_iff.mp h']
      · by_cases hxb : x = b
        · simp [hxb]
        · have h' : beatsB xs a b = true := by
            simpa [beatsB, hab, hxa, hxb] using h
          simp [ih h']

theorem beatsB_antisymm {ballot : List Nat} {a b : Nat}
    (h : beatsB ballot a b = true) : beatsB ballot b a = false := by
  induction ballot with
  | nil => simp [beatsB] at h
  | cons x xs ih =>
    by_cases hab : a = b
    · subst hab; simp [beatsB_self] at h
    · have hba : b ≠ a := fun e => hab e.symm
      by_cases hxa : x = a
      · simp [beatsB, hba, hxa, hab]
      · by_cases hxb : x = b
        · simp [beatsB, hab, Ne.symm hab, hxb] at h
        · have h' : beatsB xs a b = true := by
            simpa [beatsB, hab, hxa, hxb] using h
          simp [beatsB, hba, hxb, hxa, ih h']

theorem beatsB_trans {ballot : List Nat} {a b d : Nat}
    (hab : beatsB ballot a b = true)
    (hbd : beatsB ballot b d = true) :
    beatsB ballot a d = true := by
  induction ballot with
  | nil => simp [beatsB] at hab
  | cons x xs ih =>
    by_cases had : a = d
    · subst had
      rw [beatsB_antisymm hab] at hbd
      simp at hbd
    · by_cases hab' : a = b
      · subst hab'; exact hbd
      · by_cases hbd' : b = d
        · subst hbd'; exact hab
        · by_cases hxa : x = a
          · have hmem : d ∈ xs := by
              have hd : d ∈ x :: xs := beatsB_snd_mem hbd
              simp only [List.mem_cons] at hd
              rcases hd with rfl | hd
              · exact absurd hxa.symm had
              · exact hd
            simp [beatsB, had, hxa,
              containsB_eq_true_iff.mpr hmem]
          · by_cases hxb : x = b
            · simp [beatsB, hab', Ne.symm hab', hxb] at hab
            · by_cases hxd : x = d
              · simp [beatsB, hbd', Ne.symm hbd', hxd] at hbd
              · have hab'' : beatsB xs a b = true := by
                  simpa [beatsB, hab', hxa, hxb] using hab
                have hbd'' : beatsB xs b d = true := by
                  simpa [beatsB, hbd', hxb, hxd] using hbd
                simp [beatsB, had, hxa, hxd, ih hab'' hbd'']

/-! ## Positional points -/

theorem points_of_not_mem {ballot : List Nat} {a : Nat}
    (h : a ∉ ballot) : points ballot a = 0 := by
  induction ballot with
  | nil => rfl
  | cons x xs ih =>
    have hxa : x ≠ a := fun e => h (by simp [e])
    have h' : a ∉ xs := fun hm => h (by simp [hm])
    simp [points, hxa, ih h']

theorem points_lt_length_of_mem {ballot : List Nat} {a : Nat}
    (h : a ∈ ballot) : points ballot a < ballot.length := by
  induction ballot with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hxa : x = a
    · simp [points, hxa]
    · have h' : a ∈ xs := by
        simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact absurd rfl hxa
        · exact h
      have := ih h'
      simp only [points, hxa, ite_false, List.length_cons]
      omega

theorem points_eq_sum_beats {ballot : List Nat} (hnd : Nodup ballot)
    (a : Nat) :
    points ballot a
      = sumOver ballot (fun d => if beatsB ballot a d then 1 else 0) := by
  induction ballot with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hnd'⟩ := hnd
    by_cases hxa : x = a
    · subst hxa
      have hsum : sumOver xs
            (fun d => if beatsB (x :: xs) x d then 1 else 0)
          = xs.length := by
        rw [← sumOver_const_one xs]
        apply sumOver_congr_mem
        intro d hd
        have hxd : x ≠ d := fun e => hx (e ▸ hd)
        simp [beatsB, hxd, containsB_eq_true_iff.mpr hd]
      simp [points, sumOver, beatsB_self, hsum]
    · have hhead : (if beatsB (x :: xs) a x then 1 else 0) = 0 := by
        have hax : a ≠ x := fun e => hxa e.symm
        simp [beatsB, hax, hxa]
      have htail : sumOver xs
            (fun d => if beatsB (x :: xs) a d then 1 else 0)
          = sumOver xs (fun d => if beatsB xs a d then 1 else 0) := by
        apply sumOver_congr_mem
        intro d hd
        by_cases had : a = d
        · subst had; simp [beatsB_self]
        · have hxd : x ≠ d := fun e => hx (e ▸ hd)
          simp [beatsB, had, hxa, hxd]
      simp [points, hxa, sumOver, hhead, htail, ih hnd']

theorem two_mul_sum_points_self {ballot : List Nat}
    (hnd : Nodup ballot) :
    2 * sumOver ballot (fun a => points ballot a)
      = ballot.length * (ballot.length - 1) := by
  induction ballot with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hnd'⟩ := hnd
    have htail : sumOver xs (fun a => points (x :: xs) a)
        = sumOver xs (fun a => points xs a) := by
      apply sumOver_congr_mem
      intro d hd
      have hxd : x ≠ d := fun e => hx (e ▸ hd)
      simp [points, hxd]
    have hsum : sumOver (x :: xs) (fun a => points (x :: xs) a)
        = xs.length + sumOver xs (fun a => points xs a) := by
      calc sumOver (x :: xs) (fun a => points (x :: xs) a)
          = points (x :: xs) x
            + sumOver xs (fun a => points (x :: xs) a) := rfl
        _ = xs.length + sumOver xs (fun a => points xs a) := by
            rw [htail]; simp [points]
    rw [hsum]
    have ih' := ih hnd'
    cases hlen : xs.length with
    | zero => simp [hlen] at ih' ⊢; omega
    | succ k =>
      simp only [List.length_cons, hlen] at ih' ⊢
      simp [Nat.succ_mul, Nat.mul_succ, Nat.mul_add] at ih' ⊢
      omega

/-! ## The pairwise tally -/

theorem pairwise_self (profile : List (List Nat)) (a : Nat) :
    pairwise profile a a = 0 := by
  unfold pairwise
  calc sumOver profile
        (fun ballot => if beatsB ballot a a then 1 else 0)
      = sumOver profile (fun _ => 0) := by
        apply sumOver_congr_mem
        intro ballot _
        simp [beatsB_self]
    _ = 0 := sumOver_zero profile

theorem pairwise_le_length (profile : List (List Nat)) (a b : Nat) :
    pairwise profile a b ≤ profile.length := by
  have h := sumOver_le_const (xs := profile)
    (f := fun ballot => if beatsB ballot a b then 1 else 0) (k := 1)
    (by intro ballot _; by_cases hb : beatsB ballot a b <;> simp [hb])
  simpa [pairwise] using h

theorem pairwise_append (p₁ p₂ : List (List Nat)) (a b : Nat) :
    pairwise (p₁ ++ p₂) a b
      = pairwise p₁ a b + pairwise p₂ a b := by
  simp [pairwise, sumOver_append]

/-! ## The two definitions agree, and the total is exact -/

theorem positional_eq_borda {cs : List Nat}
    {profile : List (List Nat)} (hnd : Nodup cs)
    (hperm : ∀ ballot ∈ profile, ballot.Perm cs) (a : Nat) :
    positionalScore profile a = bordaScore cs profile a := by
  calc positionalScore profile a
      = sumOver profile (fun ballot =>
          sumOver cs (fun d => if beatsB ballot a d then 1 else 0)) := by
        unfold positionalScore
        apply sumOver_congr_mem
        intro ballot hballot
        have hndb : Nodup ballot :=
          nodup_of_perm (hperm ballot hballot) hnd
        rw [points_eq_sum_beats hndb a]
        exact sumOver_perm (hperm ballot hballot) _
    _ = sumOver cs (fun d => sumOver profile (fun ballot =>
          if beatsB ballot a d then 1 else 0)) :=
        sumOver_swap profile cs _
    _ = bordaScore cs profile a := rfl

theorem two_mul_sumOver_profile_aux {cs : List Nat} (hnd : Nodup cs) :
    ∀ profile : List (List Nat),
      (∀ ballot ∈ profile, ballot.Perm cs) →
      2 * sumOver profile
          (fun ballot => sumOver ballot (fun a => points ballot a))
        = profile.length * (cs.length * (cs.length - 1)) := by
  intro profile
  induction profile with
  | nil => intro _; simp [sumOver]
  | cons ballot profile ih =>
    intro hperm
    have hperm' : ∀ b ∈ profile, b.Perm cs :=
      fun b hb => hperm b (by simp [hb])
    have ih' := ih hperm'
    have hlen : ballot.length = cs.length :=
      (hperm ballot (by simp)).length_eq
    have hndb : Nodup ballot :=
      nodup_of_perm (hperm ballot (by simp)) hnd
    have htwo := two_mul_sum_points_self hndb
    rw [hlen] at htwo
    simp only [sumOver, List.length_cons, Nat.succ_mul]
    omega

theorem two_mul_total_score {cs : List Nat}
    {profile : List (List Nat)} (hnd : Nodup cs)
    (hperm : ∀ ballot ∈ profile, ballot.Perm cs) :
    2 * sumOver cs (fun a => bordaScore cs profile a)
      = profile.length * (cs.length * (cs.length - 1)) := by
  have hpos : sumOver cs (fun a => bordaScore cs profile a)
      = sumOver cs (fun a => positionalScore profile a) := by
    apply sumOver_congr_mem
    intro a _
    rw [positional_eq_borda hnd hperm a]
  rw [hpos]
  unfold positionalScore
  rw [sumOver_swap cs profile (fun a ballot => points ballot a)]
  have hballot : ∀ ballot ∈ profile,
      sumOver cs (fun a => points ballot a)
        = sumOver ballot (fun a => points ballot a) := by
    intro ballot hballot
    exact sumOver_perm (hperm ballot hballot).symm _
  rw [sumOver_congr_mem hballot]
  exact two_mul_sumOver_profile_aux hnd profile hperm

/-! ## Pareto, reinforcement, anonymity, neutrality -/

theorem pareto_lt {cs : List Nat} {profile : List (List Nat)}
    {a b : Nat} (hb : b ∈ cs) (hne : profile ≠ [])
    (h : ∀ ballot ∈ profile, beatsB ballot a b = true) :
    bordaScore cs profile b < bordaScore cs profile a := by
  unfold bordaScore
  apply sumOver_lt_of_le_of_lt_mem hb
  · intro d _
    unfold pairwise
    apply sumOver_le
    intro ballot hballot
    by_cases hbd : beatsB ballot b d = true
    · have had : beatsB ballot a d = true :=
        beatsB_trans (h ballot hballot) hbd
      simp [hbd, had]
    · have hbd' : beatsB ballot b d = false := by
        cases hb' : beatsB ballot b d with
        | false => rfl
        | true => exact absurd hb' hbd
      simp [hbd']
  · have hab : pairwise profile a b = profile.length := by
      unfold pairwise
      rw [← sumOver_const_one profile]
      apply sumOver_congr_mem
      intro ballot hballot
      simp [h ballot hballot]
    have hlen : 0 < profile.length := by
      cases profile with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    rw [pairwise_self, hab]
    exact hlen

theorem pareto_not_winner {cs : List Nat} {profile : List (List Nat)}
    {a b : Nat} (ha : a ∈ cs) (hb : b ∈ cs) (hne : profile ≠ [])
    (h : ∀ ballot ∈ profile, beatsB ballot a b = true) :
    ¬ IsWinner cs profile b := by
  intro hw
  have hle := hw.2 a ha
  have hlt := pareto_lt hb hne h
  omega

theorem bordaScore_append (cs : List Nat) (p₁ p₂ : List (List Nat))
    (a : Nat) :
    bordaScore cs (p₁ ++ p₂) a
      = bordaScore cs p₁ a + bordaScore cs p₂ a := by
  unfold bordaScore
  rw [← sumOver_add]
  apply sumOver_congr_mem
  intro d _
  rw [pairwise_append]

theorem winner_append_of_winner {cs : List Nat}
    {p₁ p₂ : List (List Nat)} {a : Nat}
    (h₁ : IsWinner cs p₁ a) (h₂ : IsWinner cs p₂ a) :
    IsWinner cs (p₁ ++ p₂) a := by
  refine ⟨h₁.1, fun d hd => ?_⟩
  rw [bordaScore_append, bordaScore_append]
  have := h₁.2 d hd
  have := h₂.2 d hd
  omega

theorem strictWinner_append_of_strictWinner {cs : List Nat}
    {p₁ p₂ : List (List Nat)} {a : Nat}
    (h₁ : IsStrictWinner cs p₁ a) (h₂ : IsStrictWinner cs p₂ a) :
    IsStrictWinner cs (p₁ ++ p₂) a := by
  refine ⟨h₁.1, fun d hd hda => ?_⟩
  rw [bordaScore_append, bordaScore_append]
  have := h₁.2 d hd hda
  have := h₂.2 d hd hda
  omega

theorem bordaScore_profile_perm {cs : List Nat}
    {p₁ p₂ : List (List Nat)} (h : p₁.Perm p₂) (a : Nat) :
    bordaScore cs p₁ a = bordaScore cs p₂ a := by
  unfold bordaScore pairwise
  apply sumOver_congr_mem
  intro d _
  exact sumOver_perm h _

theorem bordaScore_cs_perm {cs₁ cs₂ : List Nat}
    (h : cs₁.Perm cs₂) (profile : List (List Nat)) (a : Nat) :
    bordaScore cs₁ profile a = bordaScore cs₂ profile a :=
  sumOver_perm h _

theorem containsB_map_inj {f : Nat → Nat}
    (hf : ∀ x y, f x = f y → x = y) (xs : List Nat) (a : Nat) :
    containsB (xs.map f) (f a) = containsB xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; simp [containsB]
    · have hfx : f x ≠ f a := fun e => hx (hf x a e)
      have hbeq1 : (f x == f a) = false := by simp [BEq.beq, hfx]
      have hbeq2 : (x == a) = false := by simp [BEq.beq, hx]
      simp [containsB, hbeq1, hbeq2, ih]

theorem beatsB_map_inj {f : Nat → Nat}
    (hf : ∀ x y, f x = f y → x = y) (ballot : List Nat) (a b : Nat) :
    beatsB (ballot.map f) (f a) (f b) = beatsB ballot a b := by
  induction ballot with
  | nil => rfl
  | cons x xs ih =>
    by_cases hab : a = b
    · subst hab; simp [beatsB_self]
    · have hfab : f a ≠ f b := fun e => hab (hf a b e)
      by_cases hxa : x = a
      · subst hxa
        simp [beatsB, hab, hfab, containsB_map_inj hf]
      · have hfxa : f x ≠ f a := fun e => hxa (hf x a e)
        by_cases hxb : x = b
        · subst hxb; simp [beatsB, hab, Ne.symm hab, hfab, hfxa]
        · have hfxb : f x ≠ f b := fun e => hxb (hf x b e)
          simp [beatsB, hab, hfab, hxa, hxb, hfxa, hfxb, ih]

theorem bordaScore_rename {f : Nat → Nat}
    (hf : ∀ x y, f x = f y → x = y) (cs : List Nat)
    (profile : List (List Nat)) (a : Nat) :
    bordaScore (cs.map f) (profile.map (fun ballot => ballot.map f))
        (f a)
      = bordaScore cs profile a := by
  unfold bordaScore pairwise
  rw [sumOver_map]
  apply sumOver_congr_mem
  intro d _
  rw [sumOver_map]
  apply sumOver_congr_mem
  intro ballot _
  rw [beatsB_map_inj hf]

/-! ## Existence of a winner, and the score bound -/

theorem exists_max_mem (f : Nat → Nat) {cs : List Nat}
    (hne : cs ≠ []) :
    ∃ a ∈ cs, ∀ d ∈ cs, f d ≤ f a := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, by simp, fun d hd => ?_⟩
      simp only [List.mem_singleton] at hd
      rw [hd]
      exact Nat.le_refl _
    | cons y ys =>

      obtain ⟨a, ha, hmax⟩ := ih (by simp)
      rcases Nat.le_total (f x) (f a) with h | h
      · refine ⟨a, by simp [ha], fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h
        · exact hmax d hd
      · refine ⟨x, by simp, fun d hd => ?_⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax d hd) h

theorem exists_winner {cs : List Nat} (hne : cs ≠ [])
    (profile : List (List Nat)) :
    ∃ a, IsWinner cs profile a := by
  obtain ⟨a, ha, hmax⟩ :=
    exists_max_mem (fun a => bordaScore cs profile a) hne
  exact ⟨a, ha, hmax⟩

theorem sumOver_add_le_of_zero_mem {cs : List Nat} {f : Nat → Nat}
    {a k : Nat} (ha : a ∈ cs) (hnd : Nodup cs) (hfa : f a = 0)
    (hle : ∀ d ∈ cs, f d ≤ k) :
    sumOver cs f + k ≤ cs.length * k := by
  induction cs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx, hnd'⟩ := hnd
    by_cases hxa : x = a
    · subst hxa
      have htail : sumOver xs f ≤ xs.length * k :=
        sumOver_le_const (fun d hd => hle d (by simp [hd]))
      simp only [sumOver, hfa, List.length_cons, Nat.succ_mul]
      omega
    · have ha' : a ∈ xs := by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact absurd rfl hxa
        · exact ha
      have ih' := ih ha' hnd' (fun d hd => hle d (by simp [hd]))
      have hx' : f x ≤ k := hle x (by simp)
      simp only [sumOver, List.length_cons, Nat.succ_mul]
      omega

theorem bordaScore_add_le {cs : List Nat}
    {profile : List (List Nat)} {a : Nat} (ha : a ∈ cs)
    (hnd : Nodup cs) :
    bordaScore cs profile a + profile.length
      ≤ cs.length * profile.length :=
  sumOver_add_le_of_zero_mem ha hnd (pairwise_self profile a)
    (fun d _ => pairwise_le_length profile a d)

/-! ## Worked examples and counterexamples

Three ballots rank `0` above `1` above `2`; two ballots rank `1`
above `2` above `0`. Candidate `0` beats each rival head-to-head
(3–2 against both), so `0` is the Condorcet winner, and `0` also
has the most first places. Yet the Borda scores are `0 ↦ 6`,
`1 ↦ 7`, `2 ↦ 2`: candidate `1` wins. Removing the losing
candidate `2` flips the Borda winner from `1` to `0`. -/

example :
    bordaScore [0, 1, 2]
        [[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0]] 0
      = 6 := by decide

example :
    bordaScore [0, 1, 2]
        [[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0]] 1
      = 7 := by decide

example :
    pairwise [[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0]]
        0 1 = 3 := by decide

example :
    pairwise [[0, 1, 2], [0, 1, 2], [0, 1, 2], [1, 2, 0], [1, 2, 0]]
        0 2 = 3 := by decide

example :
    bordaScore [0, 1] [[0, 1], [0, 1], [0, 1], [1, 0], [1, 0]] 0
      = 3 := by decide

example :
    bordaScore [0, 1] [[0, 1], [0, 1], [0, 1], [1, 0], [1, 0]] 1
      = 2 := by decide

#print axioms positional_eq_borda
#print axioms two_mul_total_score
#print axioms pareto_lt
#print axioms pareto_not_winner
#print axioms winner_append_of_winner
#print axioms strictWinner_append_of_strictWinner
#print axioms bordaScore_profile_perm
#print axioms bordaScore_rename
#print axioms exists_winner
#print axioms bordaScore_add_le

end BordaCount
