/-!
# TallyChecker — a recount checker that catches double counting and omissions

Allocation rules take vote totals as given. Before any allocation,
the totals themselves have to be right: every ballot counted once,
no precinct batch counted twice, no batch left out, and the
announced totals equal to a recount from the ballots. This file
formalizes that checking layer in core Lean 4 and proves the
checker sound and complete: it accepts exactly when the batch
manifest is matched with no duplicate and no omission and the
claimed tally is the recount.

## The model

A ballot is a natural number: the index of the candidate it is for,
among `k` candidates `0, …, k - 1`. Ballots arrive in batches
(precincts, ballot boxes, counting teams). Each batch carries an
identifier and its list of ballots. A manifest lists the batch
identifiers that must be present.

* `countFor c ballots` — how many ballots are for candidate `c`.
* `tally k ballots` — the recount: the list of counts, one entry
  per candidate, in candidate order.
* `Batch` — an identifier together with its ballots.
* `allBallots batches` — every ballot of every batch, concatenated.
* `checkBatches k manifest batches claimed` — the checker. It
  accepts when every manifest identifier occurs among the batches,
  no batch identifier is outside the manifest, no batch identifier
  occurs twice, and the claimed tally equals the recount of all
  ballots in all batches.

All arithmetic is exact natural-number arithmetic; no rationals
and no floating point appear.

## What is machine-checked

* `tally_sum` — if every ballot names a candidate below `k`, the
  recount's entries sum to exactly the number of ballots: no
  ballot is lost and none is counted twice in the total.
* `tally_append` — the recount of two piles concatenated is the
  entrywise sum of the two recounts, so a recount may be split by
  precinct and added up (`tally_batches_cons` is the batch form).
* `tally_perm` — reordering ballots does not change the recount,
  and `tally_batches_perm` — reordering batches does not either.
* `checkBatches_sound` — if the checker accepts, then every
  manifest batch is present, no batch is foreign to the manifest,
  batch identifiers are duplicate-free, and the claimed tally is
  the recount.
* `checkBatches_complete` — conversely, whenever those four
  conditions hold, the checker accepts. Soundness and completeness
  together say the checker accepts exactly the good inputs.
* `checkBatches_rejects_duplicate`,
  `checkBatches_rejects_omission`,
  `checkBatches_rejects_foreign`,
  `checkBatches_rejects_wrong_tally` — each failure mode is caught:
  a duplicated batch identifier, a manifest batch that never
  arrives, a batch outside the manifest, and a claimed tally that
  differs from the recount all make the checker reject.
* `checkBatches_total` — an accepted claim, when every ballot is
  valid, sums to the total number of ballots in all batches.

## Honest limits

The file is self-contained (core Lean only, no imports). A ballot
is a single candidate index: blank ballots, spoiled ballots,
ranked ballots, and multi-mark ballots are not modeled; a ballot
naming a candidate at or above `k` is counted for nobody, and
`tally_sum` therefore assumes every ballot is valid. Batch
identifiers are natural numbers taken at face value: the checker
proves the manifest is matched exactly, but it cannot prove that
the manifest itself is the right one, that a batch's ballots are
the ballots actually cast in that precinct, or anything about
secrecy. Those are questions of custody and cryptography, outside
this counting layer. This is a formal prototype of the checking
rule, not an election system.

Author: Takeo Yamamoto (GitHub: Takeo140)
License: Apache-2.0
-/

namespace TallyChecker

/-- How many ballots in the list are for candidate `c`. -/
def countFor (c : Nat) : List Nat → Nat
  | [] => 0
  | b :: t => (if b = c then 1 else 0) + countFor c t

/-- The recount: one entry per candidate `0, …, k - 1`, in order. -/
def tally (k : Nat) (ballots : List Nat) : List Nat :=
  (List.range k).map (fun c => countFor c ballots)

/-- A batch of ballots (a precinct, a ballot box, a counting team)
    together with its identifier. -/
structure Batch where
  id : Nat
  ballots : List Nat

/-- The identifiers of a list of batches, in order. -/
def batchIds (batches : List Batch) : List Nat :=
  batches.map Batch.id

/-- Every ballot of every batch, concatenated in batch order. -/
def allBallots (batches : List Batch) : List Nat :=
  batches.flatMap Batch.ballots

/-- Boolean subset test: every entry of the first list occurs in
    the second. -/
def subsetBool (l m : List Nat) : Bool :=
  l.all (fun x => m.contains x)

/-- Boolean duplicate test: true exactly on duplicate-free lists. -/
def nodupBool : List Nat → Bool
  | [] => true
  | x :: t => !(t.contains x) && nodupBool t

/-- The tally checker. It accepts when the batches match the
    manifest exactly — every manifest identifier present, no
    foreign identifier, no identifier twice — and the claimed
    tally is the recount of all ballots in all batches. -/
def checkBatches (k : Nat) (manifest : List Nat)
    (batches : List Batch) (claimed : List Nat) : Bool :=
  subsetBool manifest (batchIds batches)
    && subsetBool (batchIds batches) manifest
    && nodupBool (batchIds batches)
    && (claimed == tally k (allBallots batches))

/-! ## Counting single ballots -/

/-- A ballot for `c` raises `c`'s count by exactly one. -/
theorem countFor_cons_self (c : Nat) (t : List Nat) :
    countFor c (c :: t) = countFor c t + 1 := by
  show (if c = c then 1 else 0) + countFor c t = countFor c t + 1
  rw [ite_eq_left rfl]
  omega

/-- A ballot for somebody else leaves `c`'s count unchanged. -/
theorem countFor_cons_ne {b c : Nat} (h : b ≠ c) (t : List Nat) :
    countFor c (b :: t) = countFor c t := by
  simp [countFor, h]

/-- Counting a concatenation adds the two counts: splitting a pile
    and counting the parts separately loses nothing. -/
theorem countFor_append (c : Nat) (a b : List Nat) :
    countFor c (a ++ b) = countFor c a + countFor c b := by
  induction a with
  | nil => simp [countFor]
  | cons x t ih =>
    simp only [List.cons_append, countFor, ih]
    omega

/-- Reordering ballots does not change any candidate's count. -/
theorem countFor_perm {a b : List Nat} (h : List.Perm a b) (c : Nat) :
    countFor c a = countFor c b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [countFor, ih]
  | swap x y l =>
    simp only [countFor]
    omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- A candidate's count never exceeds the number of ballots. -/
theorem countFor_le_length (c : Nat) (ballots : List Nat) :
    countFor c ballots ≤ ballots.length := by
  induction ballots with
  | nil => simp [countFor]
  | cons b t ih =>
    simp only [countFor, List.length_cons]
    by_cases hb : b = c
    · rw [ite_eq_left hb]; omega
    · rw [ite_eq_right hb]; omega

/-! ## The recount -/

/-- The recount has exactly one entry per candidate. -/
theorem tally_length (k : Nat) (ballots : List Nat) :
    (tally k ballots).length = k := by
  simp [tally]

/-- The entry for candidate `c` is `c`'s count. -/
theorem tally_getElem? {k c : Nat} (h : c < k) (ballots : List Nat) :
    (tally k ballots)[c]? = some (countFor c ballots) := by
  simp [tally, h]

/-- Entrywise addition of two functions over a list adds the sums. -/
theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun c => f c + g c)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- The indicator of one candidate sums to one over the candidate
    range when the candidate is in range, and to zero otherwise:
    each ballot is counted for exactly one candidate. -/
theorem sum_range_indicator (k b : Nat) :
    ((List.range k).map (fun c => if b = c then 1 else 0)).sum
      = if b < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    by_cases hb : b < k
    · have hbk : b ≠ k := Nat.ne_of_lt hb
      rw [ite_eq_left hb, ite_eq_left (Nat.lt_succ_of_lt hb), ite_eq_right hbk]
    · by_cases hbk : b = k
      · subst hbk
        rw [ite_eq_right (Nat.lt_irrefl b), ite_eq_left (Nat.lt_succ_self b),
          ite_eq_left rfl]
      · have hnot : ¬ b < k + 1 := by omega
        rw [ite_eq_right hb, ite_eq_right hnot, ite_eq_right hbk]

/-- A list of zeroes sums to zero. -/
theorem sum_map_zero (l : List Nat) :
    (l.map (fun _ => 0)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_zero]

/-- The recount's entries sum to the number of ballots, provided
    every ballot names a candidate in range: no ballot is lost and
    none is counted twice in the total. -/
theorem tally_sum (k : Nat) (ballots : List Nat)
    (hvalid : ∀ b ∈ ballots, b < k) :
    (tally k ballots).sum = ballots.length := by
  induction ballots with
  | nil =>
    show ((List.range k).map (fun _ => 0)).sum = 0
    exact sum_map_zero _
  | cons b t ih =>
    have hb : b < k := hvalid b (by simp)
    have ht : ∀ x ∈ t, x < k :=
      fun x hx => hvalid x (List.mem_cons_of_mem b hx)
    have hstep : tally k (b :: t)
        = (List.range k).map
            (fun c => (if b = c then 1 else 0) + countFor c t) := by
      apply List.map_congr_left
      intro c _
      rfl
    rw [hstep, sum_map_add, sum_range_indicator, ite_eq_left hb]
    have hih := ih ht
    unfold tally at hih
    simp only [List.length_cons]
    omega

/-- Entrywise addition over a list is the zip of the two maps. -/
theorem map_add_eq_zipWith (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun c => f c + g c))
      = List.zipWith (· + ·) (l.map f) (l.map g) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- The recount of two piles concatenated is the entrywise sum of
    the two recounts: a recount may be split and added up. -/
theorem tally_append (k : Nat) (a b : List Nat) :
    tally k (a ++ b)
      = List.zipWith (· + ·) (tally k a) (tally k b) := by
  unfold tally
  rw [← map_add_eq_zipWith]
  apply List.map_congr_left
  intro c _
  exact countFor_append c a b

/-- Reordering ballots does not change the recount. -/
theorem tally_perm {a b : List Nat} (h : List.Perm a b) (k : Nat) :
    tally k a = tally k b := by
  unfold tally
  apply List.map_congr_left
  intro c _
  exact countFor_perm h c

/-! ## Batches -/

/-- The ballots of a head batch followed by the rest. -/
theorem allBallots_cons (batch : Batch) (rest : List Batch) :
    allBallots (batch :: rest) = batch.ballots ++ allBallots rest :=
  rfl

/-- The recount over batches splits off the head batch entrywise:
    precinct recounts add up to the whole recount. -/
theorem tally_batches_cons (k : Nat) (batch : Batch)
    (rest : List Batch) :
    tally k (allBallots (batch :: rest))
      = List.zipWith (· + ·) (tally k batch.ballots)
          (tally k (allBallots rest)) := by
  rw [allBallots_cons]
  exact tally_append k batch.ballots (allBallots rest)

/-- Reordering batches permutes the concatenated ballots. -/
theorem allBallots_perm {a b : List Batch} (h : List.Perm a b) :
    List.Perm (allBallots a) (allBallots b) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons batch _ ih =>
    exact List.Perm.append (List.Perm.refl batch.ballots) ih
  | swap x y rest =>
    rw [allBallots_cons, allBallots_cons, allBallots_cons,
      allBallots_cons, ← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ (List.perm_append_comm)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

/-- Reordering batches does not change the recount. -/
theorem tally_batches_perm {a b : List Batch} (h : List.Perm a b)
    (k : Nat) :
    tally k (allBallots a) = tally k (allBallots b) :=
  tally_perm (allBallots_perm h) k

/-- The total number of ballots is the sum of the batch sizes. -/
theorem allBallots_length (batches : List Batch) :
    (allBallots batches).length
      = (batches.map (fun batch => batch.ballots.length)).sum := by
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
    show (batch.ballots ++ allBallots rest).length = _
    rw [List.length_append, ih]
    rfl

/-! ## The boolean tests, read back as propositions -/

/-- The subset test accepts exactly when every entry of the first
    list occurs in the second. -/
theorem subsetBool_iff {l m : List Nat} :
    subsetBool l m = true ↔ ∀ x ∈ l, x ∈ m := by
  unfold subsetBool
  rw [List.all_eq_true]
  constructor
  · intro h x hx
    have := h x hx
    simpa using this
  · intro h x hx
    simpa using h x hx

/-- The duplicate test accepts exactly on duplicate-free lists. -/
theorem nodupBool_iff {l : List Nat} :
    nodupBool l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupBool]
  | cons x t ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true']
    rw [List.nodup_cons]
    constructor
    · rintro ⟨hcontains, hnodup⟩
      refine ⟨?_, ih.mp hnodup⟩
      intro hx
      have : t.contains x = true := by simpa using hx
      rw [this] at hcontains
      exact Bool.noConfusion hcontains
    · rintro ⟨hx, hnodup⟩
      refine ⟨?_, ih.mpr hnodup⟩
      by_cases hc : t.contains x = true
      · exact absurd (by simpa using hc) hx
      · cases h : t.contains x with
        | false => rfl
        | true => exact absurd h hc

/-! ## Soundness and completeness of the checker -/

/-- Soundness: an accepted input has every manifest batch present,
    no foreign batch, no duplicated batch identifier, and a claimed
    tally equal to the recount. -/
theorem checkBatches_sound {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat}
    (h : checkBatches k manifest batches claimed = true) :
    (∀ id ∈ manifest, id ∈ batchIds batches)
      ∧ (∀ id ∈ batchIds batches, id ∈ manifest)
      ∧ (batchIds batches).Nodup
      ∧ claimed = tally k (allBallots batches) := by
  unfold checkBatches at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsub1, hsub2⟩, hnodup⟩, htally⟩ := h
  refine ⟨subsetBool_iff.mp hsub1, subsetBool_iff.mp hsub2,
    nodupBool_iff.mp hnodup, ?_⟩
  simpa using htally

/-- Completeness: whenever the manifest is matched exactly and the
    claimed tally is the recount, the checker accepts. Together
    with soundness, the checker accepts exactly the good inputs. -/
theorem checkBatches_complete {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat}
    (hpresent : ∀ id ∈ manifest, id ∈ batchIds batches)
    (hforeign : ∀ id ∈ batchIds batches, id ∈ manifest)
    (hnodup : (batchIds batches).Nodup)
    (htally : claimed = tally k (allBallots batches)) :
    checkBatches k manifest batches claimed = true := by
  unfold checkBatches
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨subsetBool_iff.mpr hpresent, subsetBool_iff.mpr hforeign⟩,
    nodupBool_iff.mpr hnodup⟩, ?_⟩
  simp [htally]

/-- An accepted claim names, for each manifest identifier, an actual
    batch carrying it: no manifest batch is missing. -/
theorem checkBatches_present {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat}
    (h : checkBatches k manifest batches claimed = true)
    {id : Nat} (hid : id ∈ manifest) :
    ∃ batch ∈ batches, batch.id = id := by
  have hmem := (checkBatches_sound h).1 id hid
  unfold batchIds at hmem
  rw [List.mem_map] at hmem
  obtain ⟨batch, hbatch, hbid⟩ := hmem
  exact ⟨batch, hbatch, hbid⟩

/-- An accepted input contains no batch outside the manifest. -/
theorem checkBatches_no_foreign {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat}
    (h : checkBatches k manifest batches claimed = true)
    {batch : Batch} (hbatch : batch ∈ batches) :
    batch.id ∈ manifest := by
  apply (checkBatches_sound h).2.1
  unfold batchIds
  exact List.mem_map.mpr ⟨batch, hbatch, rfl⟩

/-- An accepted claim, when every ballot is valid, sums to the
    total number of ballots in all batches. -/
theorem checkBatches_total {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat}
    (h : checkBatches k manifest batches claimed = true)
    (hvalid : ∀ b ∈ allBallots batches, b < k) :
    claimed.sum = (allBallots batches).length := by
  rw [(checkBatches_sound h).2.2.2]
  exact tally_sum k (allBallots batches) hvalid

/-! ## Each failure mode is caught -/

/-- A duplicated batch identifier is rejected: no batch can be
    counted twice under the same identifier. -/
theorem checkBatches_rejects_duplicate {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat}
    (h : ¬ (batchIds batches).Nodup) :
    checkBatches k manifest batches claimed = false := by
  cases hc : checkBatches k manifest batches claimed with
  | false => rfl
  | true => exact absurd (checkBatches_sound hc).2.2.1 h

/-- A manifest batch that never arrives is rejected: omissions are
    caught. -/
theorem checkBatches_rejects_omission {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat} {id : Nat}
    (hid : id ∈ manifest) (hmissing : id ∉ batchIds batches) :
    checkBatches k manifest batches claimed = false := by
  cases hc : checkBatches k manifest batches claimed with
  | false => rfl
  | true => exact absurd ((checkBatches_sound hc).1 id hid) hmissing

/-- A batch outside the manifest is rejected. -/
theorem checkBatches_rejects_foreign {k : Nat} {manifest : List Nat}
    {batches : List Batch} {claimed : List Nat} {id : Nat}
    (hid : id ∈ batchIds batches) (hforeign : id ∉ manifest) :
    checkBatches k manifest batches claimed = false := by
  cases hc : checkBatches k manifest batches claimed with
  | false => rfl
  | true => exact absurd ((checkBatches_sound hc).2.1 id hid) hforeign

/-- A claimed tally differing from the recount is rejected. -/
theorem checkBatches_rejects_wrong_tally {k : Nat}
    {manifest : List Nat} {batches : List Batch} {claimed : List Nat}
    (h : claimed ≠ tally k (allBallots batches)) :
    checkBatches k manifest batches claimed = false := by
  cases hc : checkBatches k manifest batches claimed with
  | false => rfl
  | true => exact absurd (checkBatches_sound hc).2.2.2 h

/-! ## A worked example

Three candidates, two precincts. Precinct 10 casts ballots
`[0, 1, 0, 2]`, precinct 20 casts `[1, 1, 0]`; the recount is
`[3, 3, 1]`. The checker accepts the correct claim and rejects a
duplicated precinct, a missing precinct, and an altered tally. -/

example :
    checkBatches 3 [10, 20]
      [⟨10, [0, 1, 0, 2]⟩, ⟨20, [1, 1, 0]⟩] [3, 3, 1] = true := by
  decide

example :
    checkBatches 3 [10, 20]
      [⟨10, [0, 1, 0, 2]⟩, ⟨20, [1, 1, 0]⟩, ⟨10, [0, 1, 0, 2]⟩]
      [5, 4, 2] = false := by
  decide

example :
    checkBatches 3 [10, 20] [⟨10, [0, 1, 0, 2]⟩] [2, 1, 1]
      = false := by
  decide

example :
    checkBatches 3 [10, 20]
      [⟨10, [0, 1, 0, 2]⟩, ⟨20, [1, 1, 0]⟩] [4, 2, 1] = false := by
  decide

#print axioms tally_sum
#print axioms tally_append
#print axioms tally_batches_perm
#print axioms checkBatches_sound
#print axioms checkBatches_complete
#print axioms checkBatches_total

end TallyChecker
