/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.PopulationBalance
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# How often to observe moving particles

## Overview

Suppose the same particles are detected once each in two frames, possibly in
different orders. Each carries a conserved label such as the sign of a vortex.
If a particle moves at most `v * gap` and each measured position is within
`ε` of the true position, its partner lies within `r = v * gap + 2 * ε`.
When the initial true position lies more than `2 * r` from every other
particle of its label, this partner is the only candidate at both ends.
The same conclusion holds using the observed initial spacing instead, given
a bound on the displacement between paired observations.

A separate test only uses the data near a proposed link. If both ends are
well separated from their respective neighbours, the two matching rules
must accept it. No spacing test by itself establishes physical survival.
All distances use one common metric, including across any periodic seams.

## Key results

* `recovery_of_motion` allows motion and localisation error at both times.
* `recovery_of_observed` uses a displacement bound and observed start positions.
* `recovery_of_two_ends` tests a candidate without assuming a global pairing.
* `matching_of_mutual` connects finite sets of accepted pairs to the
  population balance and its bounds on changes of mean.
* `moving_pair` attains the reach with errors at both ends.
* `boundary_tie` shows why strict separation matters.
-/

noncomputable section

namespace PhyslibColdAtoms.Simulation.PopulationRecovery

/-- Entries have indices local to the frame. Different entries can carry
the same label and can even coincide. -/
structure Frame (ι X S : Type*) where
  pos : ι → X
  label : ι → S

variable {ι κ X S : Type*} [PseudoMetricSpace X]

/-- The starting point is more than twice the reach from each other point
of its label. Only one index needs to pass this test. -/
def SeparatedAt (x : ι → X) (s : ι → S) (r : ℝ) (i : ι) : Prop :=
  ∀ k, k ≠ i → s k = s i → 2 * r < dist (x i) (x k)

/-- Include the boundary of the search disc. -/
def Candidate (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  a.label i = b.label j ∧ dist (a.pos i) (b.pos j) ≤ r

/-- Both directions have exactly one candidate. -/
def Isolated (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  Candidate a b r i j ∧
    (∀ l, Candidate a b r i l → l = j) ∧
    (∀ k, Candidate a b r k j → k = i)

/-- Each endpoint chooses the other as its unique nearest neighbour of
the same label, subject to the reach. Discard ties in either direction. -/
def Mutual (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  Candidate a b r i j ∧
    (∀ l, l ≠ j → b.label l = a.label i →
      dist (a.pos i) (b.pos j) < dist (a.pos i) (b.pos l)) ∧
    (∀ k, k ≠ i → a.label k = b.label j →
      dist (a.pos i) (b.pos j) < dist (a.pos k) (b.pos j))

/-- In the row of index `i`, both matching rules and the candidate test
give exactly the specified partner `j`. -/
def RecoversAt (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  ∀ l, (Candidate a b r i l ↔ l = j) ∧ (Isolated a b r i l ↔ l = j) ∧
    (Mutual a b r i l ↔ l = j)

variable {a : Frame ι X S} {b : Frame κ X S} {r : ℝ} {i : ι} {j : κ}

/-- With a sole candidate in both directions, every alternative of the
same label lies strictly further away, even if the candidate is at the limit. -/
theorem Isolated.recovers (h : Isolated a b r i j) : RecoversAt a b r i j := by
  have hm : Mutual a b r i j := by
    refine ⟨h.1, ?_, ?_⟩
    · intro l hl hs
      exact h.1.2.trans_lt (lt_of_not_ge fun hd => hl (h.2.1 l ⟨hs.symm, hd⟩))
    · intro k hk hs
      exact h.1.2.trans_lt (lt_of_not_ge fun hd => hk (h.2.2 k ⟨hs, hd⟩))
  intro l
  exact ⟨⟨h.2.1 l, by rintro rfl; exact h.1⟩,
    ⟨fun p => h.2.1 l p.1, by rintro rfl; exact h⟩,
    ⟨fun p => h.2.1 l p.1, by rintro rfl; exact hm⟩⟩

/-- A local certificate for a proposed link. There can be missing or extra
entries elsewhere. The conclusion concerns the matching rules alone. -/
theorem recovery_of_two_ends (hc : Candidate a b r i j)
    (ha : SeparatedAt a.pos a.label r i) (hb : SeparatedAt b.pos b.label r j) :
    RecoversAt a b r i j := by
  apply Isolated.recovers
  refine ⟨hc, ?_, ?_⟩
  · intro l hl
    by_contra h
    have hsep := hb l h (hl.1.symm.trans hc.1)
    linarith only [hsep, hc.2, hl.2, dist_triangle_left (b.pos j) (b.pos l) (a.pos i)]
  · intro k hk
    by_contra h
    have hsep := ha k h (hk.1.trans hc.1.symm)
    linarith only [hsep, hc.2, hk.2, dist_triangle_right (a.pos i) (a.pos k) (b.pos j)]

-- Measure both endpoints from a common set of reference positions.
private theorem recovery_of_bounds (e : ι ≃ κ) (x : ι → X) {p q : ℝ}
    (hs : ∀ k, a.label k = b.label (e k))
    (ha : ∀ k, dist (x k) (a.pos k) ≤ p)
    (hb : ∀ k, dist (x k) (b.pos (e k)) ≤ q)
    (hr : p + q = r) (hsep : SeparatedAt x a.label r i) :
    RecoversAt a b r i (e i) := by
  have close (k m : ι) (h : Candidate a b r k (e m)) : dist (x k) (x m) ≤ 2 * r := by
    have hlast := hb m
    rw [dist_comm] at hlast
    linarith only [hr, ha k, h.2, hlast, dist_triangle4 (x k) (a.pos k) (b.pos (e m)) (x m)]
  apply Isolated.recovers
  refine ⟨⟨hs i, ?_⟩, ?_, ?_⟩
  · exact (dist_triangle_left _ _ (x i)).trans ((add_le_add (ha i) (hb i)).trans_eq hr)
  · intro l hl
    obtain ⟨k, rfl⟩ := e.surjective l
    apply congrArg e
    by_contra h
    exact (hsep k h ((hs k).trans hl.1.symm)).not_ge (close i k hl)
  · intro k hk
    by_contra h
    have hclose := close k i hk
    rw [dist_comm] at hclose
    exact (hsep k h (hk.1.trans (hs i).symm)).not_ge hclose

/-- Given the true label-preserving bijection and a bound on every measured
partner displacement, strict separation at the observed start alone suffices.
Apply at each index to recover the entire bijection. -/
theorem recovery_of_observed (e : ι ≃ κ) (hs : ∀ k, a.label k = b.label (e k))
    (hd : ∀ k, dist (a.pos k) (b.pos (e k)) ≤ r)
    (hsep : SeparatedAt a.pos a.label r i) : RecoversAt a b r i (e i) :=
  recovery_of_bounds e a.pos hs (fun k => (dist_self (a.pos k)).le) hd (zero_add r) hsep

/-- `x` and `y` are true positions indexed by the original particles.
The two frames contain each particle once, with partner `e k` for entry `k`.
The speed and gap enter through the assumed displacement bound `v * gap`.
Each measured endpoint can be wrong by `ε`. Only the initial true position
of the particle being followed needs the separation margin. -/
theorem recovery_of_motion (e : ι ≃ κ) (x y : ι → X) (v gap ε : ℝ)
    (hs : ∀ k, a.label k = b.label (e k))
    (ha : ∀ k, dist (x k) (a.pos k) ≤ ε)
    (hb : ∀ k, dist (y k) (b.pos (e k)) ≤ ε)
    (hm : ∀ k, dist (x k) (y k) ≤ v * gap)
    (hsep : SeparatedAt x a.label (v * gap + 2 * ε) i) :
    RecoversAt a b (v * gap + 2 * ε) i (e i) := by
  have bound (k) := (dist_triangle (x k) (y k) (b.pos (e k))).trans (add_le_add (hm k) (hb k))
  exact recovery_of_bounds e x hs ha bound (by ring) hsep

/-- A finite set of accepted pairs forms a partial matching, so that the
population balance applies even when the spacing test fails. -/
theorem matching_of_mutual [DecidableEq ι] [DecidableEq κ]
    {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
    (h : ∀ p ∈ L, p.1 ∈ s ∧ p.2 ∈ t ∧ Mutual a b r p.1 p.2) :
    PopulationBalance.Matching s t L := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact (h p hp).1
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    exact (h p hp).2.1
  · rintro ⟨i, j⟩ hp ⟨k, l⟩ hq
    have hi : Mutual a b r i j := (h _ hp).2.2
    have hk : Mutual a b r k l := (h _ hq).2.2
    change i = k ↔ j = l
    constructor
    · rintro rfl
      by_contra hne
      exact (hi.2.1 l (Ne.symm hne) hk.1.1.symm).not_ge (hk.2.1 j hne hi.1.1.symm).le
    · rintro rfl
      by_contra hne
      exact (hi.2.2 k (Ne.symm hne) hk.1.1).not_ge (hk.2.2 i hne hi.1.1).le

/-- Two same-label particles start at zero and eight and move one unit to
the right. With opposite unit errors at the two times, both measured
displacements attain the reach of three. The second frame reverses the order. -/
theorem moving_pair :
    let a : Frame Bool ℝ Unit := ⟨fun i => if i then 7 else -1, fun _ => ()⟩
    let b : Frame Bool ℝ Unit := ⟨fun i => if i then 2 else 10, fun _ => ()⟩
    ∀ i, RecoversAt a b 3 i (!i) ∧ dist (a.pos i) (b.pos (!i)) = 3 := by
  intro a b i
  let e : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
  let x : Bool → ℝ := fun k => if k then 8 else 0
  let y : Bool → ℝ := fun k => if k then 9 else 1
  have ha : ∀ k, dist (x k) (a.pos k) ≤ 1 := by
    intro k
    cases k <;> norm_num [a, x, Real.dist_eq]
  have hb : ∀ k, dist (y k) (b.pos (e k)) ≤ 1 := by
    intro k
    cases k <;> norm_num [b, y, e, Real.dist_eq]
  have hm : ∀ k, dist (x k) (y k) ≤ 1 * 1 := by
    intro k
    cases k <;> norm_num [x, y, Real.dist_eq]
  have hsep : SeparatedAt x a.label (1 * 1 + 2 * 1) i := by
    intro k
    cases i <;> cases k <;> norm_num [x, Real.dist_eq]
  constructor
  · have h := recovery_of_motion (a := a) (b := b) e x y 1 1 1 (fun _ => rfl) ha hb hm hsep
    norm_num at h
    exact h
  · cases i <;> norm_num [a, b, Real.dist_eq]

/-- At exactly twice the reach a tie can block the true partner. The first
particle stays at zero. The other moves from two to one, equidistant from
the two starts. Both true displacements obey the bound. -/
theorem boundary_tie :
    let a : Frame Bool ℝ Unit := ⟨fun i => if i then 2 else 0, fun _ => ()⟩
    let b : Frame Bool ℝ Unit := ⟨fun i => if i then 1 else 0, fun _ => ()⟩
    dist (a.pos false) (a.pos true) = 2 * 1 ∧
    (∀ i, Candidate a b 1 i i) ∧ ¬ Isolated a b 1 true true ∧ ¬ Mutual a b 1 true true := by
  intro a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [a, Real.dist_eq]
  · intro i
    cases i <;> norm_num [Candidate, a, b, Real.dist_eq]
  · intro h
    exact Bool.false_ne_true (h.2.2 false (by norm_num [Candidate, a, b, Real.dist_eq]))
  · intro h
    have hlt := h.2.2 false Bool.false_ne_true rfl
    norm_num [a, b, Real.dist_eq] at hlt

end PhyslibColdAtoms.Simulation.PopulationRecovery
