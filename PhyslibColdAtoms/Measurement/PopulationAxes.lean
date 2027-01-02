/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.PopulationLaw

/-!
# Which populations may control the analyser axes?

## Overview

A programme specifies both local axes, one for each possible setting.
A family of fixed-population experiments takes the two programmes to
a binary table. This allows different populations to have different
states, contrasts and responses. We compare three choices of information
available before the independent setting bits are drawn.

## Key results

* `Source.blind_subset_adapted` and `Source.adapted_subset_announced`
  compare fixed axes, local count feed-forward and public announcement
  of the pair of counts.
* `Source.announced_le` bounds even the last experiment by the average of
  the sector bounds.
* `Source.adapted_max_iff` gives an exact compatibility test for reaching
  that bound using just the local populations.

These comparisons assume the same source and family of experiments.
Providing the counts must leave the stipulated conditional tables intact.
-/

namespace PhyslibColdAtoms.PopulationBell.Source

open PhyslibQuantumMechanics Fine

noncomputable section

variable {ι α β : Type*} [Fintype ι] (S : Source ι) (K : ι → α → β → Table)

/-- Both programmes are fixed without knowing either population. -/
def blind (A : α) (B : β) : Table := S.mix fun i => K i A B

/-- Each programme uses just the atom count on its own side. -/
def adapted (A : ℕ → α) (B : ℕ → β) : Table :=
  S.mix fun i => K i (A (S.left i)) (B (S.right i))

/-- Both counts are public before either setting is chosen. Extra source
information at a given pair of counts remains hidden. -/
def announced (A : ℕ × ℕ → α) (B : ℕ × ℕ → β) : Table :=
  S.mix fun i => K i (A (S.left i, S.right i)) (B (S.left i, S.right i))

/-- Magnitudes attained without using the counts. -/
def blindScores (x y : Bool) : Set ℝ :=
  {s | ∃ A B, s = |score (S.blind K A B) x y|}

/-- Magnitudes attained using just the local count at each station. -/
def adaptedScores (x y : Bool) : Set ℝ :=
  {s | ∃ A B, s = |score (S.adapted K A B) x y|}

/-- Magnitudes attained with the two counts announced. -/
def announcedScores (x y : Bool) : Set ℝ :=
  {s | ∃ A B, s = |score (S.announced K A B) x y|}

theorem blind_subset_adapted (x y : Bool) :
    S.blindScores K x y ⊆ S.adaptedScores K x y := by
  rintro s ⟨A, B, rfl⟩
  exact ⟨fun _ => A, fun _ => B, rfl⟩

theorem adapted_subset_announced (x y : Bool) :
    S.adaptedScores K x y ⊆ S.announcedScores K x y := by
  rintro s ⟨A, B, rfl⟩
  exact ⟨A ∘ Prod.fst, B ∘ Prod.snd, rfl⟩

variable {K} {m : ι → ℝ} {x y : Bool}

/-- The same upper bound works if optimising the axes separately at
each announced pair of counts. No independence of populations is used. -/
theorem announced_le (h : ∀ i, 0 < S.weight i → ∀ A B, |score (K i A B) x y| ≤ m i) :
    ∀ s ∈ S.announcedScores K x y, s ≤ ∑ i, S.weight i * m i := by
  rintro s ⟨A, B, rfl⟩
  exact S.score_le (fun i hi => h i hi _ _)

/-- A local count programme that attains each positive signed maximum
also maximises the absolute score, even among publicly informed choices. -/
theorem adapted_max (h : ∀ i, 0 < S.weight i → ∀ A B, |score (K i A B) x y| ≤ m i)
    (A : ℕ → α) (B : ℕ → β)
    (ht : ∀ i, 0 < S.weight i → score (K i (A (S.left i)) (B (S.right i))) x y = m i) :
    IsGreatest (S.adaptedScores K x y) (∑ i, S.weight i * m i) ∧
    IsGreatest (S.announcedScores K x y) (∑ i, S.weight i * m i) := by
  have he : (∑ i, S.weight i * m i) ∈ S.adaptedScores K x y :=
    ⟨A, B, ((S.score_eq_iff (T := fun i => K i (A (S.left i)) (B (S.right i)))
      (fun i hi => h i hi _ _)).mpr (.inl ht)).symm⟩
  have hs := S.adapted_subset_announced K x y
  exact ⟨⟨he, fun _ hs' => S.announced_le h _ (hs hs')⟩, ⟨hs he, fun _ => S.announced_le h _⟩⟩

/-- Local attainability is equivalent to simultaneous sector optima of
one sign with compatible axes. Alice's programme must agree on labels
with equal left counts, and Bob's on labels with equal right counts.
Unused labels can be assigned the same programme at no cost. -/
theorem adapted_max_iff [Nonempty α] [Nonempty β]
    (h : ∀ i, 0 < S.weight i → ∀ A B, |score (K i A B) x y| ≤ m i) :
    IsGreatest (S.adaptedScores K x y) (∑ i, S.weight i * m i) ↔
      ∃ (A : ι → α) (B : ι → β), A.FactorsThrough S.left ∧ B.FactorsThrough S.right ∧
        ((∀ i, 0 < S.weight i → score (K i (A i) (B i)) x y = m i) ∨
         (∀ i, 0 < S.weight i → score (K i (A i) (B i)) x y = -m i)) := by
  have he (A : ι → α) (B : ι → β) :=
    S.score_eq_iff (T := fun i => K i (A i) (B i)) (fun i hi => h i hi _ _)
  constructor
  · rintro ⟨⟨A, B, ha⟩, _⟩
    exact ⟨A ∘ S.left, B ∘ S.right, fun _ _ eq => congrArg A eq,
      fun _ _ eq => congrArg B eq, (he _ _).mp ha.symm⟩
  · rintro ⟨A, B, ha, hb, hs⟩
    obtain ⟨a, rfl⟩ := (Function.factorsThrough_iff A).mp ha
    obtain ⟨b, rfl⟩ := (Function.factorsThrough_iff B).mp hb
    exact ⟨⟨a, b, ((he _ _).mpr hs).symm⟩,
      fun _ ht => S.announced_le h _ (S.adapted_subset_announced K x y ht)⟩

end
end PhyslibColdAtoms.PopulationBell.Source
