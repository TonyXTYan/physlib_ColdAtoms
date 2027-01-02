/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PhaseStripBell

/-!
# Local momentum filters at nonzero total momentum

## Overview

Write the two incident momenta as `k + s` and `-(k - s)`. The total
momentum is `2s`. Each station applies the original filter in its own
laboratory coordinates, reversing the sign at the second station.
The two tests can now disagree. They still give the same answer on
both branches of a given ladder at each individual station.

## Key results

* `KickSelection.local_rungs` identifies the local decision on every
  rung, including the translated partner.
* `KickSelection.local_filter` pulls the union of both laboratory windows
  back to the union in relative coordinates.
* `KickSelection.Overlap.solo_volume` bounds the remaining volume
  accepted by just one station.

## Hypotheses

Equal masses and the same fixed opposite kicks as for the stationary
pair. The half total momentum obeys three bounds in sheared coordinates.
These are geometric volume estimates. The probability estimates also
need the scattered state.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set
open scoped Pointwise
noncomputable section

/-- Each half of the total momentum uses at most one thousandth of
each half-width of a strip in the sheared coordinates. -/
structure SmallBoost (s : Space3) : Prop where
  /-- Component along the kick, before division by √2. -/
  shear : |s 0 - s 1| ≤ 2 / 10 ^ 14
  /-- Second laboratory coordinate. -/
  second : |s 1| ≤ 1 / 10 ^ 5
  /-- Third laboratory coordinate. -/
  third : |s 2| ≤ 1 / 10 ^ 5

/-- The bounds are the same at the other station. -/
lemma SmallBoost.neg {s : Space3} (hs : SmallBoost s) : SmallBoost (-s) := by
  constructor
  · rw [PiLp.neg_apply, PiLp.neg_apply, neg_sub_neg, abs_sub_comm]
    exact hs.shear
  · simpa using hs.second
  · simpa using hs.third

namespace KickSelection

variable (S : KickSelection) (s : Space3)

/-- First labels accepted locally, expressed in relative coordinates.
The test itself only uses the measured local momentum. -/
def localLabels : Set Space3 := (fun k => k + s) ⁻¹' S.labels

/-- Both stations accept. -/
def joint : Set Space3 := S.localLabels s ∩ S.localLabels (-s)

/-- The station with shift s accepts and the other rejects. -/
def solo : Set Space3 := S.localLabels s \ S.localLabels (-s)

/-- At least one station accepts. -/
def eitherSide : Set Space3 := S.localLabels s ∪ S.localLabels (-s)

/-- Local admission is measurable. -/
lemma measurable_localLabels : MeasurableSet (S.localLabels s) :=
  S.measurable.preimage (measurable_id.add_const s)

/-- Joint admission is measurable. -/
lemma measurable_joint : MeasurableSet (S.joint s) :=
  (S.measurable_localLabels s).inter (S.measurable_localLabels (-s))

/-- Admission on one side alone is measurable. -/
lemma measurable_solo : MeasurableSet (S.solo s) :=
  (S.measurable_localLabels s).diff (S.measurable_localLabels (-s))

/-- The union of the local tests is measurable. -/
lemma measurable_eitherSide : MeasurableSet (S.eitherSide s) :=
  (S.measurable_localLabels s).union (S.measurable_localLabels (-s))

/-- The actual laboratory filter on both inputs pulls back to the
two relative windows with the same shift. -/
theorem local_filter (k : Space3) :
    k + s ∈ pairedRegion S.labels ↔ k ∈ pairedRegion (S.localLabels s) := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨l, hl, he⟩
    refine ⟨l - s, ?_, ?_⟩
    · change l - s + s ∈ S.labels
      simpa using hl
    · dsimp only at he ⊢
      rw [sub_add_eq_add_sub, he, add_sub_cancel_right]
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l + s, hl, add_right_comm ..⟩

/-- The geometric facts needed for the weight estimates. -/
structure Overlap : Prop where
  /-- Every accepted relative label is in the same transverse ball. -/
  inside : S.eitherSide s ⊆ transverseRegion
  /-- Joint admission preserves the reference phase condition. -/
  nominal : S.joint s ⊆ S.labels
  /-- Lower bound on the shared label volume. -/
  volume_le : 0.997 * volume.real S.labels ≤ volume.real (S.joint s)

variable {S s}

/-- Swapping stations preserves joint admission and the enclosing ball. -/
lemma Overlap.neg (h : S.Overlap s) : S.Overlap (-s) := by
  constructor
  · simpa only [eitherSide, neg_neg, union_comm] using h.inside
  · simpa only [joint, neg_neg, inter_comm] using h.nominal
  · simpa only [joint, neg_neg, inter_comm] using h.volume_le

/-- On a ladder seen by either station a local filter either accepts
rungs zero and one together or rejects every rung. -/
theorem local_rungs (h : S.Overlap s) {k : Space3} (hk : k ∈ S.eitherSide s) (n : ℤ) :
    k + (n : ℝ) • kickQ + s ∈ pairedRegion S.labels ↔
      k ∈ S.localLabels s ∧ (n = 0 ∨ n = 1) := by
  rw [local_filter]
  have hs : S.localLabels s ⊆ transverseRegion := subset_union_left.trans h.inside
  constructor
  · rintro (hm | ⟨l, hl, he⟩)
    · obtain ⟨he, hn⟩ := transverse_rung_unique (n := n) (m := 0) (h.inside hk) (hs hm) (by simp)
      exact ⟨by rw [he]; exact hm, Or.inl hn⟩
    · obtain ⟨he', hn⟩ := transverse_rung_unique (n := n) (m := 1) (h.inside hk) (hs hl)
        (by simpa using he.symm)
      exact ⟨he'.symm ▸ hl, Or.inr hn⟩
  · rintro ⟨hm, hn⟩
    exact (transverse_rung_mem_iff hs hm n).mpr hn

/-- The volume discarded at the opposite filter is at most 0.3%
of one nominal selection. This counts both faces in each coordinate. -/
lemma Overlap.solo_volume (h : S.Overlap s) :
    volume.real (S.solo s) ≤ 0.003 * volume.real S.labels := by
  have hv : volume (S.localLabels s) ≠ ⊤ :=
    ((measure_mono (subset_union_left.trans h.inside)).trans_lt volume_transverseRegion_lt_top).ne
  have he : S.solo s = S.localLabels s \ S.joint s := by
    unfold solo joint
    grind
  have hL : volume.real (S.localLabels s) = volume.real S.labels := by
    rw [localLabels, Measure.real, measure_preimage_add_right, Measure.real]
  rw [he, measureReal_sdiff (s₂ := S.joint s) inter_subset_left (S.measurable_joint s) hv, hL]
  linarith only [h.volume_le]

end KickSelection

end

end PhyslibColdAtoms.Scattering
