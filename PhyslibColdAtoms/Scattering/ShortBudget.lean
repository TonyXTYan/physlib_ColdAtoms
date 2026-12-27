/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignBudget
import PhyslibColdAtoms.Scattering.ShortOptimum
import PhyslibColdAtoms.Scattering.StripSettling

/-!
# Joint and one-sided weights from the local flight error

## Overview

The two input rungs of the nominal and shifted selections all lie
in the same slab. A bound on the squared discrepancy there suffices
for joint weight, the phase-sensitive mismatch and the weight passing
just one filter. For a flight cost of at most 8 × 10⁻⁶ per unit nominal
volume the joint weight is at least 1.904 times that volume. The total
weight of the state is at most 0.0681, so the admitted fraction reaches
27.95 times the nominal volume.

## Key results

* `StripDesign.short_weights` keeps all three bounds in terms of the
  actual flight cost before normalisation.
* `StripDesign.shortDefect` and `StripDesign.shortSingle` give bounds
  relative to joint weight.
* `StripDesign.shortBudget` supplies the admission and discrepancy
  hypotheses for one allowed half total momentum.

## Hypotheses

Both masses and the hard-sphere radius are one. The relative input
lies within 10⁻⁹ in L² of the radial shell, the local shifts satisfy
the design's tolerances, and both filters preserve coherence between
the paired inputs. The relative estimates require the stated bound
on flight cost. There is no further lower cut on time.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
noncomputable section

variable (D : StripDesign) {s : Space3} {g : SquareIntegrable}

/-- Squared amplitude mismatch relative to joint weight, combining
flight and preparation error with the mean squared reference mismatch. -/
def shortDefect : ℝ :=
  (10 * flightCost D.width D.share +
    1.25 * (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2)) / 1.904

/-- Combined weight passing just one filter relative to joint weight. -/
def shortSingle : ℝ := (0.0124 + 62 * flightCost D.width D.share) / 1.904

/-- The short-flight admission floor expressed in units of label volume. -/
theorem shortFloor_eq : D.shortFloor = 27.95 * volume.real D.selection.labels := by
  rw [shortFloor, volume_share]
  ring

private lemma region_le {U W : Set Space3} (hu : U ⊆ W) (hw : pairedRegion W ⊆ shearSlab)
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    (∫ k in pairedRegion U, ‖sphereMeasurement D.time g k - shellReference D.time k‖ ^ 2) ≤
      flightCost D.width D.share * volume.real D.selection.labels := by
  have h : pairedRegion U ⊆ shearSlab :=
    (union_subset_union hu (image_mono hu)).trans hw
  have hi := ((Lp.memLp (sphereMeasurement D.time g)).sub (shellReference_memLp D.time))
  refine le_trans ?_ (D.slab_error hg)
  exact integral_mono_measure (Measure.restrict_mono h le_rfl) (ae_of_all _ fun _ => sq_nonneg _)
    (hi.integrable_norm_pow two_ne_zero).integrableOn

private lemma one_sided (hs : D.Allowed s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    pairedWeight (D.selection.solo s) (sphereMeasurement D.time g) ≤
      (0.0062 + 31 * flightCost D.width D.share) * volume.real D.selection.labels := by
  have ho := D.overlap hs
  have hw : D.selection.solo s ⊆ D.selection.eitherSide s := fun _ h => Or.inl h.1
  have h := boostedWeight_upper_local (D.selection.measurable_solo s) (hw.trans ho.inside)
    (D.region_le hw (D.slab hs) hg) (c := 30) (by norm_num)
  linarith only [h, ho.solo_volume]

/-- At every allowed time the joint weight, the integrated discrepancy
and the one-sided weight obey absolute bounds in units of first-input
volume V. The cost x is the upper bound on the local squared error per
unit volume. -/
theorem short_weights (hs : D.Allowed s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    let y := sphereMeasurement D.time g
    let V := volume.real D.selection.labels
    let x := flightCost D.width D.share
    (2 * (500 / 501) * 0.959 * 0.997 - 500 * x) * V ≤ pairedWeight (D.selection.joint s) y ∧
      (∫ k in D.selection.joint s, kickDefect y k) ≤
        (10 * x + 1.25 * (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2)) * V ∧
      D.selection.singleWeight s y ≤ (0.0124 + 62 * x) * V := by
  have ho := D.overlap hs
  obtain ⟨hw, hd⟩ := translated_pair_local (D.selection.measurable_joint s)
    (ho.nominal.trans D.selection.subset) (D.region_le ho.nominal D.slab_nominal hg)
    (fun _ hk => D.shell_lower (ho.nominal hk)) (a := 500) (b := 4) (by norm_num) (by norm_num)
  have hr := integral_mono_measure (Measure.restrict_mono ho.nominal le_rfl)
    (ae_of_all _ fun _ => sq_nonneg _) (integrable_reference_defect D.time).integrableOn
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hw, ho.volume_le]
  · linarith only [hd, hr, D.reference_sq_le]
  · unfold KickSelection.singleWeight
    linarith only [D.one_sided hs hg, D.one_sided hs.neg hg]

/-- A local error bound of 8 × 10⁻⁶ per unit first-input volume suffices
for the joint fraction floor and both relative weight bounds. -/
theorem shortBudget (he : flightCost D.width D.share ≤ 0.000008)
    (hs : D.Allowed s) (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    D.selection.Budget s (sphereMeasurement D.time g) D.shortFloor D.shortDefect D.shortSingle := by
  obtain ⟨hw, hd, hr⟩ := D.short_weights hs hg
  obtain ⟨hx, hn⟩ := D.full_weight hg
  have hv : 0 ≤ volume.real D.selection.labels := measureReal_nonneg
  have hT : 1.904 * volume.real D.selection.labels ≤
      pairedWeight (D.selection.joint s) (sphereMeasurement D.time g) := by
    linarith only [hw, mul_le_mul_of_nonneg_right he hv, hv]
  have hp := D.positive
  have hq := D.share_pos
  have hc : 0 ≤ flightCost D.width D.share := by unfold flightCost; positivity
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [D.shortFloor_eq]
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
    linarith only [hT, hv]
  · have hm : 0 ≤ D.shortDefect := by unfold shortDefect; positivity
    refine hd.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT hm))
    unfold shortDefect
    ring
  · have hm : 0 ≤ D.shortSingle := by unfold shortSingle; positivity
    refine hr.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT hm))
    unfold shortSingle
    ring

end

end PhyslibColdAtoms.Scattering.StripDesign
