/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StripDesign

/-!
# Averaging the phase error across each strip

## Overview

A half-width h bounds every residual phase by h, but only the edges
attain that value. Reducing the half-width to r keeps the fraction r/h
of the original volume. On this smaller set the two reference amplitudes
differ by at most r + 0.0001. Integrating the resulting tail bound gives
the mean square of r + 0.0001 over 0 ≤ r ≤ h, with leading term h²/3.
The actual scattering state pays one global error for the two inputs.

## Key results

* `StripDesign.reference_le` bounds the amplitude difference throughout
  the selected strips.
* `StripDesign.reference_sq_le` integrates the squared difference.
* `StripDesign.defect_le` transfers this bound to the finite flight.

## Hypotheses

The strip centres are full turns of the relative free phase. The whole
selection fits the certified detuning range. The sphere has unit radius
and the relative kinetic coefficient is one. The finite flight starts
within 10⁻⁹ in L² of the reference input. No uniform pointwise control
of the actual scattering state is assumed.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable (D : StripDesign)

/-- The reference mismatch costs at most the phase half-width plus
0.0001 for the radial change in amplitude and scattering phase. -/
theorem reference_le {k : Space3} (hk : k ∈ D.selection.labels) :
    ‖shellReference D.time k - shellReference D.time (k + kickQ)‖ ≤ D.width + 0.0001 := by
  obtain ⟨_, _, hp, _⟩ := D.mem_iff.mp hk
  exact translated_reference_width (D.selection.subset hk) (D.energy hk) hp

-- At threshold r + 0.0001 only the part outside the narrower selection
-- can contribute. The same inequality holds for r outside the strip.
private lemma tail_le (r : ℝ) :
    (volume.restrict D.selection.labels)
      {k | r + 0.0001 < ‖shellReference D.time k - shellReference D.time (k + kickQ)‖} ≤
    ENNReal.ofReal (0.0016 * (2 * (D.radius : ℝ) + 1) / D.time) *
      volume (Ioc (max 0 r) D.width) := by
  rw [Measure.restrict_apply' D.selection.measurable]
  by_cases hr : D.width ≤ r
  · refine le_trans (b := volume (∅ : Set Space3)) (measure_mono ?_) (by simp)
    rintro k ⟨hk, hmem⟩
    exact (not_lt_of_ge ((D.reference_le hmem).trans (add_le_add_left hr _)) hk).elim
  have ht := D.time_pos
  have hv := ((measure_mono D.selection.subset).trans_lt volume_transverseRegion_lt_top).ne
  have hw := max_le D.positive.le (le_of_not_ge hr)
  rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top hv (measure_mono inter_subset_right))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hw)), ← measureReal_def]
  by_cases hp : 0 < r
  · let E : StripDesign :=
      { D with width := r, positive := hp, narrow := (le_of_not_ge hr).trans D.narrow
               fits := by linarith only [hr, D.fits] }
    have he : E.selection.labels ⊆ D.selection.labels := by
      intro k hk
      obtain ⟨m, hm, h, hyz⟩ := E.mem_iff.mp hk
      exact D.mem_iff.mpr ⟨m, hm, h.trans (le_of_not_ge hr), hyz⟩
    refine le_trans (b := volume.real (D.selection.labels \ E.selection.labels))
      (measureReal_mono ?_ (ne_top_of_le_ne_top hv (measure_mono sdiff_subset))) ?_
    · rintro k ⟨hk, hmem⟩
      exact ⟨hmem, fun hk' => (not_lt_of_ge (E.reference_le hk')) hk⟩
    · rw [measureReal_sdiff he E.selection.measurable hv, D.volume_eq, E.volume_eq,
        max_eq_right hp.le]
      dsimp only [E]
      exact le_of_eq (by ring)
  · refine (measureReal_mono inter_subset_right hv).trans ?_
    rw [D.volume_eq, max_eq_left (le_of_not_gt hp)]
    exact le_of_eq (by ring)

/-- Mean square of the reference mismatch. The residual phase contributes
h²/3 and the other two terms account for the amplitude and phase correction. -/
theorem reference_sq_le :
    (∫ k in D.selection.labels, ‖shellReference D.time k -
      shellReference D.time (k + kickQ)‖ ^ 2) ≤
      (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2) * volume.real D.selection.labels := by
  let μ := volume.restrict D.selection.labels
  let ν := volume.restrict (Ioc 0 D.width)
  let F := fun k => ‖shellReference D.time k - shellReference D.time (k + kickQ)‖ ^ 2
  let G := fun r : ℝ => (r + 0.0001) ^ 2
  let A := 0.0016 * (2 * (D.radius : ℝ) + 1) / D.time
  have hA : 0 ≤ A := by
    unfold A
    have := D.time_pos
    positivity
  have hf : Integrable F μ := (integrable_reference_defect D.time).integrableOn
  have hg : Integrable G ν := (show Continuous G by unfold G; fun_prop).integrableOn_Ioc
  have hfn : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => sq_nonneg _
  have hgn : 0 ≤ᵐ[ν] G := ae_of_all _ fun _ => sq_nonneg _
  -- Compare the tails at every squared-error threshold u before integrating.
  have h : (∫⁻ k, ENNReal.ofReal (F k) ∂μ) ≤
      ENNReal.ofReal A * (∫⁻ r, ENNReal.ofReal (G r) ∂ν) := by
    rw [lintegral_eq_lintegral_meas_lt μ hfn hf.aemeasurable,
      lintegral_eq_lintegral_meas_lt ν hgn hg.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi ?_
    intro u hu
    have hu' : 0 ≤ u := le_of_lt hu
    refine le_trans (measure_mono ?_) ((D.tail_le (√u - 0.0001)).trans ?_)
    · intro k hk
      simp only [sub_add_cancel, mem_ofPred_eq]
      exact (Real.sqrt_lt hu' (norm_nonneg _)).mpr hk
    · apply mul_le_mul' le_rfl
      rw [Measure.restrict_apply' measurableSet_Ioc]
      refine measure_mono ?_
      rintro r ⟨hr, hrw⟩
      obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hr
      exact ⟨(Real.sqrt_lt hu' (by positivity : 0 ≤ r + 0.0001)).mp (by linarith), h₁, hrw⟩
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hg.lintegral_lt_top.ne) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA,
    ← integral_eq_lintegral_of_nonneg_ae hfn hf.aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae hgn hg.aestronglyMeasurable] at h'
  refine h'.trans (le_of_eq ?_)
  dsimp only [ν, G, A]
  rw [← intervalIntegral.integral_of_le D.positive.le,
    intervalIntegral.integral_comp_add_right (fun x => x ^ 2), integral_pow, D.volume_eq]
  ring

/-- An L² perturbation affects the entire selection only once.
Here the coefficient 1.01 on the integrated reference error is paired
with a coefficient of 202 on the complete squared preparation and
finite-flight discrepancy from time 10⁸ onwards. -/
theorem defect_le (ht : 100000000 ≤ D.time) {g : SquareIntegrable} (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) :
    (∫ k in D.selection.labels, kickDefect (sphereMeasurement D.time g) k) ≤
      202 * (2 / 10 ^ 18) + 1.01 *
        (D.width ^ 2 / 3 + 0.0001 * D.width + 0.0001 ^ 2) * volume.real D.selection.labels := by
  have h := (translated_pair_integral D.selection.measurable D.selection.subset ht hg
    (L := 0) (a := 1) (b := 100) (fun _ _ => ⟨sq_nonneg _, sq_nonneg _⟩)
    (by norm_num) (by norm_num)).2
  linarith only [h, D.reference_sq_le]

end

end PhyslibColdAtoms.Scattering.StripDesign
