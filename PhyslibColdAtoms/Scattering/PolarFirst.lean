/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.WeakWave

/-!
# Polar coordinates, first over the distance

## Overview

`integral_space_eq` integrates over the directions first. To count atoms by their direction the
distance comes first. For a function `F ≥ 0` nothing has to be known about its integral beforehand:
if the integrals along the rays exist and are bounded, `F` is integrable.

## Key results

* `integral_rays` : `∫ F = ∫ dΩ ∫ r² F(rn) dr`, with the integrability.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Metric

/-- An integral over the distance with the weight `r²`. -/
private lemma volumeIoiPow_facts (h : ℝ → ℝ) :
    (Integrable (fun r : Ioi (0 : ℝ) => h r) (Measure.volumeIoiPow 2) ↔
      IntegrableOn (fun r => r ^ 2 * h r) (Ioi 0)) ∧
      ∫ r : Ioi (0 : ℝ), h r ∂Measure.volumeIoiPow 2 = ∫ r in Ioi (0 : ℝ), r ^ 2 * h r := by
  constructor
  · rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp),
      integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
    refine integrable_congr (ae_of_all _ fun r => ?_)
    simp only [Function.comp, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  · simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
      ← integral_subtype_comap measurableSet_Ioi fun r : ℝ => r ^ 2 * h r]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]

/-- **An integral over space, first over the distance and then over the directions.** -/
theorem integral_rays {F : Space3 → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hm : AEStronglyMeasurable F)
    (hi : ∀ n : Direction, IntegrableOn (fun r => r ^ 2 * F (r • (n : Space3))) (Ioi 0)) {B : ℝ}
    (hB : ∀ n : Direction, ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3)) ≤ B) :
    Integrable F ∧
      AEStronglyMeasurable (fun n : Direction => ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3))) solidAngle ∧
      ∫ x, F x = ∫ n : Direction, (∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3))) ∂solidAngle := by
  have hmp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hem := (homeomorphUnitSphereProd Space3).measurableEmbedding
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp
  rw [hd] at hmp
  obtain ⟨g, hg⟩ : ∃ g : Direction × Ioi (0 : ℝ) → ℝ, ∀ y, g y = F ((y.2 : ℝ) • (y.1 : Space3)) :=
    ⟨_, fun _ => rfl⟩
  have hcomp : (g ∘ homeomorphUnitSphereProd Space3) = fun x : ({(0)}ᶜ : Set Space3) => F x := by
    funext x
    have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [Function.comp, hg, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hgm : AEStronglyMeasurable g ((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.aestronglyMeasurable_comp_iff hem, hcomp]
    exact (hm.mono_measure Measure.restrict_le_self : AEStronglyMeasurable F (volume.restrict {(0)}ᶜ))
      |>.comp_measurePreserving ⟨measurable_subtype_coe, map_comap_subtype_coe (measurableSet_singleton _).compl _⟩
  have hray : ∀ n : Direction, ∫ r, g (n, r) ∂Measure.volumeIoiPow 2 =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3)) := fun n => by
    simp only [hg]
    exact (volumeIoiPow_facts fun r => F (r • (n : Space3))).2
  have hrm : AEStronglyMeasurable (fun n : Direction => ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3)))
      solidAngle := by
    have h := hgm.integral_prod_right'
    simp only [hray] at h
    exact h
  have hgi : Integrable g ((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    refine (integrable_prod_iff hgm).2 ⟨ae_of_all _ fun n => ?_, ?_⟩
    · simp only [hg]
      exact (volumeIoiPow_facts fun r => F (r • (n : Space3))).1.2 (hi n)
    · have e : (fun n : Direction => ∫ r, ‖g (n, r)‖ ∂Measure.volumeIoiPow 2) =
          fun n : Direction => ∫ r in Ioi (0 : ℝ), r ^ 2 * F (r • (n : Space3)) := by
        funext n
        rw [← hray]
        exact integral_congr_ae (ae_of_all _ fun r => by
          simp only [hg]; exact Real.norm_of_nonneg (hF0 _))
      rw [e]
      refine Integrable.of_bound (μ := solidAngle) hrm B (ae_of_all _ fun n => ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun r _ => mul_nonneg (sq_nonneg _) (hF0 _))]
      exact hB n
  have hFi : Integrable F := by
    have h1 := (hmp.integrable_comp_emb hem).2 hgi
    rw [hcomp] at h1
    have h2 : IntegrableOn F {(0)}ᶜ :=
      (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).2 h1
    rwa [IntegrableOn, restrict_compl_singleton] at h2
  refine ⟨hFi, hrm, ?_⟩
  calc ∫ x, F x = ∫ x : ({(0)}ᶜ : Set Space3), F x ∂(Measure.comap Subtype.val volume) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ y, g y ∂((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hmp.integral_comp hem]
        exact integral_congr_ae (ae_of_all _ fun x => (congrFun hcomp x).symm)
    _ = ∫ n, (∫ r, g (n, r) ∂Measure.volumeIoiPow 2) ∂(volume : Measure Space3).toSphere := integral_prod g hgi
    _ = _ := by simp only [hray]; rfl

end PhyslibColdAtoms.Scattering
