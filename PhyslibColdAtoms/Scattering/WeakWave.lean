/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DirectionsComplete
import PhyslibColdAtoms.Scattering.SeriesInSpace
import PhyslibColdAtoms.Scattering.WeakRadial

/-!
# From a wave in space to one radial wave for each angular momentum

## Overview

A wave `φ` in space solves `Δφ = W(r)φ` on average if `∫ (Δζ - Wζ) φ = 0` for every smooth `ζ` that is
zero except on a bounded region beyond the core. This needs no derivative of `φ` and no continuity of
the potential. With `ζ = τ(r)/r P_l` about any axis it gives the radial equation for the projection
`r ∫ φ(rn) P_l(n·m) dΩ`.

## Key results

* `integral_space_eq` : polar coordinates.
* `SolvesOnAverage` : the equation on average.
* `integral_projection_mul` : each projection solves its radial equation on average.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff Laplacian

/-! ## A. Polar coordinates -/

/-- A function in space at the distance `r` and in the direction `n`. -/
private lemma polar_apply {E : Type*} (F : Space3 → E) (x : ({(0)}ᶜ : Set Space3)) :
    (fun y : Direction × Ioi (0 : ℝ) => F ((y.2 : ℝ) • (y.1 : Space3))) (homeomorphUnitSphereProd Space3 x) =
      F x := by
  have hx : ‖(x : Space3)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
    smul_smul, mul_inv_cancel₀ hx, one_smul]

private lemma integrable_polar {E : Type*} [NormedAddCommGroup E] {F : Space3 → E} (hF : Integrable F) :
    Integrable (fun y : Direction × Ioi (0 : ℝ) => F ((y.2 : ℝ) • (y.1 : Space3)))
      ((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
  have hmp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hem := (homeomorphUnitSphereProd Space3).measurableEmbedding
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp
  rw [← hd, ← hmp.integrable_comp_emb hem]
  have h1 : Integrable (fun x : ({(0)}ᶜ : Set Space3) => F x) (Measure.comap Subtype.val volume) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).1 hF.integrableOn
  exact h1.congr (ae_of_all _ fun x => (polar_apply F x).symm)

/-- The integral over the directions, with the weight `r²`, is integrable over the distance. -/
theorem integrableOn_directions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space3 → E}
    (hF : Integrable F) :
    IntegrableOn (fun r : ℝ => r ^ 2 • ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle) (Ioi 0) := by
  have h := (integrable_polar hF).integral_prod_right
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)] at h
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  refine h.congr (ae_of_all _ fun r => ?_)
  simp only [Function.comp, ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- An integral over space, first over the directions and then over the distance. -/
theorem integral_space_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space3 → E}
    (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ 2 • ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle := by
  have hmp := (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hem := (homeomorphUnitSphereProd Space3).measurableEmbedding
  obtain ⟨g, hg⟩ : ∃ g : Direction × Ioi (0 : ℝ) → E, g = fun y => F ((y.2 : ℝ) • (y.1 : Space3)) :=
    ⟨_, rfl⟩
  have hcomp : ∀ x : ({(0)}ᶜ : Set Space3), g (homeomorphUnitSphereProd Space3 x) = F x := fun x => by
    rw [hg]; exact polar_apply F x
  have hd : Module.finrank ℝ Space3 - 1 = 2 := by simp
  have hint : Integrable g ((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [hg]; exact integrable_polar hF
  calc ∫ x, F x = ∫ x : ({(0)}ᶜ : Set Space3), F x ∂(Measure.comap Subtype.val volume) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    _ = ∫ y, g y ∂((volume : Measure Space3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hd, ← hmp.integral_comp hem]
        exact integral_congr_ae (ae_of_all _ fun x => (hcomp x).symm)
    _ = ∫ r : Ioi (0 : ℝ), ∫ n, g (n, r) ∂(volume : Measure Space3).toSphere ∂Measure.volumeIoiPow 2 :=
        integral_prod_symm g hint
    _ = _ := by
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul,
          setIntegral_congr_fun (g := fun r : ℝ => Real.toNNReal (r ^ 2) •
            ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle) measurableSet_Ioi fun r hr => ?_,
          ← integral_subtype_comap measurableSet_Ioi fun r : ℝ => Real.toNNReal (r ^ 2) •
            ∫ n : Direction, F (r • (n : Space3)) ∂solidAngle]
        · rw [hg]; rfl
        · simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r)]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-! ## B. The equation on average -/

/-- A smooth function in space that is zero except on a bounded region beyond the radius `c`. -/
structure IsTestInSpace (c : ℝ) (ζ : Space3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  beyond : tsupport ζ ⊆ {x | c < ‖x‖}

/-- **The equation `Δφ = Wφ` on average**: `∫ (Δζ - Wζ) φ = 0` for every smooth `ζ` that is zero
except on a bounded region beyond the radius `c`. -/
def SolvesOnAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : ℝ → ℝ) (c : ℝ)
    (φ : Space3 → E) : Prop :=
  ∀ ζ, IsTestInSpace c ζ → ∫ x, ((Δ ζ) x - W ‖x‖ * ζ x) • φ x = 0

/-- The part of a wave along `P_l` about the axis `m`, times the distance. -/
noncomputable def projection (l : ℕ) (m : Direction) (φ : Space3 → ℝ) (r : ℝ) : ℝ :=
  r * ∫ n : Direction, φ (r • (n : Space3)) * legendre l (inner ℝ (n : Space3) (m : Space3)) ∂solidAngle

lemma contDiff_legendre (l : ℕ) : ContDiff ℝ ∞ (legendre l) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) (legendreP l) ∞
  simp only [Polynomial.coe_aeval_eq_eval] at h
  exact h

lemma cosAngle_smul (m n : Direction) {r : ℝ} (hr : 0 < r) :
    cosAngle (m : Space3) (r • (n : Space3)) = inner ℝ (n : Space3) (m : Space3) := by
  rw [cosAngle, inner_smul_right, norm_smul, norm_direction, Real.norm_of_nonneg hr.le,
    real_inner_comm]
  field_simp

section Project

variable {c M : ℝ} {W : ℝ → ℝ} {τ : ℝ → ℝ} (hc : 0 ≤ c)
include hc

/-- The test function `τ(r)/r P_l` in space. -/
lemma IsTest.inSpace (hτ : IsTest c τ) (l : ℕ) (m : Direction) :
    IsTestInSpace c fun x => τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x) := by
  obtain ⟨p, q, hp, hpq, hz⟩ := hτ.exists_range
  have h0 : ∀ x : Space3, ‖x‖ ∉ Icc p q →
      τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x) = 0 := fun x hx => by
    rw [hz _ fun h => hx (Ioo_subset_Icc_self h)]; ring
  have hK : IsClosed {x : Space3 | ‖x‖ ∈ Icc p q} := isClosed_Icc.preimage continuous_norm
  have hs : tsupport (fun x : Space3 => τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) ⊆
      {x | ‖x‖ ∈ Icc p q} := closure_minimal (fun x hx => by
        by_contra h1; exact hx (h0 x h1)) hK
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, ?_, fun x hx => hp.trans_le (hs hx).1⟩
  · by_cases hx : x = 0
    · have h1 : (fun x : Space3 => τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) =ᶠ[𝓝 x]
          fun _ => 0 := by
        filter_upwards [hK.isOpen_compl.mem_nhds (show x ∈ {x : Space3 | ‖x‖ ∈ Icc p q}ᶜ from
          fun h => by rw [hx] at h; have := h.1; simp at this; linarith)] with y hy using h0 y hy
      exact contDiffAt_const.congr_of_eventuallyEq h1
    · have hn : ContDiffAt ℝ ∞ (fun y : Space3 => ‖y‖) x := contDiffAt_norm ℝ hx
      have hi : ContDiffAt ℝ ∞ (fun y : Space3 => ‖y‖⁻¹) x := hn.inv (norm_ne_zero_iff.2 hx)
      have hcs : ContDiffAt ℝ ∞ (cosAngle (m : Space3)) x :=
        (contDiffAt_const.inner ℝ contDiffAt_id).mul hi
      exact ((hτ.smooth.contDiffAt.comp x hn).mul hi).mul
        ((contDiff_legendre l).contDiffAt.comp x hcs)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) q)
      fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact (hs (subset_tsupport _ hx)).2

omit hc in
/-- Its Laplacian. -/
lemma IsTest.laplacian_inSpace (hτ : IsTest c τ) (l : ℕ) (m : Direction) {x : Space3} (hx : x ≠ 0) :
    (Δ fun x : Space3 => τ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x)) x =
      (deriv (deriv τ) ‖x‖ - l * (l + 1) / ‖x‖ ^ 2 * τ ‖x‖) * ‖x‖⁻¹ *
        legendre l (cosAngle (m : Space3) x) := by
  have hr := norm_pos_iff.2 hx
  have hG : ∀ r : ℝ, r ≠ 0 → HasDerivAt (fun r => τ r * r⁻¹)
      (deriv τ r * r⁻¹ + τ r * (-(r ^ 2)⁻¹)) r := fun r hr =>
    (hτ.hasDerivAt r).mul (hasDerivAt_inv hr)
  have hG' : HasDerivAt (fun r => deriv τ r * r⁻¹ + τ r * (-(r ^ 2)⁻¹))
      (deriv (deriv τ) ‖x‖ * ‖x‖⁻¹ + deriv τ ‖x‖ * (-(‖x‖ ^ 2)⁻¹) +
        (deriv τ ‖x‖ * (-(‖x‖ ^ 2)⁻¹) + τ ‖x‖ * (2 * (‖x‖ ^ 3)⁻¹))) ‖x‖ := by
    refine ((hτ.derivative.hasDerivAt _).mul (hasDerivAt_inv hr.ne')).add ((hτ.hasDerivAt _).mul ?_)
    refine (((hasDerivAt_pow 2 ‖x‖).inv (pow_ne_zero 2 hr.ne')).neg).congr_deriv ?_
    field_simp
    norm_num
    ring
  rw [(laplacian_partialWave (m : Space3) (norm_direction m) l hx
    (G := fun r => τ r * r⁻¹) (by filter_upwards [isOpen_ne.mem_nhds hr.ne'] with r hr using hG r hr) hG').2]
  field_simp
  ring

/-- **Each projection solves its radial equation on average.** -/
theorem integral_projection_mul (hW : BoundedBy W M) {φ : Space3 → ℝ}
    (hφ : ContinuousOn φ {x | c < ‖x‖}) (hs : SolvesOnAverage W c φ) (l : ℕ) (m : Direction)
    (hτ : IsTest c τ) :
    ∫ r, projection l m φ r * (deriv (deriv τ) r - (l * (l + 1) / r ^ 2 + W r) * τ r) = 0 := by
  obtain ⟨p, q, hp, hpq, hz, hz2⟩ : ∃ p q, c < p ∧ p < q ∧ (∀ x, x ∉ Ioo p q → τ x = 0) ∧
      ∀ x, x ∉ Ioo p q → deriv (deriv τ) x = 0 := by
    obtain ⟨p₁, q₁, h1, h2, h3⟩ := hτ.exists_range
    obtain ⟨p₂, q₂, h4, h5, h6⟩ := hτ.derivative.derivative.exists_range
    refine ⟨min p₁ p₂, max q₁ q₂, lt_min h1 h4,
      (min_le_left _ _).trans_lt (h2.trans_le (le_max_left _ _)), fun x hx => h3 x fun h => hx ?_,
      fun x hx => h6 x fun h => hx ?_⟩
    · exact ⟨(min_le_left _ _).trans_lt h.1, h.2.trans_le (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans_lt h.1, h.2.trans_le (le_max_right _ _)⟩
  have hp0 : 0 < p := hc.trans_lt hp
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ → ℝ, κ = fun r => deriv (deriv τ) r - (l * (l + 1) / r ^ 2 + W r) * τ r :=
    ⟨_, rfl⟩
  have hκ0 : ∀ r, r ∉ Ioo p q → κ r = 0 := fun r hr => by rw [hκ]; simp [hz r hr, hz2 r hr]
  obtain ⟨F, hF⟩ : ∃ F : Space3 → ℝ, F = fun x =>
      κ ‖x‖ * ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x) * φ x := ⟨_, rfl⟩
  have h1 := hs _ (hτ.inSpace hc l m)
  have e1 : ∫ x, F x = 0 := by
    rw [← h1]
    refine integral_congr_ae ?_
    have h0 : ∀ᵐ x : Space3, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    rw [hτ.laplacian_inSpace l m hx, hF, hκ, smul_eq_mul]
    ring
  -- the product is integrable
  have hann : IsCompact {x : Space3 | ‖x‖ ∈ Icc p q} := by
    refine (isCompact_closedBall (0 : Space3) q).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) fun x hx => ?_
    rw [mem_closedBall_zero_iff]; exact hx.2
  have hint : Integrable F := by
    have hsupp : Function.support F ⊆ {x : Space3 | ‖x‖ ∈ Icc p q} := fun x hx => by
      by_contra h2
      refine hx ?_
      rw [hF]
      simp only [hκ0 _ fun h => h2 (Ioo_subset_Icc_self h), zero_mul]
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
    have hne : ∀ x : Space3, ‖x‖ ∈ Icc p q → ‖x‖ ≠ 0 := fun x hx => (hp0.trans_le hx.1).ne'
    have c1 : ContinuousOn (fun x : Space3 => ‖x‖⁻¹) {x : Space3 | ‖x‖ ∈ Icc p q} :=
      continuous_norm.continuousOn.inv₀ hne
    have c2 : ContinuousOn (cosAngle (m : Space3)) {x : Space3 | ‖x‖ ∈ Icc p q} :=
      (continuous_const.inner continuous_id).continuousOn.mul c1
    have c3 : ContinuousOn (fun x => ‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x) * φ x)
        {x : Space3 | ‖x‖ ∈ Icc p q} :=
      (c1.mul ((continuous_legendre l).comp_continuousOn c2)).mul
        (hφ.mono fun x hx => hp.trans_le hx.1)
    have c4 : ContinuousOn (fun x : Space3 => deriv (deriv τ) ‖x‖ - l * (l + 1) / ‖x‖ ^ 2 * τ ‖x‖)
        {x : Space3 | ‖x‖ ∈ Icc p q} := by
      refine (hτ.derivative.derivative.smooth.continuous.comp continuous_norm).continuousOn.sub
        (ContinuousOn.mul ?_ (hτ.smooth.continuous.comp continuous_norm).continuousOn)
      exact ContinuousOn.div continuousOn_const (continuous_norm.pow 2).continuousOn
        fun x hx => pow_ne_zero 2 (hne x hx)
    have i1 := (c4.mul c3).integrableOn_compact (μ := volume) hann
    have i2 := ((hτ.smooth.continuous.comp continuous_norm).continuousOn.mul c3).integrableOn_compact
      (μ := volume) hann
    have i3 : IntegrableOn (fun x : Space3 => W ‖x‖ * (τ ‖x‖ *
        (‖x‖⁻¹ * legendre l (cosAngle (m : Space3) x) * φ x))) {x : Space3 | ‖x‖ ∈ Icc p q} :=
      i2.bdd_mul (c := M) (hW.meas.comp measurable_norm).aestronglyMeasurable
        (ae_of_all _ fun x => hW.abs_le _)
    refine (i1.sub i3).congr (ae_of_all _ fun x => ?_)
    rw [hF, hκ]
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  rw [integral_space_eq hint] at e1
  rw [← e1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have e2 : ∀ n : Direction, F (r • (n : Space3)) = κ r * r⁻¹ *
        (φ (r • (n : Space3)) * legendre l (inner ℝ (n : Space3) (m : Space3))) := fun n => by
      rw [hF]
      simp only [cosAngle_smul m n hr, norm_smul, norm_direction, Real.norm_of_nonneg hr.le, mul_one]
      ring
    simp only [e2, integral_const_mul, projection, smul_eq_mul, hκ]
    field_simp
  · intro r hr
    have h2 : κ r = 0 := hκ0 r fun h => hr (hp0.trans h.1)
    rw [hκ] at h2
    simp only [h2, mul_zero]

end Project

/-! ## C. What enters the averages -/

lemma IsTestInSpace.continuous_laplacian {c : ℝ} {ζ : Space3 → ℝ} (h : IsTestInSpace c ζ) :
    Continuous (Δ ζ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine continuous_finsetSum _ fun i _ => ?_
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space3) ℝ
    ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]).continuous.comp
    ((contDiff_infty.1 h.smooth 2).continuous_iteratedFDeriv')

lemma laplacian_eq_zero_of_notMem {ζ : Space3 → ℝ} {x : Space3} (hx : x ∉ tsupport ζ) :
    (Δ ζ) x = 0 := by
  have h1 : ζ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [(laplacian_congr_nhds h1).self_of_nhds, laplacian_const]
  rfl

lemma IsTestInSpace.integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ}
    {c M : ℝ} {ζ : Space3 → ℝ} (h : IsTestInSpace c ζ) (hW : BoundedBy W M) {φ : Space3 → E}
    (hφ : ContinuousOn φ {x | c < ‖x‖}) :
    Integrable fun x => ((Δ ζ) x - W ‖x‖ * ζ x) • φ x := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ζ) fun x hx => ?_).1 ?_
  · by_contra h1
    refine hx ?_
    simp only [laplacian_eq_zero_of_notMem h1, image_eq_zero_of_notMem_tsupport h1, mul_zero,
      sub_zero, zero_smul]
  · have h1 := hφ.mono h.beyond
    have i1 := (h.continuous_laplacian.continuousOn.smul h1).integrableOn_compact (μ := volume) h.compact
    have i2 := (h.smooth.continuous.continuousOn.smul h1).integrableOn_compact (μ := volume) h.compact
    have i3 : IntegrableOn (fun x : Space3 => W ‖x‖ • (ζ x • φ x)) (tsupport ζ) :=
      i2.bdd_smul M (hW.meas.comp measurable_norm).aestronglyMeasurable
        (ae_of_all _ fun x => hW.abs_le _)
    refine (i1.sub i3).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, Pi.smul_apply', sub_smul, smul_smul]

end PhyslibColdAtoms.Scattering
