/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.GroundCompact
import Mathlib.Algebra.Order.Chebyshev

/-!
# A wave in a cube with a hole

## Overview

The gap of the kinetic energy says that a wave in a cube is close to its mean if its slope is small. This file proves
it when the slope is known to be small only outside of a set of small volume, a hole, and is merely bounded in it.
In a dilute gas the hole is the union of small balls about the other atoms, where the interaction bends the wave.

## Idea

Without the square, the distance from the mean is at most the side of the cube times the mean slope, and the mean
slope sees the hole only through its volume. The step back to the square uses small cells of side `h`, in each of which
the wave is close to its own mean up to `h` times its slope. No Sobolev inequality is needed.

## Key results

* `integral_norm_sub_mean_le` : the gap without the square.
* `cube_hole_le` : **a wave in a cube with a hole.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Poincaré inequalities in punctured domains*, Ann. of Math. 158, 1067 (2003),
  for a sharper inequality of this kind, proved in another way.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology ENNReal

/-! ## A. Without the square -/

/-- On a line, two values of a function differ by at most `ℓ` times the mean slope. -/
lemma norm_sub_le_line {ℓ : ℝ} (hℓ : 0 < ℓ) {f f' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') {x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ) (hy : y ∈ Set.Icc 0 ℓ) :
    ‖f x - f y‖ ≤ ℓ * ∫ z, ‖f' z‖ ∂lineUnif ℓ := by
  have h1 : f x - f y = ∫ z in y..x, f' z :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hf z) (hf'.intervalIntegrable _ _)).symm
  have h2 : ‖f x - f y‖ ≤ ∫ z in (0 : ℝ)..ℓ, ‖f' z‖ := by
    rw [h1, intervalIntegral.integral_of_le hℓ.le]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    refine setIntegral_mono_set ?_ (ae_of_all _ fun z => norm_nonneg _) (Filter.Eventually.of_forall ?_)
    · exact (hf'.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · intro z hz
      rw [Set.mem_uIoc] at hz
      rcases hz with h | h
      · exact ⟨hy.1.trans_lt h.1, h.2.trans hx.2⟩
      · exact ⟨hx.1.trans_lt h.1, h.2.trans hy.2⟩
  rw [integral_lineUnif hℓ, smul_eq_mul]
  exact h2.trans_eq (by field_simp)

/-- **The gap without the square**: two points of a cube, drawn at random. -/
lemma integral_norm_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) {f : Pos 3 → ℂ} (hf : ContDiff ℝ 1 f) :
    ∫ X, ∫ Y, ‖f X - f Y‖ ∂cubeUnif ℓ ∂cubeUnif ℓ ≤ ℓ * ∑ a, ∫ X, ‖partialD a f X‖ ∂cubeUnif ℓ := by
  have := lineUnif_isProbability hℓ
  have := cubeUnif_isProbability hℓ
  have hDc : ∀ a, Continuous (partialD a f) := fun a =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have iD : ∀ a, Integrable (fun X => ‖partialD a f X‖) (Measure.pi fun _ : Fin 3 => lineUnif ℓ) := fun a =>
    integrable_of_continuous_pi isCompact_Icc ae_lineUnif (hDc a).norm
  set H : Fin 3 → Pos 3 → ℝ := fun a X => ∫ s, ‖partialD a f (update X a s)‖ ∂lineUnif ℓ with hH
  have iH : ∀ a, Integrable (H a) (cubeUnif ℓ) := fun a => (integral_redraw a (iD a)).1
  have eH : ∀ a, ∫ X, H a X ∂cubeUnif ℓ = ∫ X, ‖partialD a f X‖ ∂cubeUnif ℓ := fun a =>
    (integral_redraw a (iD a)).2
  have hstep : ∀ a, ∀ X ∈ cube ℓ, ∀ s ∈ Set.Icc 0 ℓ, ‖f X - f (update X a s)‖ ≤ ℓ * H a X := by
    intro a X hX s hs
    have h1 := norm_sub_le_line hℓ (f := fun x => f (update X a x)) (f' := fun x => partialD a f (update X a x))
      (fun x => ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt x (hasDerivAt_update X a x))
      ((hDc a).comp (continuous_const.update a continuous_id)) (hX a (Set.mem_univ a)) hs
    simpa only [update_eq_self] using h1
  -- the three intermediate points
  have m1 : MeasurePreserving (fun z : Pos 3 × Pos 3 => update z.1 0 (z.2 0))
      ((cubeUnif ℓ).prod (cubeUnif ℓ)) (cubeUnif ℓ) :=
    (measurePreserving_redraw (μ := lineUnif ℓ) (0 : Fin 3)).comp
      ((MeasurePreserving.id _).prod (measurePreserving_eval (fun _ : Fin 3 => lineUnif ℓ) 0))
  have m0 : MeasurePreserving (Prod.fst : Pos 3 × Pos 3 → Pos 3) ((cubeUnif ℓ).prod (cubeUnif ℓ)) (cubeUnif ℓ) :=
    measurePreserving_fst
  have m2 : MeasurePreserving (Prod.snd : Pos 3 × Pos 3 → Pos 3) ((cubeUnif ℓ).prod (cubeUnif ℓ)) (cubeUnif ℓ) :=
    measurePreserving_snd
  have j0 : Integrable (fun z : Pos 3 × Pos 3 => H 0 z.1) ((cubeUnif ℓ).prod (cubeUnif ℓ)) :=
    (m0.integrable_comp (iH 0).aestronglyMeasurable).2 (iH 0)
  have j1 : Integrable (fun z : Pos 3 × Pos 3 => H 1 (update z.1 0 (z.2 0))) ((cubeUnif ℓ).prod (cubeUnif ℓ)) :=
    (m1.integrable_comp (iH 1).aestronglyMeasurable).2 (iH 1)
  have j2 : Integrable (fun z : Pos 3 × Pos 3 => H 2 z.2) ((cubeUnif ℓ).prod (cubeUnif ℓ)) :=
    (m2.integrable_comp (iH 2).aestronglyMeasurable).2 (iH 2)
  have comp : ∀ {p : Pos 3 × Pos 3 → Pos 3} (_ : MeasurePreserving p ((cubeUnif ℓ).prod (cubeUnif ℓ)) (cubeUnif ℓ))
      (a : Fin 3), ∫ z, H a (p z) ∂((cubeUnif ℓ).prod (cubeUnif ℓ)) = ∫ X, ‖partialD a f X‖ ∂cubeUnif ℓ := by
    intro p hp a
    rw [← eH a]
    have h := integral_map (μ := (cubeUnif ℓ).prod (cubeUnif ℓ)) hp.measurable.aemeasurable (f := H a)
      (by rw [hp.map_eq]; exact (iH a).aestronglyMeasurable)
    rw [hp.map_eq] at h
    exact h.symm
  have hK : ∀ᵐ z ∂((cubeUnif ℓ).prod (cubeUnif ℓ)), z.1 ∈ cube ℓ ∧ z.2 ∈ cube ℓ := by
    filter_upwards [m0.quasiMeasurePreserving.ae ae_cubeUnif, m2.quasiMeasurePreserving.ae ae_cubeUnif]
      with z h1 h2 using ⟨h1, h2⟩
  have hcd : Continuous fun z : Pos 3 × Pos 3 => ‖f z.1 - f z.2‖ := by
    have := hf.continuous
    fun_prop
  have iF : Integrable (fun z : Pos 3 × Pos 3 => ‖f z.1 - f z.2‖) ((cubeUnif ℓ).prod (cubeUnif ℓ)) := by
    obtain ⟨C, hC⟩ := ((isCompact_cube (ℓ := ℓ)).prod (isCompact_cube (ℓ := ℓ))).exists_bound_of_continuousOn
      hcd.continuousOn
    refine Integrable.of_bound hcd.aestronglyMeasurable C ?_
    filter_upwards [hK] with z hz using hC z hz
  rw [integral_integral iF]
  have hle : ∀ᵐ z ∂((cubeUnif ℓ).prod (cubeUnif ℓ)), ‖f z.1 - f z.2‖ ≤
      ℓ * (H 0 z.1 + H 1 (update z.1 0 (z.2 0)) + H 2 z.2) := by
    filter_upwards [hK] with z hz
    obtain ⟨X, Y⟩ := z
    obtain ⟨hX, hY⟩ := hz
    simp only at hX hY ⊢
    have hz1 : update X 0 (Y 0) ∈ cube ℓ := fun a _ => by
      by_cases ha : a = 0
      · subst ha; simpa using hY 0 (Set.mem_univ _)
      · simpa [ha] using hX a (Set.mem_univ _)
    have e2 : update (update X 0 (Y 0)) 1 (Y 1) = update Y 2 (X 2) := by
      ext a
      fin_cases a <;> simp
    have s0 := hstep 0 X hX (Y 0) (hY 0 (Set.mem_univ _))
    have s1 := hstep 1 _ hz1 (Y 1) (hY 1 (Set.mem_univ _))
    have s2 := hstep 2 Y hY (X 2) (hX 2 (Set.mem_univ _))
    rw [e2] at s1
    rw [norm_sub_rev] at s2
    have s3 := norm_sub_le_norm_sub_add_norm_sub (f X) (f (update X 0 (Y 0))) (f Y)
    have s4 := norm_sub_le_norm_sub_add_norm_sub (f (update X 0 (Y 0))) (f (update Y 2 (X 2))) (f Y)
    linarith
  have j3 : Integrable (fun z : Pos 3 × Pos 3 => H 0 z.1 + H 1 (update z.1 0 (z.2 0)))
      ((cubeUnif ℓ).prod (cubeUnif ℓ)) := j0.add j1
  have j4 : Integrable (fun z : Pos 3 × Pos 3 => ℓ * (H 0 z.1 + H 1 (update z.1 0 (z.2 0)) + H 2 z.2))
      ((cubeUnif ℓ).prod (cubeUnif ℓ)) := (j3.add j2).const_mul ℓ
  refine (integral_mono_ae iF j4 hle).trans_eq ?_
  rw [integral_const_mul, integral_add j3 j2, integral_add j0 j1, comp m0, comp m1, comp m2, Fin.sum_univ_three]

/-- A wave in a cube differs from its mean, on average, by at most the side times the mean slope. -/
lemma integral_norm_sub_mean_le {ℓ : ℝ} (hℓ : 0 < ℓ) {f : Pos 3 → ℂ} (hf : ContDiff ℝ 1 f) :
    ∫ X in cube ℓ, ‖f X - ∫ Y, f Y ∂cubeUnif ℓ‖ ≤ ℓ * ∑ a, ∫ X in cube ℓ, ‖partialD a f X‖ := by
  have := lineUnif_isProbability hℓ
  have := cubeUnif_isProbability hℓ
  have h1 := integral_norm_sub_le hℓ hf
  have hc := hf.continuous
  have iC : Integrable f (cubeUnif ℓ) := by
    obtain ⟨C, hC⟩ := (isCompact_cube (ℓ := ℓ)).exists_bound_of_continuousOn hc.continuousOn
    refine Integrable.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [ae_cubeUnif] with X hX using hC X hX
  have iN : Integrable (fun z : Pos 3 × Pos 3 => ‖f z.1 - f z.2‖) ((cubeUnif ℓ).prod (cubeUnif ℓ)) :=
    ((iC.comp_fst (cubeUnif ℓ)).sub (iC.comp_snd (cubeUnif ℓ))).norm
  have h2 : ∫ X, ‖f X - ∫ Y, f Y ∂cubeUnif ℓ‖ ∂cubeUnif ℓ ≤
      ∫ X, ∫ Y, ‖f X - f Y‖ ∂cubeUnif ℓ ∂cubeUnif ℓ := by
    refine integral_mono (iC.sub (integrable_const _)).norm iN.integral_prod_left fun X => ?_
    have h3 : f X - ∫ Y, f Y ∂cubeUnif ℓ = ∫ Y, (f X - f Y) ∂cubeUnif ℓ := by
      rw [integral_sub (integrable_const _) iC]
      simp
    simp only
    rw [h3]
    exact norm_integral_le_integral_norm _
  have h4 := h2.trans h1
  have h5 : 0 < ℓ ^ 3 := by positivity
  simp only [integral_cubeUnif hℓ] at h4
  rw [← mul_sum, mul_left_comm] at h4
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- A wave in a large cube, from its mean size and its slope in small cells. -/
lemma integral_norm_sq_cells_le {h : ℝ} (hh : 0 < h) (M : ℕ) {g : Pos 3 → ℂ} (hg : ContDiff ℝ 1 g) :
    ∫ x in cube (M * h), ‖g x‖ ^ 2 ≤ (h ^ 3)⁻¹ * (∫ x in cube (M * h), ‖g x‖) ^ 2 +
      h ^ 2 / 2 * ∫ x in cube (M * h), gradSq g x := by
  have c2 : Continuous (gradSq g) :=
    continuous_finsetSum _ fun a _ => ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
  rw [integral_cube_cells hh M (g := fun x => ‖g x‖ ^ 2) (hg.continuous.norm.pow 2),
    integral_cube_cells hh M (g := fun x => ‖g x‖) hg.continuous.norm, integral_cube_cells hh M c2]
  have h3 : 0 < h ^ 3 := by positivity
  have hcell : ∀ q : Fin 3 → Fin M, ∫ y in cube h, ‖g (y + corner h q)‖ ^ 2 ≤
      (h ^ 3)⁻¹ * (∫ y in cube h, ‖g (y + corner h q)‖) ^ 2 +
        h ^ 2 / 2 * ∫ y in cube h, gradSq g (y + corner h q) := fun q => by
    have hs : ContDiff ℝ 1 fun y => g (y + corner h q) := hg.comp (contDiff_id.add contDiff_const)
    have k1 := cube_gap_one hh hs
    simp only [gradSq_comp_add, integral_cubeUnif hh] at k1
    have k2 : ‖∫ y, g (y + corner h q) ∂cubeUnif h‖ ≤ (h ^ 3)⁻¹ * ∫ y in cube h, ‖g (y + corner h q)‖ := by
      rw [← integral_cubeUnif hh]
      exact norm_integral_le_integral_norm _
    have k3 := k1.trans (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) k2 2) _)
    have k4 := mul_le_mul_of_nonneg_left k3 h3.le
    rw [mul_inv_cancel_left₀ h3.ne'] at k4
    refine k4.trans_eq ?_
    field_simp
  refine (sum_le_sum fun q _ => hcell q).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  exact sum_sq_le_sq_sum_of_nonneg fun q _ => integral_nonneg fun _ => norm_nonneg _

/-! ## B. A cube with a hole -/

/-- Cauchy-Schwarz with a weight. -/
lemma sq_integral_weight_le {ℓ : ℝ} {s u : Pos 3 → ℝ} (hs : Measurable s) (h0 : ∀ x, 0 ≤ s x)
    (h1 : ∀ x, s x ≤ 1) (hu : Continuous u) :
    (∫ x in cube ℓ, s x * u x) ^ 2 ≤ (∫ x in cube ℓ, s x) * ∫ x in cube ℓ, s x * u x ^ 2 := by
  have iW : ∀ {g : Pos 3 → ℝ}, Continuous g → IntegrableOn (fun x => s x * g x) (cube ℓ) := fun hg =>
    (hg.continuousOn.integrableOn_compact isCompact_cube).bdd_mul (c := 1) hs.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
  have i0 : IntegrableOn s (cube ℓ) := by simpa using iW (continuous_const (y := (1 : ℝ)))
  have key : ∀ t : ℝ, 0 ≤ (∫ x in cube ℓ, s x) * (t * t) + (-2 * ∫ x in cube ℓ, s x * u x) * t +
      ∫ x in cube ℓ, s x * u x ^ 2 := fun t => by
    have k1 : 0 ≤ ∫ x in cube ℓ, s x * (t - u x) ^ 2 :=
      integral_nonneg fun x => mul_nonneg (h0 x) (sq_nonneg _)
    have k2 : ∀ x, s x * (t - u x) ^ 2 = (t * t * s x + (-2 * t) * (s x * u x)) + s x * u x ^ 2 := fun x => by ring
    have i1 : IntegrableOn (fun x => t * t * s x) (cube ℓ) := i0.const_mul _
    have i2 : IntegrableOn (fun x => (-2 * t) * (s x * u x)) (cube ℓ) := (iW hu).const_mul _
    have i3 : IntegrableOn (fun x => t * t * s x + (-2 * t) * (s x * u x)) (cube ℓ) := i1.add i2
    have i4 : IntegrableOn (fun x => s x * u x ^ 2) (cube ℓ) := iW (hu.pow 2)
    simp only [k2] at k1
    rw [integral_add i3 i4, integral_add i1 i2, integral_const_mul, integral_const_mul] at k1
    linarith
  have h := discrim_le_zero key
  rw [discrim] at h
  nlinarith

lemma volume_real_cube {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : volume.real (cube ℓ) = ℓ ^ 3 := by
  rw [Measure.real, cube, volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_pow, ENNReal.toReal_ofReal hℓ]

/-- The square of a mean over a cube, from a part `1 - s` of it and a small rest `s`. -/
lemma sq_integral_hole_le {ℓ v : ℝ} (hℓ : 0 ≤ ℓ) {s u : Pos 3 → ℝ} (hs : Measurable s) (h0 : ∀ x, 0 ≤ s x)
    (h1 : ∀ x, s x ≤ 1) (hv : ∫ x in cube ℓ, s x ≤ v) (hu : Continuous u) :
    (∫ x in cube ℓ, u x) ^ 2 ≤ 2 * ℓ ^ 3 * (∫ x in cube ℓ, (1 - s x) * u x ^ 2) +
      2 * v * ∫ x in cube ℓ, u x ^ 2 := by
  have h0' : ∀ x, 0 ≤ 1 - s x := fun x => sub_nonneg.2 (h1 x)
  have h1' : ∀ x, 1 - s x ≤ 1 := fun x => by linarith [h0 x]
  have hs' : Measurable fun x => 1 - s x := hs.const_sub 1
  have iC : ∀ {g : Pos 3 → ℝ}, Continuous g → IntegrableOn g (cube ℓ) := fun hg =>
    hg.continuousOn.integrableOn_compact isCompact_cube
  have iW : ∀ {t g : Pos 3 → ℝ}, Measurable t → (∀ x, 0 ≤ t x) → (∀ x, t x ≤ 1) → Continuous g →
      IntegrableOn (fun x => t x * g x) (cube ℓ) := fun ht k0 k1 hg =>
    (iC hg).bdd_mul (c := 1) ht.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (k0 x)]; exact k1 x)
  have e1 : ∫ x in cube ℓ, u x = (∫ x in cube ℓ, (1 - s x) * u x) + ∫ x in cube ℓ, s x * u x := by
    rw [← integral_add (iW hs' h0' h1' hu) (iW hs h0 h1 hu)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have k1 := sq_integral_weight_le (ℓ := ℓ) hs' h0' h1' hu
  have k2 := sq_integral_weight_le (ℓ := ℓ) hs h0 h1 hu
  have k3 : ∫ x in cube ℓ, (1 - s x) ≤ ℓ ^ 3 := by
    have i0 : IntegrableOn (fun x => 1 - s x) (cube ℓ) := by
      simpa using iW hs' h0' h1' (continuous_const (y := (1 : ℝ)))
    refine (integral_mono i0 (iC continuous_const) h1').trans_eq ?_
    rw [setIntegral_const, volume_real_cube hℓ, smul_eq_mul, mul_one]
  have k4 : ∫ x in cube ℓ, s x * u x ^ 2 ≤ ∫ x in cube ℓ, u x ^ 2 :=
    integral_mono (iW hs h0 h1 (hu.pow 2)) (iC (hu.pow 2)) fun x =>
      mul_le_of_le_one_left (sq_nonneg _) (h1 x)
  have p1 : 0 ≤ ∫ x in cube ℓ, (1 - s x) * u x ^ 2 := integral_nonneg fun x => mul_nonneg (h0' x) (sq_nonneg _)
  have p2 : 0 ≤ ∫ x in cube ℓ, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have p3 : 0 ≤ ∫ x in cube ℓ, s x := integral_nonneg h0
  have q1 := k1.trans (mul_le_mul_of_nonneg_right k3 p1)
  have q2 := k2.trans ((mul_le_mul_of_nonneg_left k4 p3).trans (mul_le_mul_of_nonneg_right hv p2))
  rw [e1]
  have q3 := add_sq_le (a := ∫ x in cube ℓ, (1 - s x) * u x) (b := ∫ x in cube ℓ, s x * u x)
  linarith

/-- **A wave in a cube with a hole.** The wave differs little from its mean if its slope is small outside of a
hole `s` of small volume `v`; the slope in the hole only has to be bounded. The cube is divided into cells of
side `h`, which is small as well. -/
theorem cube_hole_le {h v : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M) {s : Pos 3 → ℝ} (hs : Measurable s)
    (h0 : ∀ x, 0 ≤ s x) (h1 : ∀ x, s x ≤ 1) (hv : ∫ x in cube (M * h), s x ≤ v) {f : Pos 3 → ℂ}
    (hf : ContDiff ℝ 1 f) : ∃ c : ℂ, ∫ x in cube (M * h), ‖f x - c‖ ^ 2 ≤
      6 * (M * h) ^ 5 / h ^ 3 * (∫ x in cube (M * h), (1 - s x) * gradSq f x) +
        (6 * (M * h) ^ 2 / h ^ 3 * v + h ^ 2 / 2) * ∫ x in cube (M * h), gradSq f x := by
  set k := M * h with hk
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hk0 : 0 < k := by positivity
  refine ⟨∫ Y, f Y ∂cubeUnif k, ?_⟩
  set c := ∫ Y, f Y ∂cubeUnif k
  have hg : ContDiff ℝ 1 fun x => f x - c := hf.sub contDiff_const
  have e1 : ∀ x, gradSq (fun x => f x - c) x = gradSq f x := fun x => by
    simp only [gradSq, partialD, fderiv_sub_const]
  have k1 := integral_norm_sq_cells_le hh M hg
  simp only [e1, ← hk] at k1
  have hDc : ∀ a, Continuous (partialD a f) := fun a =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have iC : ∀ {g : Pos 3 → ℝ}, Continuous g → IntegrableOn g (cube k) := fun hg =>
    hg.continuousOn.integrableOn_compact isCompact_cube
  have iW : ∀ {g : Pos 3 → ℝ}, Continuous g → IntegrableOn (fun x => (1 - s x) * g x) (cube k) := fun hg =>
    (iC hg).bdd_mul (c := 1) (hs.const_sub 1).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (h1 x))]; linarith [h0 x])
  have k2 : (∫ x in cube k, ‖f x - c‖) ^ 2 ≤ k ^ 2 * (3 * (2 * k ^ 3 *
      (∫ x in cube k, (1 - s x) * gradSq f x) + 2 * v * ∫ x in cube k, gradSq f x)) := by
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) (integral_norm_sub_mean_le hk0 hf) 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_univ, Fintype.card_fin, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have k3 := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin 3))) =>
      sq_integral_hole_le hk0.le hs h0 h1 hv (hDc a).norm
    refine k3.trans_eq ?_
    simp only [gradSq, mul_sum]
    have j1 : ∀ a ∈ (univ : Finset (Fin 3)), IntegrableOn (fun x => (1 - s x) * ‖partialD a f x‖ ^ 2) (cube k) :=
      fun a _ => iW ((hDc a).norm.pow 2)
    have j2 : ∀ a ∈ (univ : Finset (Fin 3)), IntegrableOn (fun x => ‖partialD a f x‖ ^ 2) (cube k) :=
      fun a _ => iC ((hDc a).norm.pow 2)
    rw [sum_add_distrib, integral_finsetSum _ j1, integral_finsetSum _ j2, mul_sum, mul_sum]
  have h3 : 0 < h ^ 3 := by positivity
  have k4 := mul_le_mul_of_nonneg_left k2 (inv_pos.2 h3).le
  refine k1.trans ((add_le_add_left k4 _).trans_eq ?_)
  field_simp
  ring

end PhyslibColdAtoms.DiluteGas
