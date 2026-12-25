/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import PhyslibColdAtoms.DiluteGas.TrapExample

/-!
# A ground state has no zero

## Overview

Let `φ ≥ 0` be a solution of `Δφ = qφ` with a continuous `q`. Then `φ` is positive everywhere or zero
everywhere. This is the strong maximum principle, proved here with the function of Hopf.

## Idea

Take a ball in which `φ > 0`, with a zero of `φ` on its surface. In a shell just inside, `φ` is at least
`δ(e^{-αs} - e^{-αR²})`, with `s` the square of the distance from the centre. That function has a slope at the
surface, but `φ` has a minimum there and so no slope.

## Key results

* `lapR_radial` : `Δ F(|x - y|²) = 6F' + 4sF''`.
* `lapR_nonneg_of_min` : `Δg ≥ 0` at a local minimum.
* `pos_of_equation` : **`φ > 0` everywhere.**

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, section 3.2.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos gradSq partialD)
open scoped Topology

/-! ## A. Radial functions -/

lemma hasFDerivAt_sqDist (x : Pos 3) : HasFDerivAt sqDist ((2 : ℝ) • dotL x) x := by
  have h := ((contDiff_sqDist (n := 1)).differentiable one_ne_zero x).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_))
  change fderiv ℝ sqDist x (Pi.single a 1) = ((2 : ℝ) • dotL x) (Pi.single a 1)
  rw [fderiv_sqDist, _root_.smul_apply, dotL_single, smul_eq_mul]

lemma hasFDerivAt_sqDist_sub (y x : Pos 3) :
    HasFDerivAt (fun x => sqDist (x - y)) ((2 : ℝ) • dotL (x - y)) x := by
  have h1 : HasFDerivAt (fun x : Pos 3 => x - y) (ContinuousLinearMap.id ℝ (Pos 3)) x :=
    (hasFDerivAt_id x).sub_const y
  have h2 := HasFDerivAt.comp x (hasFDerivAt_sqDist (x - y)) h1
  rw [ContinuousLinearMap.comp_id] at h2
  exact h2

/-- The derivative of a radial function along an axis. -/
lemma fderiv_radial {F : ℝ → ℝ} {F' : ℝ} {y x : Pos 3} (hF : HasDerivAt F F' (sqDist (x - y))) (a : Fin 3) :
    fderiv ℝ (fun x => F (sqDist (x - y))) x (Pi.single a 1) = 2 * (x a - y a) * F' := by
  have h2 := HasDerivAt.comp_hasFDerivAt (f := fun x => sqDist (x - y)) x hF (hasFDerivAt_sqDist_sub y x)
  have h3 : fderiv ℝ (fun x => F (sqDist (x - y))) x = F' • ((2 : ℝ) • dotL (x - y)) := h2.fderiv
  rw [h3]
  simp only [_root_.smul_apply, dotL_single, smul_eq_mul, Pi.sub_apply]
  ring

/-- **The Laplacian of a radial function** of `s = |x - y|²` is `6F' + 4sF''`. -/
lemma lapR_radial {F F' F'' : ℝ → ℝ} (hF : ∀ s, HasDerivAt F (F' s) s) (hF' : ∀ s, HasDerivAt F' (F'' s) s)
    (y x : Pos 3) : lapR (fun x => F (sqDist (x - y))) x =
      6 * F' (sqDist (x - y)) + 4 * sqDist (x - y) * F'' (sqDist (x - y)) := by
  have h1 : ∀ a, fderiv ℝ (fun z => fderiv ℝ (fun x => F (sqDist (x - y))) z (Pi.single a 1)) x
      (Pi.single a 1) = 2 * F' (sqDist (x - y)) + 4 * (x a - y a) ^ 2 * F'' (sqDist (x - y)) := fun a => by
    simp only [fderiv_radial (hF _)]
    have h2 : HasFDerivAt (fun z : Pos 3 => 2 * (z a - y a))
        ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasFDerivAt.sub_const _).const_mul 2
    have h4 := h2.fun_mul (HasDerivAt.comp_hasFDerivAt (f := fun x => sqDist (x - y)) x (hF' _)
      (hasFDerivAt_sqDist_sub y x))
    rw [show (fun z : Pos 3 => 2 * (z a - y a) * F' (sqDist (z - y))) =
      fun z => 2 * (z a - y a) * (F' ∘ fun x => sqDist (x - y)) z from rfl, h4.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, dotL_single, smul_eq_mul, Pi.sub_apply, Function.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    ring
  rw [lapR, sum_congr rfl fun a _ => h1 a, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    ← sum_mul, ← mul_sum]
  rw [show ∑ a, (x a - y a) ^ 2 = sqDist (x - y) from rfl]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-! ## B. A minimum -/

/-- The second derivative is not negative at a minimum. -/
lemma second_deriv_nonneg {h h' : ℝ → ℝ} {h'' : ℝ} (h1 : ∀ t, HasDerivAt h (h' t) t) (h2 : HasDerivAt h' h'' 0)
    (hmin : IsLocalMin h 0) : 0 ≤ h'' := by
  by_contra hneg
  push Not at hneg
  have e1 : deriv h = h' := funext fun t => (h1 t).deriv
  have h3 : h' 0 = 0 := by rw [← e1]; exact hmin.deriv_eq_zero
  have e2 : deriv (fun t => -h t) = fun t => -h' t := funext fun t => (h1 t).fun_neg.deriv
  have h4 : IsLocalMin (fun t => -h t) 0 := isLocalMin_of_deriv_deriv_pos
    (by rw [e2, h2.fun_neg.deriv]; linarith) (by rw [e2]; exact neg_eq_zero.2 h3) (h1 0).continuousAt.neg
  have h5 : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hmin, h4] with t h6 h7 using le_antisymm (neg_le_neg_iff.1 h7) h6
  have h6 : h' =ᶠ[𝓝 0] fun _ => 0 := by
    have := h5.deriv
    rw [e1] at this
    simpa using this
  have h7 := h2.congr_of_eventuallyEq h6.symm
  exact hneg.ne (h7.unique (hasDerivAt_const _ _))

lemma hasDerivAt_line (p v : Pos 3) (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • v) v t := by
  have h := ((hasDerivAt_id t).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- `Δg ≥ 0` at a local minimum. -/
lemma lapR_nonneg_of_min {g : Pos 3 → ℝ} (hg : ContDiff ℝ 2 g) {p : Pos 3} (hmin : IsLocalMin g p) :
    0 ≤ lapR g p := by
  refine sum_nonneg fun a _ => ?_
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • (Pi.single a 1 : Pos 3)) (Pi.single a 1) t := fun t =>
    hasDerivAt_line p (Pi.single a 1) t
  have e0 : p + (0 : ℝ) • (Pi.single a 1 : Pos 3) = p := by rw [zero_smul, add_zero]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (p + t • (Pi.single a 1 : Pos 3)))
      (fderiv ℝ g (p + t • Pi.single a 1) (Pi.single a 1)) t := fun t =>
    HasFDerivAt.comp_hasDerivAt t (hg.differentiable two_ne_zero (p + t • Pi.single a 1)).hasFDerivAt (hl t)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (p + t • Pi.single a 1) (Pi.single a 1))
      (fderiv ℝ (fun z => fderiv ℝ g z (Pi.single a 1)) p (Pi.single a 1)) 0 := by
    have h3 : HasFDerivAt (fun z => fderiv ℝ g z (Pi.single a 1))
        (fderiv ℝ (fun z => fderiv ℝ g z (Pi.single a 1)) p) (p + (0 : ℝ) • (Pi.single a 1 : Pos 3)) := by
      rw [e0]
      exact ((contDiff_slope hg a).differentiable one_ne_zero p).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) h3 (hl 0)
  refine second_deriv_nonneg h1 h2 ?_
  have h4 : Tendsto (fun t : ℝ => p + t • (Pi.single a 1 : Pos 3)) (𝓝 0) (𝓝 p) := by
    have := (hl 0).continuousAt.tendsto
    rwa [e0] at this
  filter_upwards [h4.eventually hmin] with t ht
  rwa [e0]

lemma lapR_sub_const_mul {g v : Pos 3 → ℝ} (hg : ContDiff ℝ 2 g) (hv : ContDiff ℝ 2 v) (δ : ℝ) (x : Pos 3) :
    lapR (fun x => g x - δ * v x) x = lapR g x - δ * lapR v x := by
  rw [lapR, lapR, lapR, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h1 : (fun y => fderiv ℝ (fun x => g x - δ * v x) y (Pi.single a 1)) =
      fun y => fderiv ℝ g y (Pi.single a 1) - δ * fderiv ℝ v y (Pi.single a 1) := funext fun y => by
    rw [((hg.differentiable two_ne_zero y).hasFDerivAt.fun_sub
      ((hv.differentiable two_ne_zero y).hasFDerivAt.const_mul δ)).fderiv]
    rfl
  rw [h1, (((contDiff_slope hg a).differentiable one_ne_zero x).hasFDerivAt.fun_sub
    (((contDiff_slope hv a).differentiable one_ne_zero x).hasFDerivAt.const_mul δ)).fderiv]
  rfl

/-! ## C. The function of Hopf -/

lemma contDiff_sqDist_sub {n : WithTop ℕ∞} (y : Pos 3) : ContDiff ℝ n fun x => sqDist (x - y) :=
  contDiff_sqDist.comp (contDiff_id.sub contDiff_const)

/-- Far from its centre, a narrow Gaussian grows under `Δ - K`. -/
lemma lapR_hopf_gt {α K A s : ℝ} (hα : 0 < α) (hs : A ≤ s) (hK : 0 ≤ K)
    (hαK : 6 * α + K < 4 * α ^ 2 * A) {b : ℝ} (hb : 0 ≤ b) :
    K * (Real.exp (-(α * s)) - b) < 6 * (-α * Real.exp (-(α * s))) + 4 * s * (α ^ 2 * Real.exp (-(α * s))) := by
  have he := Real.exp_pos (-(α * s))
  have h1 : 4 * α ^ 2 * A ≤ 4 * α ^ 2 * s := mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : K * b ≥ 0 := mul_nonneg hK hb
  have h3 : 0 < (4 * α ^ 2 * s - 6 * α - K) * Real.exp (-(α * s)) := mul_pos (by linarith) he
  linarith

/-- **A solution `φ ≥ 0` of `Δφ = qφ` that is not zero everywhere has no zero.** -/
theorem pos_of_equation {φ q : Pos 3 → ℝ} (hφ : ContDiff ℝ 2 φ) (h0 : ∀ x, 0 ≤ φ x) (hq : Continuous q)
    (heq : ∀ x, lapR φ x = q x * φ x) (hne : ∃ x, φ x ≠ 0) (x : Pos 3) : 0 < φ x := by
  refine (h0 x).lt_of_ne' fun hx => ?_
  obtain ⟨y, hy⟩ := hne
  have hφc := hφ.continuous
  -- the zero that is nearest to `y`
  have hballs : ∀ r : ℝ, IsCompact {x : Pos 3 | sqDist (x - y) ≤ r} := fun r => by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (contDiff_sqDist_sub (n := 1) y).continuous
      continuous_const) (Metric.isBounded_closedBall (x := y) (r := √r) |>.subset fun z hz => ?_)
    rw [mem_closedBall_iff_norm]
    refine (norm_le_eucl _).trans (Real.le_sqrt_of_sq_le ?_)
    rw [eucl_sq]
    exact hz
  obtain ⟨z, ⟨hz1, hz2⟩, hzmin⟩ := ((hballs (sqDist (x - y))).inter_right
    (isClosed_singleton.preimage hφc : IsClosed (φ ⁻¹' {0}))).exists_isMinOn ⟨x, le_refl (sqDist (x - y)), hx⟩
      (contDiff_sqDist_sub (n := 1) y).continuous.continuousOn
  have hz0 : φ z = 0 := hz2
  set A := sqDist (z - y) with hA
  have hin : ∀ p, sqDist (p - y) < A → 0 < φ p := fun p hp => by
    refine (h0 p).lt_of_ne' fun h => ?_
    exact absurd (hzmin ⟨hp.le.trans hz1, h⟩) (not_le.2 hp)
  have hA0 : 0 < A := by
    refine (sqDist_nonneg _).lt_of_ne' fun h => hy ?_
    have h1 : eucl (z - y) = 0 := by
      have : eucl (z - y) ^ 2 = 0 := (eucl_sq (z - y)).trans h
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [← sub_eq_zero.1 (eucl_eq_zero.1 h1)]
    exact hz0
  -- constants
  obtain ⟨K₀, hK₀⟩ := (hballs A).exists_bound_of_continuousOn hq.continuousOn
  set K := max K₀ 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  set α := (6 + K) / A + 1 with hα
  have hα1 : 1 ≤ α := by rw [hα]; linarith [div_nonneg (by linarith : 0 ≤ 6 + K) hA0.le]
  have hα0 : 0 < α := by linarith
  have hαA : 6 + K < α * A := by
    rw [hα, add_mul, div_mul_cancel₀ _ hA0.ne']
    linarith
  have hαK : 6 * α + K < 4 * α ^ 2 * (A / 4) := by
    have h1 := mul_lt_mul_of_pos_left hαA hα0
    have h2 : K ≤ α * K := le_mul_of_one_le_left hK0 hα1
    nlinarith
  set b := Real.exp (-(α * A)) with hb
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  set v : Pos 3 → ℝ := fun p => Real.exp (-(α * sqDist (p - y))) - b with hv
  have hvc : ContDiff ℝ 2 v := ((contDiff_const.mul (contDiff_sqDist_sub y)).neg.exp).sub contDiff_const
  have d1 : ∀ s, HasDerivAt (fun s => Real.exp (-(α * s)) - b) (-α * Real.exp (-(α * s))) s := fun s => by
    have := (((hasDerivAt_id s).const_mul α).fun_neg.exp).sub_const b
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have d2 : ∀ s, HasDerivAt (fun s => -α * Real.exp (-(α * s))) (α ^ 2 * Real.exp (-(α * s))) s := fun s => by
    have := (((hasDerivAt_id s).const_mul α).fun_neg.exp).const_mul (-α)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have hvle : ∀ p, v p ≤ 1 := fun p => by
    have : Real.exp (-(α * sqDist (p - y))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hα0.le (sqDist_nonneg _)))
    simp only [hv]
    linarith
  -- a lower bound for `φ` in the inner ball
  obtain ⟨p₀, hp₀, hp₀min⟩ := (hballs (A / 4)).exists_isMinOn ⟨y, by
    rw [Set.mem_ofPred_eq, sub_self]; simp [sqDist]; positivity⟩ hφc.continuousOn
  set δ := φ p₀ with hδ
  have hδ0 : 0 < δ := hin p₀ (lt_of_le_of_lt hp₀ (by linarith))
  -- `φ ≥ δ v` in the whole ball
  have hle : ∀ p, sqDist (p - y) ≤ A → 0 ≤ φ p - δ * v p := by
    obtain ⟨p, hp, hpmin⟩ := (hballs A).exists_isMinOn ⟨z, le_refl A⟩
      (hφc.sub (hvc.continuous.const_mul δ : Continuous fun p => δ * v p)).continuousOn
    suffices h : 0 ≤ φ p - δ * v p from fun p' hp' => h.trans (hpmin hp')
    by_contra hneg
    push Not at hneg
    have h1 : A / 4 < sqDist (p - y) := by
      by_contra h2
      have h3 : δ ≤ φ p := hp₀min (not_lt.1 h2)
      have h4 := mul_le_mul_of_nonneg_left (hvle p) hδ0.le
      linarith
    have h2 : sqDist (p - y) < A := by
      refine lt_of_le_of_ne hp fun h3 => ?_
      have : v p = 0 := by simp only [hv, h3, hb, sub_self]
      rw [this, mul_zero, sub_zero] at hneg
      exact absurd (h0 p) (not_le.2 hneg)
    have h3 : IsLocalMin (fun p => φ p - δ * v p) p :=
      hpmin.isLocalMin (Filter.mem_of_superset ((isOpen_lt (contDiff_sqDist_sub (n := 1) y).continuous
        continuous_const).mem_nhds h2) fun p' (hp' : sqDist (p' - y) < A) => hp'.le)
    have h4 := lapR_nonneg_of_min (hφ.sub (contDiff_const.mul hvc)) h3
    rw [lapR_sub_const_mul hφ hvc, heq, lapR_radial d1 d2] at h4
    have h5 := lapR_hopf_gt hα0 h1.le hK0 hαK hb0
    have h6 : q p * φ p ≤ K * φ p := mul_le_mul_of_nonneg_right
      (((Real.le_norm_self _).trans (hK₀ p hp)).trans (le_max_left _ _)) (h0 p)
    have h7 : K * φ p ≤ K * (δ * v p) := mul_le_mul_of_nonneg_left (by linarith) hK0
    have h8 := mul_lt_mul_of_pos_left h5 hδ0
    simp only [hv] at h7
    linarith
  -- the slope at the zero
  have hl := hasDerivAt_line z (y - z)
  have e0 : z + (0 : ℝ) • (y - z) = z := by rw [zero_smul, add_zero]
  have hs : ∀ t : ℝ, sqDist (z + t • (y - z) - y) = (1 - t) ^ 2 * A := fun t => by
    rw [hA, sqDist, sqDist, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmin : fderiv ℝ φ z = 0 := by
    refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun p => ?_)
    rw [hz0]; exact h0 p
  have g1 : HasDerivAt (fun t : ℝ => φ (z + t • (y - z)) - δ * (Real.exp (-(α * ((1 - t) ^ 2 * A))) - b))
      (-(δ * (2 * α * A * b))) 0 := by
    have k1 := ((hφ.differentiable two_ne_zero (z + (0 : ℝ) • (y - z))).hasFDerivAt).comp_hasDerivAt
      (0 : ℝ) (hl 0)
    rw [e0, hmin] at k1
    have k2 : HasDerivAt (fun t : ℝ => -(α * ((1 - t) ^ 2 * A))) (2 * α * A) 0 := by
      have := (((((hasDerivAt_id (0 : ℝ)).const_sub 1).pow 2).mul_const A).const_mul α).fun_neg
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have k3 := k1.fun_sub ((k2.exp.sub_const b).const_mul δ)
    refine k3.congr_deriv ?_
    simp only [sub_zero, one_pow, one_mul, _root_.zero_apply, hb]
    ring
  have g2 : -(δ * (2 * α * A * b)) < 0 := by
    have : 0 < b := Real.exp_pos _
    have : 0 < δ * (2 * α * A * b) := by positivity
    linarith
  have g0 : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t ht => ne_of_gt ht
  have g3 := (hasDerivAt_iff_tendsto_slope_zero.1 g1).mono_left g0
  have g4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨t, h1, h2, h3⟩ := ((g3.eventually (gt_mem_nhds g2)).and (g4.and self_mem_nhdsWithin)).exists
  have h3 : 0 < t := h3
  simp only [zero_add, e0, hz0, sub_zero, one_pow, one_mul, ← hb, sub_self, mul_zero, smul_eq_mul] at h1
  have h4 := hle (z + t • (y - z)) (by
    rw [hs]
    exact mul_le_of_le_one_left hA0.le (pow_le_one₀ (by linarith) (by linarith)))
  simp only [hv, hs] at h4
  exact absurd h1 (not_lt.2 (mul_nonneg (inv_nonneg.2 h3.le) h4))

end PhyslibColdAtoms.DiluteGas
