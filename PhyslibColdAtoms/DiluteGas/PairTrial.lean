/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.DiluteGas.BoxEnergy

/-!
# A wave of two atoms that is exactly one far away

## Overview

The zero-energy wave of a pair, `ψ₀ = 1 - a/r` beyond the range, has the lowest energy near the other
atom, but it reaches its value `1` only at infinity. For many atoms in a box a wave is needed that is
exactly `1` beyond some distance, is zero in the hard core with a continuous slope, and costs hardly more.
Such a wave is `f = T(ψ₀)`, where `T` flattens the ends of the interval `[0, 1]` and has a slope of at
most `1/(1-4η)`.

## Key results

* `hasFDerivAt_radial` : the gradient of a function of the distance.
* `flatten` : the function `T`.
* `pairTrial` : the wave `f`; `contDiff_pairTrial`, `pairTrial_eq_one`, `pairTrial_eq_zero`.
* `lintegral_pairTrial_le` : `∫ (|∇f|² + U f²) d³x ≤ 4πa/(1-4η)²`.
-/

namespace PhyslibColdAtoms.DiluteGas

open MeasureTheory Finset Function Filter
open ManyAtoms (Pos)
open Scattering (ShortRange Space3)
open scoped ENNReal Topology

/-! ## A. Functions of the distance -/

/-- `∑ₐ xₐ dxₐ`. -/
noncomputable def dotL (x : Pos 3) : Pos 3 →L[ℝ] ℝ :=
  ∑ a, x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a

lemma dotL_single (x : Pos 3) (a : Fin 3) : dotL x (Pi.single a 1) = x a := by
  simp [dotL, Pi.single_apply]

lemma continuous_dotL : Continuous dotL := by
  unfold dotL
  fun_prop

lemma eucl_eq_zero {x : Pos 3} : eucl x = 0 ↔ x = 0 := by
  rw [eucl, norm_eq_zero]
  exact WithLp.toLp_eq_zero 2

lemma eucl_pos {x : Pos 3} (hx : x ≠ 0) : 0 < eucl x :=
  (eucl_nonneg x).lt_of_ne' fun h => hx (eucl_eq_zero.1 h)

lemma norm_le_eucl (x : Pos 3) : ‖x‖ ≤ eucl x :=
  (pi_norm_le_iff_of_nonneg (eucl_nonneg x)).2 fun a => abs_apply_le_eucl x a

lemma eucl_le_norm (x : Pos 3) : eucl x ≤ 2 * ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [eucl_sq]
  calc ∑ a, x a ^ 2 ≤ ∑ _a : Fin 3, ‖x‖ ^ 2 := sum_le_sum fun a _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x a) 2
    _ ≤ _ := by simp; nlinarith [sq_nonneg ‖x‖]

lemma norm_dotL_le (x : Pos 3) : ‖dotL x‖ ≤ 3 * eucl x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := eucl_nonneg x; positivity) fun y => ?_
  calc ‖dotL x y‖ ≤ ∑ a, ‖x a * y a‖ := by
        simpa [dotL] using norm_sum_le univ fun a => x a * y a
    _ ≤ ∑ _a : Fin 3, eucl x * ‖y‖ := sum_le_sum fun a _ => by
        rw [norm_mul]
        exact mul_le_mul (abs_apply_le_eucl x a) (norm_le_pi_norm y a) (norm_nonneg _) (eucl_nonneg x)
    _ = _ := by simp; ring

lemma hasFDerivAt_eucl {x : Pos 3} (hx : x ≠ 0) : HasFDerivAt eucl ((eucl x)⁻¹ • dotL x) x := by
  have hr := (eucl_pos hx).ne'
  have h1 : HasFDerivAt (fun y : Pos 3 => ∑ a, y a ^ 2) ((2 : ℝ) • dotL x) x := by
    have h2 : ∀ a ∈ (univ : Finset (Fin 3)), HasFDerivAt (fun y : Pos 3 => y a ^ 2)
        ((2 * x a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) x := fun a _ => by
      have := (hasFDerivAt_apply (𝕜 := ℝ) a x).pow 2
      simpa using this
    refine (HasFDerivAt.fun_sum h2).congr_fderiv ?_
    rw [dotL, smul_sum]
    exact sum_congr rfl fun a _ => by rw [smul_smul]
  have e : eucl = fun y => √(∑ a, y a ^ 2) := by
    ext y; rw [← eucl_sq, Real.sqrt_sq (eucl_nonneg y)]
  have h3 := h1.sqrt (by rw [← eucl_sq]; exact pow_ne_zero 2 hr)
  rw [← eucl_sq, Real.sqrt_sq (eucl_nonneg x)] at h3
  rw [e]
  refine h3.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  rw [← e]
  field_simp

/-- **A function `F(r)` of the distance is continuously differentiable in space** if it is so for `r > 0`
and `F(r) - F(0) = O(r²)`, `F'(r) = O(r)` near the origin. The derivative is `(F'(r)/r) x·dx`. -/
theorem hasFDerivAt_radial {F F' : ℝ → ℝ} {C ρ : ℝ} (hρ : 0 < ρ) (hF : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hF' : ContinuousOn F' (Set.Ioi 0)) (h1 : ∀ r, 0 < r → r < ρ → |F r - F 0| ≤ C * r ^ 2)
    (h2 : ∀ r, 0 < r → r < ρ → |F' r| ≤ C * r) :
    Continuous (fun x : Pos 3 => (F' (eucl x) / eucl x) • dotL x) ∧
      ∀ x, HasFDerivAt (fun x : Pos 3 => F (eucl x)) ((F' (eucl x) / eucl x) • dotL x) x := by
  have hnear : ∀ᶠ x : Pos 3 in 𝓝 0, eucl x < ρ := by
    have := continuous_eucl.tendsto 0
    rw [eucl_eq_zero.2 rfl] at this
    exact this.eventually (gt_mem_nhds hρ)
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (h2 (ρ / 2) (by positivity) (by linarith))
    exact nonneg_of_mul_nonneg_left this (by positivity)
  constructor
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, eucl_eq_zero.2 rfl, div_zero, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
      have h3 : Tendsto (fun x : Pos 3 => C * (3 * eucl x)) (𝓝 0) (𝓝 0) := by
        have := ((continuous_eucl.const_mul 3).const_mul C).tendsto (0 : Pos 3)
        simpa [eucl_eq_zero.2 rfl] using this
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [hnear] with y hy
      rcases eq_or_ne y 0 with rfl | hy0
      · simp [eucl_eq_zero.2 rfl]
      · have hp := eucl_pos hy0
        rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hp.le]
        refine mul_le_mul ?_ (norm_dotL_le y) (norm_nonneg _) hC
        rw [div_le_iff₀ hp]
        exact h2 _ hp hy
    · have hp := eucl_pos hx
      refine ContinuousAt.smul (ContinuousAt.div ?_ continuous_eucl.continuousAt hp.ne')
        continuous_dotL.continuousAt
      exact ContinuousAt.comp (hF'.continuousAt (Ioi_mem_nhds hp)) continuous_eucl.continuousAt
  · intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [eucl_eq_zero.2 rfl, div_zero, zero_smul, hasFDerivAt_iff_isLittleO_nhds_zero]
      have h3 : (fun h : Pos 3 => F (eucl (0 + h)) - F (eucl 0) - (0 : Pos 3 →L[ℝ] ℝ) h) =O[𝓝 0]
          fun h : Pos 3 => ‖h‖ ^ 2 := by
        refine Asymptotics.IsBigO.of_bound (4 * C) ?_
        filter_upwards [hnear] with y hy
        rw [zero_add, eucl_eq_zero.2 rfl, _root_.zero_apply, sub_zero, Real.norm_eq_abs,
          Real.norm_of_nonneg (sq_nonneg _)]
        rcases eq_or_ne y 0 with rfl | hy0
        · simp [eucl_eq_zero.2 rfl]
        · refine (h1 _ (eucl_pos hy0) hy).trans ?_
          have h4 := pow_le_pow_left₀ (eucl_nonneg y) (eucl_le_norm y) 2
          nlinarith
      refine h3.trans_isLittleO ?_
      have h4 : (fun h : Pos 3 => ‖h‖ ^ 2) =o[𝓝 0] fun h : Pos 3 => ‖h‖ := by
        have := (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two).comp_tendsto
          (tendsto_norm_zero (E := Pos 3))
        exact this
      exact h4.of_norm_right
    · have hp := eucl_pos hx
      refine ((hF _ hp).comp_hasFDerivAt x (hasFDerivAt_eucl hx)).congr_fderiv ?_
      rw [smul_smul, div_eq_mul_inv]

lemma sum_sq_radial (c : ℝ) (x : Pos 3) :
    ∑ a, ((c / eucl x) • dotL x) (Pi.single a 1) ^ 2 ≤ c ^ 2 := by
  have h1 : ∑ a, ((c / eucl x) • dotL x) (Pi.single a 1) ^ 2 = (c / eucl x) ^ 2 * eucl x ^ 2 := by
    rw [eucl_sq, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, dotL_single, smul_eq_mul, mul_pow]
  rw [h1]
  rcases eq_or_ne (eucl x) 0 with h | h
  · simp [h, sq_nonneg]
  · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h)]

/-! ## B. Flattening the ends of an interval -/

/-- A ramp: zero up to `η`, one between `2η` and `1 - 2η`, zero from `1 - η` on. -/
noncomputable def ramp (η s : ℝ) : ℝ := max 0 (min 1 (min ((s - η) / η) ((1 - η - s) / η)))

lemma continuous_ramp (η : ℝ) : Continuous (ramp η) := by unfold ramp; fun_prop

lemma ramp_nonneg (η s : ℝ) : 0 ≤ ramp η s := le_max_left _ _

lemma ramp_le_one (η s : ℝ) : ramp η s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma ramp_eq_zero_left {η s : ℝ} (hη : 0 < η) (hs : s ≤ η) : ramp η s = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)))

lemma ramp_eq_zero_right {η s : ℝ} (hη : 0 < η) (hs : 1 - η ≤ s) : ramp η s = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)))

lemma ramp_eq_one {η s : ℝ} (hη : 0 < η) (h1 : 2 * η ≤ s) (h2 : s ≤ 1 - 2 * η) : ramp η s = 1 := by
  rw [ramp, min_eq_left, max_eq_right zero_le_one]
  exact le_min ((one_le_div hη).2 (by linarith)) ((one_le_div hη).2 (by linarith))

/-- The area under the ramp. -/
noncomputable def rampArea (η : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, ramp η s

lemma rampArea_ge {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) : 1 - 4 * η ≤ rampArea η := by
  have hi := fun a b => (continuous_ramp η).intervalIntegrable (μ := volume) a b
  have h1 : ∫ s in (2 * η)..(1 - 2 * η), ramp η s = 1 - 4 * η := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp; ring
    · intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact ramp_eq_one hη hs.1 hs.2
  rw [rampArea, ← h1, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (2 * η)) (hi _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (2 * η) (1 - 2 * η)) (hi _ 1)]
  have h2 := intervalIntegral.integral_nonneg (μ := volume) (by linarith : (0 : ℝ) ≤ 2 * η)
    fun s _ => ramp_nonneg η s
  have h3 := intervalIntegral.integral_nonneg (μ := volume) (by linarith : 1 - 2 * η ≤ 1)
    fun s _ => ramp_nonneg η s
  linarith

/-- **The function `T`**: zero up to `η`, one from `1 - η` on, with a slope of at most `1/(1-4η)`. -/
noncomputable def flatten (η s : ℝ) : ℝ := (∫ t in (0 : ℝ)..s, ramp η t) / rampArea η

lemma hasDerivAt_flatten (η s : ℝ) : HasDerivAt (flatten η) (ramp η s / rampArea η) s :=
  ((continuous_ramp η).integral_hasStrictDerivAt 0 s).hasDerivAt.div_const _

section Flatten

variable {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)
include hη hη4

lemma rampArea_pos : 0 < rampArea η := (sub_pos.2 hη4).trans_le (rampArea_ge hη hη4)

lemma slope_flatten_le (s : ℝ) : ramp η s / rampArea η ≤ 1 / (1 - 4 * η) :=
  div_le_div₀ zero_le_one (ramp_le_one η s) (sub_pos.2 hη4) (rampArea_ge hη hη4)

lemma slope_flatten_nonneg (s : ℝ) : 0 ≤ ramp η s / rampArea η :=
  div_nonneg (ramp_nonneg η s) (rampArea_pos hη hη4).le

omit hη4 in
lemma flatten_eq_zero {s : ℝ} (hs : s ≤ η) : flatten η s = 0 := by
  rw [flatten, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero,
    zero_div]
  intro t ht
  refine ramp_eq_zero_left hη ?_
  exact ht.2.trans (max_le hη.le hs)

lemma flatten_eq_one {s : ℝ} (hs : 1 - η ≤ s) : flatten η s = 1 := by
  have hi := fun a b => (continuous_ramp η).intervalIntegrable (μ := volume) a b
  have h1 : ∫ t in s..1, ramp η t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    refine ramp_eq_zero_right hη ?_
    exact (le_min hs (by linarith)).trans ht.1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s 1)
  rw [h1, add_zero] at h2
  rw [flatten, h2]
  exact div_self (rampArea_pos hη hη4).ne'

lemma flatten_mono : Monotone (flatten η) :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_flatten η s).differentiableAt) fun s => by
    rw [(hasDerivAt_flatten η s).deriv]; exact slope_flatten_nonneg hη hη4 s

lemma flatten_nonneg (s : ℝ) : 0 ≤ flatten η s := by
  rcases le_total s η with h | h
  · rw [flatten_eq_zero hη h]
  · rw [← flatten_eq_zero hη le_rfl]; exact flatten_mono hη hη4 h

lemma flatten_le_one (s : ℝ) : flatten η s ≤ 1 := by
  rcases le_total s (1 - η) with h | h
  · rw [← flatten_eq_one hη hη4 le_rfl]; exact flatten_mono hη hη4 h
  · rw [flatten_eq_one hη hη4 h]

lemma abs_flatten_sub_le (s t : ℝ) : |flatten η s - flatten η t| ≤ 1 / (1 - 4 * η) * |s - t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1 / (1 - 4 * η))
    (fun x _ => (hasDerivAt_flatten η x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_of_nonneg (slope_flatten_nonneg hη hη4 x)]; exact slope_flatten_le hη hη4 x)
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa using this

lemma flatten_le {s : ℝ} (hs : 0 ≤ s) : flatten η s ≤ 1 / (1 - 4 * η) * s := by
  have h := abs_flatten_sub_le hη hη4 s 0
  rw [flatten_eq_zero hη hη.le, sub_zero, sub_zero, abs_of_nonneg hs,
    abs_of_nonneg (flatten_nonneg hη hη4 s)] at h
  exact h

end Flatten

/-! ## C. The zero-energy wave of a repulsive pair -/

section Pair

variable (S : ShortRange) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r)
include hU

lemma pR_pos : 0 < S.p 0 S.range := zero_lt_one.trans_le (S.one_le_p hU S.core_le)

lemma p_le {r : ℝ} (hr : S.core ≤ r) : S.p 0 r ≤ S.p 0 S.range := by
  rcases le_total r S.range with h | h
  · exact S.p_mono hU hr h
  · exact (S.u_zero_outside h).2.le

/-- The slope of `ψ₀`. -/
lemma hasDerivAt_pairWave {r : ℝ} (hr : S.core < r) :
    HasDerivAt S.pairWave ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2)) r := by
  have hp := (pR_pos S hU).ne'
  have h0 : r ≠ 0 := (S.core_nonneg.trans_lt hr).ne'
  have h1 := ((S.isRadialWave 0).hasDerivAt r).div ((hasDerivAt_id r).const_mul (S.p 0 S.range))
    (mul_ne_zero hp h0)
  refine h1.congr_deriv ?_
  simp only [id]
  field_simp

lemma pairWave_nonneg {r : ℝ} (hr : S.core < r) : 0 ≤ S.pairWave r :=
  div_nonneg (S.u_pos hU hr).le (mul_nonneg (pR_pos S hU).le (S.core_nonneg.trans hr.le))

lemma u_sub_le {r : ℝ} (hr : S.core ≤ r) : S.u 0 r ≤ (r - S.core) * S.p 0 S.range := by
  have h := (S.isRadialWave 0).eq_add_integral (S.coeff_boundedBy 0) S.core r
  rw [h, S.u_core, zero_add]
  calc ∫ s in S.core..r, S.p 0 s ≤ ∫ _ in S.core..r, S.p 0 S.range :=
        intervalIntegral.integral_mono_on hr
          (((S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs => p_le S hU hs.1
    _ = _ := by simp

/-- Without a core, `u'(r) - 1 = O(r²)` near the other atom. -/
lemma p_sub_one_le (hc : S.core = 0) {r : ℝ} (hr : 0 ≤ r) :
    S.p 0 r - 1 ≤ S.bound * S.p 0 S.range * r ^ 2 := by
  have h1 := (S.isRadialWave 0).slope_sub S.core r
  rw [S.p_core] at h1
  rw [h1, hc]
  have hp := pR_pos S hU
  have hM := S.boundedBy.nonneg
  have h2 : ‖∫ s in (0 : ℝ)..r, S.coeff 0 s * S.u 0 s‖ ≤ S.bound * (r * S.p 0 S.range) * |r - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le hr] at hs
    have hs0 : S.core ≤ s := hc ▸ hs.1.le
    have hu0 : 0 ≤ S.u 0 s := (sub_nonneg.2 hs0).trans (S.le_u hU hs0)
    rw [norm_mul, S.coeff_zero, Real.norm_eq_abs, Real.norm_of_nonneg hu0]
    refine mul_le_mul (S.boundedBy.abs_le s) ((u_sub_le S hU hs0).trans ?_) hu0 hM
    rw [hc, sub_zero]
    exact mul_le_mul_of_nonneg_right hs.2 hp.le
  rw [sub_zero, abs_of_nonneg hr] at h2
  refine (le_abs_self _).trans (h2.trans_eq ?_)
  ring

/-- **The energy of the zero-energy wave** outside any radius beyond the core: at most `a`. -/
lemma integral_pairWave_le {c R : ℝ} (hc : S.core < c) (hcR : c ≤ R) (hR : S.range ≤ R) :
    ∫ r in c..R, (S.U r * S.u 0 r ^ 2 + (S.p 0 r - S.u 0 r / r) ^ 2) ≤
      S.p 0 S.range ^ 2 * S.scatteringLength := by
  have hcu := (S.isRadialWave 0).continuous
  have hcp := (S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)
  have hpos : ∀ r ∈ Set.Icc c R, 0 < r := fun r hr => S.core_nonneg.trans_lt (hc.trans_le hr.1)
  have h1 := (S.isRadialWave 0).integral_mul_slope (S.coeff_boundedBy 0) hcR
    (A := S.u 0) (A' := S.p 0) (fun r _ => (S.isRadialWave 0).hasDerivAt r) hcp.continuousOn
  have hB : ∀ r ∈ Set.uIcc c R, HasDerivAt (fun r => S.u 0 r ^ 2 / r)
      (2 * S.u 0 r * S.p 0 r / r - S.u 0 r ^ 2 / r ^ 2) r := fun r hr => by
    rw [Set.uIcc_of_le hcR] at hr
    have h0 := (hpos r hr).ne'
    refine ((((S.isRadialWave 0).hasDerivAt r).pow 2).div (hasDerivAt_id r) h0).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  have hBc : ContinuousOn (fun r => 2 * S.u 0 r * S.p 0 r / r - S.u 0 r ^ 2 / r ^ 2) (Set.uIcc c R) := by
    rw [Set.uIcc_of_le hcR]
    exact ContinuousOn.sub (ContinuousOn.div ((continuous_const.mul hcu).mul hcp).continuousOn
        continuousOn_id fun r hr => (hpos r hr).ne')
      (ContinuousOn.div (hcu.pow 2).continuousOn (continuous_id.pow 2).continuousOn
        fun r hr => pow_ne_zero 2 (hpos r hr).ne')
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hB hBc.intervalIntegrable
  have i1 : IntervalIntegrable (fun s => S.u 0 s * (S.coeff 0 s * S.u 0 s) + S.p 0 s * S.p 0 s)
      volume c R := by
    refine IntervalIntegrable.add ?_ ((hcp.mul hcp).intervalIntegrable _ _)
    refine ((S.coeff_boundedBy 0).intervalIntegrable_mul (hcu.pow 2) c R).congr fun s _ => ?_
    simp only [Pi.pow_apply]
    ring
  have h3 : ∫ r in c..R, (S.U r * S.u 0 r ^ 2 + (S.p 0 r - S.u 0 r / r) ^ 2) =
      (S.u 0 R * S.p 0 R - S.u 0 c * S.p 0 c) - (S.u 0 R ^ 2 / R - S.u 0 c ^ 2 / c) := by
    rw [← h1, ← h2, ← intervalIntegral.integral_sub i1 hBc.intervalIntegrable]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hcR] at hr
    have h0 := (hpos r hr).ne'
    simp only [S.coeff_zero]
    field_simp
    ring
  have hc0 := hpos c (Set.left_mem_Icc.2 hcR)
  have hR0 := hpos R (Set.right_mem_Icc.2 hcR)
  have h4 : S.u 0 c ^ 2 / c ≤ S.u 0 c * S.p 0 c := by
    rw [div_le_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left (S.u_le_mul_p hU hc.le) (S.u_pos hU hc).le
    nlinarith
  have hp := pR_pos S hU
  have h5 : S.u 0 R * S.p 0 R - S.u 0 R ^ 2 / R ≤ S.p 0 S.range ^ 2 * S.scatteringLength := by
    rw [S.u_zero_eq hp.ne' hR, (S.u_zero_outside hR).2]
    have e : S.p 0 S.range * (R - S.scatteringLength) * S.p 0 S.range -
        (S.p 0 S.range * (R - S.scatteringLength)) ^ 2 / R =
        S.p 0 S.range ^ 2 * S.scatteringLength - S.p 0 S.range ^ 2 * S.scatteringLength ^ 2 / R := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ S.p 0 S.range ^ 2 * S.scatteringLength ^ 2 / R := by positivity
    linarith
  rw [h3]
  linarith

end Pair

/-! ## D. The wave `f = T(ψ₀)` -/

/-- **A wave of two atoms** that is one beyond some distance and zero in the core. -/
noncomputable def pairTrial (S : ShortRange) (η r : ℝ) : ℝ :=
  if r = 0 then (if S.core = 0 then flatten η (1 / S.p 0 S.range) else 0)
  else if r ≤ S.core then 0 else flatten η (S.pairWave r)

/-- Its slope. -/
noncomputable def pairTrialSlope (S : ShortRange) (η r : ℝ) : ℝ :=
  if r ≤ S.core then 0 else ramp η (S.pairWave r) / rampArea η *
    ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2))

/-- Beyond this distance the wave is one. -/
noncomputable def trialRange (S : ShortRange) (η : ℝ) : ℝ := max S.range (S.scatteringLength / η)

section Trial

variable (S : ShortRange) (hU : ∀ r, S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)

lemma pairTrial_of_lt {r : ℝ} (hr : S.core < r) : pairTrial S η r = flatten η (S.pairWave r) := by
  rw [pairTrial, ite_eq_right (S.core_nonneg.trans_lt hr).ne', ite_eq_right hr.not_ge]

lemma pairTrialSlope_of_lt {r : ℝ} (hr : S.core < r) : pairTrialSlope S η r =
    ramp η (S.pairWave r) / rampArea η * ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2)) := by
  rw [pairTrialSlope, ite_eq_right hr.not_ge]

lemma pairTrial_eq_zero {r : ℝ} (h0 : 0 ≤ r) (hr : r < S.core) : pairTrial S η r = 0 := by
  have hc := (h0.trans_lt hr).ne'
  rw [pairTrial]
  split_ifs <;> first | rfl | exact absurd hr.le ‹_›

lemma measurable_pairTrialSlope : Measurable (pairTrialSlope S η) := by
  have hcu := (S.isRadialWave 0).continuous
  have hcp := (S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)
  have hq : Measurable S.pairWave := hcu.measurable.div (measurable_const.mul measurable_id)
  unfold pairTrialSlope
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine (((continuous_ramp η).measurable.comp hq).div_const _).mul ?_
  exact ((continuous_id.mul hcp).sub hcu).measurable.div
    (measurable_const.mul (measurable_id.pow_const 2))

include hη hη4

lemma pairTrial_nonneg (r : ℝ) : 0 ≤ pairTrial S η r := by
  unfold pairTrial
  split_ifs <;> first | exact le_rfl | exact flatten_nonneg hη hη4 _

lemma pairTrial_le_one (r : ℝ) : pairTrial S η r ≤ 1 := by
  unfold pairTrial
  split_ifs <;> first | exact zero_le_one | exact flatten_le_one hη hη4 _

include hU

omit hη hη4 in
lemma scatteringLength_nonneg : 0 ≤ S.scatteringLength :=
  S.core_nonneg.trans (S.core_le_scatteringLength hU)

omit hη4 in
lemma pairWave_ge {r : ℝ} (hr : trialRange S η < r) : 1 - η ≤ S.pairWave r := by
  have h1 : S.range < r := (le_max_left _ _).trans_lt hr
  have h2 : S.scatteringLength / η < r := (le_max_right _ _).trans_lt hr
  have h0 : 0 < r := (S.core_nonneg.trans S.core_le).trans_lt h1
  rw [S.pairWave_eq (pR_pos S hU).ne' h1.le h0.ne']
  have : S.scatteringLength / r ≤ η := by
    rw [div_le_iff₀ h0]
    rw [div_lt_iff₀ hη] at h2
    linarith
  linarith

lemma pairTrial_eq_one {r : ℝ} (hr : trialRange S η < r) : pairTrial S η r = 1 := by
  have h1 : S.core < r := S.core_le.trans_lt ((le_max_left _ _).trans_lt hr)
  rw [pairTrial_of_lt S h1, flatten_eq_one hη hη4 (pairWave_ge S hU hη hr)]

omit hη4 in
lemma pairTrialSlope_eq_zero {r : ℝ} (hr : trialRange S η < r) : pairTrialSlope S η r = 0 := by
  have h1 : S.core < r := S.core_le.trans_lt ((le_max_left _ _).trans_lt hr)
  rw [pairTrialSlope_of_lt S h1, ramp_eq_zero_right hη (pairWave_ge S hU hη hr), zero_div, zero_mul]

/-- Near a hard core the wave is zero. -/
lemma pairWave_le_near {r : ℝ} (hr : S.core < r) (hr2 : r < S.core * (1 + η)) : S.pairWave r ≤ η := by
  have hp := pR_pos S hU
  have h0 : 0 < r := S.core_nonneg.trans_lt hr
  rw [ShortRange.pairWave, div_le_iff₀ (mul_pos hp h0)]
  refine (u_sub_le S hU hr.le).trans ?_
  have : r - S.core ≤ η * r := by nlinarith
  nlinarith

lemma hasDerivAt_pairTrial {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pairTrial S η) (pairTrialSlope S η r) r := by
  rcases le_or_gt r S.core with h | h
  · have hc : 0 < S.core := hr.trans_le h
    rw [pairTrialSlope, ite_eq_left h]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr (h.trans_lt (by nlinarith : S.core < S.core * (1 + η)))] with s hs
    rcases le_or_gt s S.core with h1 | h1
    · rw [pairTrial, ite_eq_right hs.1.ne', ite_eq_left h1]
    · rw [pairTrial_of_lt S h1, flatten_eq_zero hη (pairWave_le_near S hU hη hη4 h1 hs.2)]
  · rw [pairTrialSlope_of_lt S h]
    refine ((hasDerivAt_flatten η _).comp r (hasDerivAt_pairWave S hU h)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs using pairTrial_of_lt S hs

lemma continuousOn_pairTrialSlope : ContinuousOn (pairTrialSlope S η) (Set.Ioi 0) := by
  intro r hr
  have hr : (0 : ℝ) < r := hr
  refine ContinuousAt.continuousWithinAt ?_
  rcases le_or_gt r S.core with h | h
  · have hc : 0 < S.core := hr.trans_le h
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioo_mem_nhds hr (h.trans_lt (by nlinarith : S.core < S.core * (1 + η)))] with s hs
    rcases le_or_gt s S.core with h1 | h1
    · rw [pairTrialSlope, ite_eq_left h1]
    · rw [pairTrialSlope_of_lt S h1, ramp_eq_zero_left hη (pairWave_le_near S hU hη hη4 h1 hs.2),
        zero_div, zero_mul]
  · have hcu := (S.isRadialWave 0).continuous
    have hcp := (S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)
    have hp := (pR_pos S hU).ne'
    have h1 : ContinuousAt (fun r => ramp η (S.pairWave r) / rampArea η *
        ((r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2))) r := by
      refine ContinuousAt.mul (ContinuousAt.div_const ?_ _) (ContinuousAt.div
        ((continuous_id.mul hcp).sub hcu).continuousAt (continuous_const.mul (continuous_id.pow 2)).continuousAt
        (mul_ne_zero hp (pow_ne_zero 2 hr.ne')))
      exact (continuous_ramp η).continuousAt.comp (hasDerivAt_pairWave S hU h).continuousAt
    refine h1.congr ?_
    filter_upwards [lt_mem_nhds h] with s hs using (pairTrialSlope_of_lt S hs).symm

lemma pairTrial_near {r : ℝ} (hr : 0 < r) (hc : S.core = 0) :
    |pairTrial S η r - pairTrial S η 0| ≤ 1 / (1 - 4 * η) * S.bound * r ^ 2 ∧
      |pairTrialSlope S η r| ≤ 1 / (1 - 4 * η) * S.bound * r := by
  have hcr : S.core < r := hc ▸ hr
  have hp := pR_pos S hU
  have hA : 0 ≤ 1 / (1 - 4 * η) := by have := sub_pos.2 hη4; positivity
  have h1 := p_sub_one_le S hU hc hr.le
  have h2 := S.le_u hU hcr.le
  have h3 := S.u_le_mul_p hU hcr.le
  rw [hc, sub_zero] at h2
  constructor
  · rw [pairTrial_of_lt S hcr, pairTrial, ite_eq_left rfl, ite_eq_left hc]
    refine (abs_flatten_sub_le hη hη4 _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have e : S.pairWave r - 1 / S.p 0 S.range = (S.u 0 r - r) / (S.p 0 S.range * r) := by
      rw [ShortRange.pairWave]
      field_simp
    rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 h2) (by positivity)), div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h1 hr.le
    nlinarith
  · rw [pairTrialSlope_of_lt S hcr, abs_mul, abs_of_nonneg (slope_flatten_nonneg hη hη4 _), mul_assoc]
    refine mul_le_mul (slope_flatten_le hη hη4 _) ?_ (abs_nonneg _) hA
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 h3) (by positivity)), div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_left h1 hr.le
    nlinarith

/-- The wave is continuously differentiable in space. -/
theorem hasFDerivAt_pairTrial :
    Continuous (fun x : Pos 3 => (pairTrialSlope S η (eucl x) / eucl x) • dotL x) ∧
      ∀ x, HasFDerivAt (fun x : Pos 3 => pairTrial S η (eucl x))
        ((pairTrialSlope S η (eucl x) / eucl x) • dotL x) x := by
  rcases S.core_nonneg.eq_or_lt with hc | hc
  · exact hasFDerivAt_radial (C := 1 / (1 - 4 * η) * S.bound) one_pos
      (fun r hr => hasDerivAt_pairTrial S hU hη hη4 hr) (continuousOn_pairTrialSlope S hU hη hη4)
      (fun r hr _ => (pairTrial_near S hU hη hη4 hr hc.symm).1)
      (fun r hr _ => (pairTrial_near S hU hη hη4 hr hc.symm).2)
  · refine hasFDerivAt_radial (C := 0) hc
      (fun r hr => hasDerivAt_pairTrial S hU hη hη4 hr) (continuousOn_pairTrialSlope S hU hη hη4)
      (fun r hr h => ?_) fun r hr h => ?_
    · rw [pairTrial_eq_zero S hr.le h, pairTrial_eq_zero S le_rfl hc]; simp
    · rw [pairTrialSlope, ite_eq_left h.le]; simp

theorem contDiff_pairTrial : ContDiff ℝ 1 fun x : Pos 3 => pairTrial S η (eucl x) := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_pairTrial S hU hη hη4
  exact contDiff_one_iff_hasFDerivAt.2 ⟨_, h1, h2⟩

omit hη hη4 in
/-- The energy density of the wave, `|f'|² + U f²`. -/
lemma pairDensity_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2 := by
  rcases lt_or_ge r S.core with h | h
  · rw [pairTrial_eq_zero S hr h]; simp [sq_nonneg]
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (hU r h) (sq_nonneg _))

/-- **The energy of the wave**, first along the distance: `∫ r² (|f'|² + U f²) dr ≤ a/(1-4η)²`. -/
theorem lintegral_radial_pairTrial_le :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal
        (r ^ 2 * (pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2)) ≤
      ENNReal.ofReal ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) := by
  set A := 1 / (1 - 4 * η) with hA
  have hA0 : 0 ≤ A := by have := sub_pos.2 hη4; positivity
  have hp := pR_pos S hU
  set R := trialRange S η + 1 with hR
  have hRt : S.range ≤ trialRange S η := le_max_left _ _
  have hRr : S.range ≤ R := by linarith
  have hcR : S.core < R := by linarith [S.core_le]
  set G : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal
    (r ^ 2 * (pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2)) with hG
  -- only distances between the core and `R` count
  have h1 : ∀ r ∈ Set.Ioi (0 : ℝ), G r ≤ (Set.Ioc S.core R).indicator G r := fun r hr => by
    have hr0 : (0 : ℝ) < r := hr
    by_cases h : r ∈ Set.Ioc S.core R
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, hG]
      simp only
      rcases le_or_gt r S.core with h2 | h2
      · rw [pairTrialSlope, ite_eq_left h2, pairTrial, ite_eq_right hr0.ne', ite_eq_left h2]; simp
      · have h3 : R < r := lt_of_not_ge fun h3 => h ⟨h2, h3⟩
        rw [pairTrialSlope_eq_zero S hU hη (by linarith), S.eq_zero r (by linarith)]; simp
  refine (setLIntegral_mono' measurableSet_Ioi h1).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator measurableSet_Ioc]
  -- approach the core from outside
  have h2 : Set.Ioc S.core R = ⋃ n : ℕ, Set.Ioc (S.core + 1 / ((n : ℝ) + 1)) R := by
    ext r
    simp only [Set.mem_Ioc, Set.mem_iUnion]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3)
      exact ⟨n, by linarith, h4⟩
    · rintro ⟨n, h3, h4⟩
      exact ⟨lt_trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)]) h3, h4⟩
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Set.Ioc (S.core + 1 / ((n : ℝ) + 1)) R := by
    refine (monotone_nat_of_le_succ fun n => ?_).directed_le
    refine Set.Ioc_subset_Ioc_left (add_le_add_right ?_ _)
    exact Nat.one_div_le_one_div (Nat.le_succ n)
  rw [h2, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun n => ?_
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  set c := S.core + 1 / ((n : ℝ) + 1) with hc
  have hcc : S.core < c := by linarith
  rcases le_or_gt c R with hle | hlt
  swap
  · rw [Set.Ioc_eq_empty (not_lt.2 hlt.le)]; simp
  have hcu := (S.isRadialWave 0).continuous
  have hcp := (S.isRadialWave 0).continuous_slope (S.coeff_boundedBy 0)
  set K : ℝ → ℝ := fun r => (A / S.p 0 S.range) ^ 2 *
    (S.U r * S.u 0 r ^ 2 + (S.p 0 r - S.u 0 r / r) ^ 2) with hK
  have hKi : IntervalIntegrable K volume c R := by
    refine IntervalIntegrable.const_mul (IntervalIntegrable.add
      (S.boundedBy.intervalIntegrable_mul (hcu.pow 2) c R) ?_) _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    refine (hcp.continuousOn.sub (hcu.continuousOn.div continuousOn_id fun r hr => ?_)).pow 2
    exact (S.core_nonneg.trans_lt (hcc.trans_le hr.1)).ne'
  have hK0 : ∀ r ∈ Set.Ioc c R, 0 ≤ K r := fun r hr => by
    have : S.core ≤ r := hcc.le.trans hr.1.le
    exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (hU r this) (sq_nonneg _)) (sq_nonneg _))
  calc ∫⁻ r in Set.Ioc c R, G r ≤ ∫⁻ r in Set.Ioc c R, ENNReal.ofReal (K r) := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_
        have hr1 : S.core < r := hcc.trans hr.1
        have hr0 : 0 < r := S.core_nonneg.trans_lt hr1
        have hq := pairWave_nonneg S hU hr1
        have h5 : pairTrialSlope S η r ^ 2 ≤ A ^ 2 * ((S.p 0 r - S.u 0 r / r) / (S.p 0 S.range * r)) ^ 2 := by
          rw [pairTrialSlope_of_lt S hr1, mul_pow]
          have e : (r * S.p 0 r - S.u 0 r) / (S.p 0 S.range * r ^ 2) =
              (S.p 0 r - S.u 0 r / r) / (S.p 0 S.range * r) := by field_simp
          rw [e]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (slope_flatten_nonneg hη hη4 _)
            (slope_flatten_le hη hη4 _) 2) (sq_nonneg _)
        have h6 : pairTrial S η r ^ 2 ≤ A ^ 2 * (S.u 0 r / (S.p 0 S.range * r)) ^ 2 := by
          rw [pairTrial_of_lt S hr1, ← mul_pow]
          exact pow_le_pow_left₀ (flatten_nonneg hη hη4 _) (flatten_le hη hη4 hq) 2
        have h7 := mul_le_mul_of_nonneg_left h6 (hU r hr1.le)
        calc r ^ 2 * (pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2)
            ≤ r ^ 2 * (A ^ 2 * ((S.p 0 r - S.u 0 r / r) / (S.p 0 S.range * r)) ^ 2 +
              S.U r * (A ^ 2 * (S.u 0 r / (S.p 0 S.range * r)) ^ 2)) :=
              mul_le_mul_of_nonneg_left (add_le_add h5 h7) (sq_nonneg r)
          _ = K r := by
              simp only [hK]
              field_simp
              ring
    _ = ENNReal.ofReal (∫ r in c..R, K r) := by
        rw [intervalIntegral.integral_of_le hle, ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hKi)
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hK0))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [intervalIntegral.integral_const_mul]
        refine (mul_le_mul_of_nonneg_left (integral_pairWave_le S hU hcc hle hRr) (sq_nonneg _)).trans_eq ?_
        field_simp

lemma measurable_pairTrial : Measurable fun x : Pos 3 => pairTrial S η (eucl x) :=
  (contDiff_pairTrial S hU hη hη4).continuous.measurable

/-- **The energy of the wave in space**: `∫ (|∇f|² + U f²) d³x ≤ 4πa/(1-4η)²`. -/
theorem lintegral_pairTrial_le :
    ∫⁻ x : Pos 3, ENNReal.ofReal
        (pairTrialSlope S η (eucl x) ^ 2 + S.U (eucl x) * pairTrial S η (eucl x) ^ 2) ≤
      ENNReal.ofReal (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)) := by
  have hm : Measurable fun r => pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2 := by
    have h1 : Measurable (pairTrial S η) := by
      have hq : Measurable S.pairWave := (S.isRadialWave 0).continuous.measurable.div
        (measurable_const.mul measurable_id)
      have hf : Continuous (flatten η) := continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_flatten η s).continuousAt
      unfold pairTrial
      exact Measurable.ite (measurableSet_singleton 0) measurable_const
        (Measurable.ite measurableSet_Iic measurable_const (hf.measurable.comp hq))
    exact ((measurable_pairTrialSlope S).pow_const 2).add (S.boundedBy.meas.mul (h1.pow_const 2))
  rw [lintegral_eucl hm, ENNReal.ofReal_mul (p := 4 * Real.pi) (by positivity)]
  exact mul_le_mul_right (lintegral_radial_pairTrial_le S hU hη hη4) _

/-- The slope has a finite integral over space. -/
theorem lintegral_slope_le :
    ∫⁻ x : Pos 3, ENNReal.ofReal |pairTrialSlope S η (eucl x)| ≤
      ENNReal.ofReal (4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 +
        4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)) := by
  have hR0 : 0 ≤ trialRange S η + 1 := by
    have := (S.core_nonneg.trans S.core_le).trans (le_max_left S.range (S.scatteringLength / η))
    unfold trialRange
    linarith
  have ha := scatteringLength_nonneg S hU
  have hBm : MeasurableSet {x : Pos 3 | eucl (0 - x) < trialRange S η + 1} :=
    (isOpen_lt (continuous_eucl.comp (by fun_prop)) continuous_const).measurableSet
  calc ∫⁻ x : Pos 3, ENNReal.ofReal |pairTrialSlope S η (eucl x)|
      ≤ ∫⁻ x : Pos 3, ({x : Pos 3 | eucl (0 - x) < trialRange S η + 1}.indicator 1 x + ENNReal.ofReal
          (pairTrialSlope S η (eucl x) ^ 2 + S.U (eucl x) * pairTrial S η (eucl x) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        have hd := pairDensity_nonneg S hU (η := η) (eucl_nonneg x)
        by_cases h : eucl (0 - x) < trialRange S η + 1
        · rw [Set.indicator_of_mem (by exact h), Pi.one_apply, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one hd]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 0 ≤ S.U (eucl x) * pairTrial S η (eucl x) ^ 2 := by
            rcases lt_or_ge (eucl x) S.core with h | h
            · rw [pairTrial_eq_zero S (eucl_nonneg x) h]; simp
            · exact mul_nonneg (hU _ h) (sq_nonneg _)
          have h2 := sq_nonneg (|pairTrialSlope S η (eucl x)| - 1)
          have h3 := sq_abs (pairTrialSlope S η (eucl x))
          nlinarith [abs_nonneg (pairTrialSlope S η (eucl x))]
        · rw [zero_sub, eucl_neg] at h
          rw [pairTrialSlope_eq_zero S hU hη (by linarith), abs_zero, ENNReal.ofReal_zero]
          exact zero_le
    _ = volume {x : Pos 3 | eucl (0 - x) < trialRange S η + 1} + ∫⁻ x : Pos 3, ENNReal.ofReal
          (pairTrialSlope S η (eucl x) ^ 2 + S.U (eucl x) * pairTrial S η (eucl x) ^ 2) := by
        rw [lintegral_add_left (measurable_one.indicator hBm), lintegral_indicator_one hBm]
    _ ≤ _ := by
        rw [volume_eucl_lt hR0, ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
        exact lintegral_pairTrial_le S hU hη hη4

end Trial

end PhyslibColdAtoms.DiluteGas
