/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# What a collision adds to a wave, to all orders in the interaction

## Overview

A wave starts as `φ` and moves freely by the unitary maps `U t`. An interaction `V` is switched on.
In the interaction picture, with the free motion taken out, the wave `c t` obeys

`iħ ċ = U(t)⁻¹ V U(t) c`, `c 0 = φ`,

and `c t - φ` is the **scattered wave**. Nothing here depends on the space: `φ` can be any wave
packet, and the number of modes is not limited.

## Key results

* `exists_isWave`, `IsWave.unique` : for a bounded `V` the wave exists at all times and is unique.
* `IsWave.norm_eq` : its norm does not change.
* `IsWave.norm_sub_le` : **the scattered wave is at most what the interaction does to the free
  wave**, `‖c t - φ‖ ≤ (1/ħ)∫₀ᵗ ‖V U(s) φ‖ ds`. This holds to all orders, however strong `V` is.
* `IsWave.norm_symmetry_sub_le` : if a map `R`, like a rotation, commutes with the free motion and
  the interaction, the scattered wave is symmetric under `R` up to
  `(1/ħ)∫₀ᵗ ‖V U(s)(Rφ - φ)‖ ds`. So only that part of the free wave counts that is not symmetric
  itself **and** meets the interaction.
* `IsWave.symmetry_eq` : if the interaction does not see `R` at all (`V R = V`), as a contact term
  does not see a rotation, **the scattered wave is exactly symmetric**, whatever the packet was.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ## A. A bound for the norm of a solution -/

/-- If `Re⟨f, f'⟩ ≤ g‖f‖`, the norm of `f` grows by at most `∫g`. -/
theorem norm_le_integral_of_inner_le {f f' : ℝ → E} {g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t) (h0 : f 0 = 0)
    (h : ∀ t, RCLike.re ⟪f t, f' t⟫_ℂ ≤ g t * ‖f t‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ ≤ ∫ s in (0 : ℝ)..t, g s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a smooth substitute for the norm
  set N : ℝ → ℝ := fun s => Real.sqrt (‖f s‖ ^ 2 + ε ^ 2) with hN
  have hpos : ∀ s, 0 < ‖f s‖ ^ 2 + ε ^ 2 := fun s => by positivity
  have hNpos : ∀ s, 0 < N s := fun s => Real.sqrt_pos.2 (hpos s)
  have hle : ∀ s, ‖f s‖ ≤ N s := fun s => Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have d1 : ∀ s, HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * RCLike.re ⟪f s, f' s⟫_ℂ) s := fun s => by
    have h1 := (hf s).inner ℂ (hf s)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
    have e : (fun s => ‖f s‖ ^ 2) = fun s => Complex.reCLM ⟪f s, f s⟫_ℂ := by
      funext s
      rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [e]
    refine h2.congr_deriv ?_
    rw [map_add, Complex.reCLM_apply, Complex.reCLM_apply, ← RCLike.re_eq_complex_re,
      inner_re_symm (f' s) (f s)]
    ring
  have d2 : ∀ s, HasDerivAt N (RCLike.re ⟪f s, f' s⟫_ℂ / N s) s := fun s => by
    refine (((d1 s).add_const (ε ^ 2)).sqrt (hpos s).ne').congr_deriv ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
  have d3 : ∀ s, HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, g x) (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have d4 : ∀ s, HasDerivAt (fun s => (∫ x in (0 : ℝ)..s, g x) - N s)
      (g s - RCLike.re ⟪f s, f' s⟫_ℂ / N s) s := fun s => (d3 s).sub (d2 s)
  have mono : Monotone fun s => (∫ x in (0 : ℝ)..s, g x) - N s :=
    monotone_of_deriv_nonneg (fun s => (d4 s).differentiableAt) fun s => by
      rw [(d4 s).deriv, sub_nonneg, div_le_iff₀ (hNpos s)]
      exact (h s).trans (mul_le_mul_of_nonneg_left (hle s) (hg0 s))
  have h1 := mono ht
  simp only [intervalIntegral.integral_same, hN, h0, norm_zero] at h1
  rw [show (0 : ℝ) ^ 2 + ε ^ 2 = ε ^ 2 by ring, Real.sqrt_sq hε.le] at h1
  have h2 := hle t
  simp only [hN] at h2
  linarith

/-! ## B. The wave -/

/-- The wave `c`, with the free motion `U` taken out, that starts as `φ` and feels the interaction
`V`. -/
structure IsWave (ħ : ℝ) (U : ℝ → E ≃ₗᵢ[ℂ] E) (V : E →L[ℂ] E) (φ : E) (c : ℝ → E) : Prop where
  start : c 0 = φ
  hasDerivAt : ∀ t, HasDerivAt c (-(Complex.I / ħ) • (U t).symm (V (U t (c t)))) t

variable {ħ : ℝ} {U : ℝ → E ≃ₗᵢ[ℂ] E} {V : E →L[ℂ] E} {φ φ' : E} {c c' : ℝ → E}

namespace IsWave

lemma sub (h : IsWave ħ U V φ c) (h' : IsWave ħ U V φ' c') :
    IsWave ħ U V (φ - φ') (fun t => c t - c' t) where
  start := by simp only [h.start, h'.start]
  hasDerivAt t := ((h.hasDerivAt t).sub (h'.hasDerivAt t)).congr_deriv (by
    simp only [map_sub, smul_sub])

/-- A map that commutes with the free motion and the interaction takes waves to waves. -/
lemma map (h : IsWave ħ U V φ c) (R : E →L[ℂ] E) (hU : ∀ t x, R ((U t).symm x) = (U t).symm (R x))
    (hU' : ∀ t x, R (U t x) = U t (R x)) (hV : ∀ x, R (V x) = V (R x)) :
    IsWave ħ U V (R φ) (fun t => R (c t)) where
  start := by simp only [h.start]
  hasDerivAt t := ((R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt t)).congr_deriv (by
      rw [ContinuousLinearMap.coe_restrictScalars', map_smul, hU, hV, hU'])

/-- The interaction alone does not change the norm: `Re⟨x, -(i/ħ)Ax⟩ = 0`. -/
lemma re_inner_self (hV : (V : E →ₗ[ℂ] E).IsSymmetric) (ħ : ℝ) (W : E ≃ₗᵢ[ℂ] E) (x : E) :
    RCLike.re ⟪x, -(Complex.I / ħ) • W.symm (V (W x))⟫_ℂ = 0 := by
  have h1 : ⟪x, W.symm (V (W x))⟫_ℂ = ⟪W x, V (W x)⟫_ℂ := by
    rw [← W.inner_map_map x, W.apply_symm_apply]
  have h2 : (⟪W x, V (W x)⟫_ℂ).im = 0 := by
    have := hV.im_inner_self_apply (W x)
    simpa using this
  rw [inner_smul_right, h1, RCLike.re_eq_complex_re]
  rw [show -(Complex.I / (ħ : ℂ)) = ((-(1 / ħ) : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_assoc,
    Complex.re_ofReal_mul]
  simp [h2]

/-- **The norm does not change.** -/
theorem norm_eq (h : IsWave ħ U V φ c) (hV : (V : E →ₗ[ℂ] E).IsSymmetric) (t : ℝ) :
    ‖c t‖ = ‖φ‖ := by
  have d1 : ∀ s, HasDerivAt (fun s => ‖c s‖ ^ 2) 0 s := fun s => by
    have h1 := (h.hasDerivAt s).inner ℂ (h.hasDerivAt s)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1
    have e : (fun s => ‖c s‖ ^ 2) = fun s => Complex.reCLM ⟪c s, c s⟫_ℂ := by
      funext s
      rw [Complex.reCLM_apply, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [e]
    refine h2.congr_deriv ?_
    have h3 := re_inner_self hV ħ (U s) (c s)
    rw [map_add, Complex.reCLM_apply, Complex.reCLM_apply, ← RCLike.re_eq_complex_re,
      inner_re_symm _ (c s), h3, add_zero]
  have h1 := is_const_of_deriv_eq_zero (fun s => (d1 s).differentiableAt) (fun s => (d1 s).deriv) t 0
  simp only [h.start] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- **There is only one wave** for each start. -/
theorem unique (h : IsWave ħ U V φ c) (h' : IsWave ħ U V φ c')
    (hV : (V : E →ₗ[ℂ] E).IsSymmetric) : c = c' := by
  funext t
  have := (h.sub h').norm_eq hV t
  rw [sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

/-- **The scattered wave is at most what the interaction does to the free wave**, to all orders:
`‖c t - φ‖ ≤ (1/ħ)∫₀ᵗ ‖V U(s)φ‖ ds`. -/
theorem norm_sub_le (h : IsWave ħ U V φ c) (hV : (V : E →ₗ[ℂ] E).IsSymmetric) (hħ : 0 < ħ)
    (hU : ∀ x, Continuous fun t => U t x) {t : ℝ} (ht : 0 ≤ t) :
    ‖c t - φ‖ ≤ (∫ s in (0 : ℝ)..t, ‖V (U s φ)‖) / ħ := by
  rw [← intervalIntegral.integral_div]
  refine norm_le_integral_of_inner_le (f := fun t => c t - φ)
    (f' := fun t => -(Complex.I / ħ) • (U t).symm (V (U t (c t))))
    (fun s => (h.hasDerivAt s).sub_const φ) (((V.continuous.comp (hU φ)).norm).div_const ħ)
    (fun s => by positivity) (by simp only [h.start, sub_self]) (fun s => ?_) ht
  have e : -(Complex.I / (ħ : ℂ)) • (U s).symm (V (U s (c s))) =
      -(Complex.I / (ħ : ℂ)) • (U s).symm (V (U s (c s - φ))) +
        -(Complex.I / (ħ : ℂ)) • (U s).symm (V (U s φ)) := by
    rw [← smul_add, ← map_add, ← map_add, ← map_add, sub_add_cancel]
  rw [e, inner_add_right, map_add, re_inner_self hV, zero_add]
  refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
  rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hħ.le,
    LinearIsometryEquiv.norm_map]
  simp only [Function.comp_apply]
  ring

/-- **A symmetry of the interaction makes the scattered wave symmetric**, up to what the interaction
does to the part of the free wave that is not symmetric. -/
theorem norm_symmetry_sub_le (h : IsWave ħ U V φ c) (hV : (V : E →ₗ[ℂ] E).IsSymmetric)
    (hħ : 0 < ħ) (hU : ∀ x, Continuous fun t => U t x) (R : E →L[ℂ] E)
    (hR : ∀ t x, R (U t x) = U t (R x)) (hRV : ∀ x, R (V x) = V (R x)) {t : ℝ} (ht : 0 ≤ t) :
    ‖R (c t - φ) - (c t - φ)‖ ≤ (∫ s in (0 : ℝ)..t, ‖V (U s (R φ - φ))‖) / ħ := by
  have hR' : ∀ t x, R ((U t).symm x) = (U t).symm (R x) := fun t x => by
    rw [LinearIsometryEquiv.eq_symm_apply, ← hR, LinearIsometryEquiv.apply_symm_apply]
  have h1 := ((h.map R hR' hR hRV).sub h).norm_sub_le hV hħ hU ht
  refine le_trans (le_of_eq ?_) h1
  congr 1
  rw [map_sub]
  abel

/-- **If the interaction does not see `R`, the scattered wave is exactly symmetric under `R`**, for
every wave packet and to all orders. -/
theorem symmetry_eq (h : IsWave ħ U V φ c) (hV : (V : E →ₗ[ℂ] E).IsSymmetric) (hħ : 0 < ħ)
    (hU : ∀ x, Continuous fun t => U t x) (R : E →L[ℂ] E)
    (hR : ∀ t x, R (U t x) = U t (R x)) (hRV : ∀ x, R (V x) = V x) (hVR : ∀ x, V (R x) = V x)
    {t : ℝ} (ht : 0 ≤ t) : R (c t - φ) = c t - φ := by
  have h1 := h.norm_symmetry_sub_le hV hħ hU R hR (fun x => by rw [hRV, hVR]) ht
  have h2 : ∀ s, V (U s (R φ - φ)) = 0 := fun s => by
    rw [map_sub, ← hR, map_sub, hVR, sub_self]
  simp only [h2, norm_zero, intervalIntegral.integral_zero, zero_div] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

end IsWave

/-! ## C. The wave exists -/

section Existence

variable [CompleteSpace E]

/-- The terms of the series in powers of the interaction. -/
noncomputable def orderTerm (A : ℝ → E →L[ℂ] E) (φ : E) : ℕ → ℝ → E
  | 0 => fun _ => φ
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, A s (orderTerm A φ n s)

variable {A : ℝ → E →L[ℂ] E} {K : ℝ}

omit [CompleteSpace E] in
/-- A family of bounded maps that is continuous on each vector is continuous along continuous
paths. -/
lemma continuous_apply_path (hA : ∀ x, Continuous fun t => A t x) (hK : ∀ t x, ‖A t x‖ ≤ K * ‖x‖)
    {f : ℝ → E} (hf : Continuous f) : Continuous fun t => A t (f t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : Tendsto (fun s => A s (f s - f t)) (𝓝 t) (𝓝 0) := by
    refine squeeze_zero_norm (fun s => hK s _) ?_
    have : Tendsto (fun s => K * ‖f s - f t‖) (𝓝 t) (𝓝 (K * ‖f t - f t‖)) :=
      ((hf.sub continuous_const).norm.const_mul K).tendsto t
    simpa using this
  have h2 := h1.add ((hA (f t)).tendsto t)
  rw [zero_add] at h2
  refine h2.congr fun s => ?_
  rw [map_sub, sub_add_cancel]

omit [CompleteSpace E] in
lemma continuous_orderTerm (hA : ∀ x, Continuous fun t => A t x)
    (hK : ∀ t x, ‖A t x‖ ≤ K * ‖x‖) (φ : E) : ∀ n, Continuous (orderTerm A φ n)
  | 0 => continuous_const
  | n + 1 => intervalIntegral.continuous_primitive (fun _ _ =>
      (continuous_apply_path hA hK (continuous_orderTerm hA hK φ n)).intervalIntegrable _ _) 0

lemma hasDerivAt_orderTerm (hA : ∀ x, Continuous fun t => A t x)
    (hK : ∀ t x, ‖A t x‖ ≤ K * ‖x‖) (φ : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (orderTerm A φ (n + 1)) (A t (orderTerm A φ n t)) t := by
  have hc := continuous_apply_path hA hK (continuous_orderTerm hA hK φ n)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

omit [CompleteSpace E] in
lemma norm_orderTerm_le (hK0 : 0 ≤ K) (hK : ∀ t x, ‖A t x‖ ≤ K * ‖x‖) (φ : E) :
    ∀ n t, ‖orderTerm A φ n t‖ ≤ ‖φ‖ * ((K * |t|) ^ n / n.factorial)
  | 0, t => by simp [orderTerm]
  | n + 1, t => by
    have ih := norm_orderTerm_le hK0 hK φ n
    have h1 : ∀ s, ‖A s (orderTerm A φ n s)‖ ≤ ‖φ‖ * K ^ (n + 1) / n.factorial * |s| ^ n :=
      fun s => (hK s _).trans ((mul_le_mul_of_nonneg_left (ih s) hK0).trans (le_of_eq (by
        rw [mul_pow]; ring)))
    have h2 : ‖∫ s in (0 : ℝ)..t, A s (orderTerm A φ n s)‖ ≤
        |∫ s in (0 : ℝ)..t, ‖φ‖ * K ^ (n + 1) / n.factorial * |s| ^ n| :=
      intervalIntegral.norm_integral_le_abs_of_norm_le (ae_of_all _ fun s => h1 s)
        ((by fun_prop : Continuous fun s : ℝ =>
          ‖φ‖ * K ^ (n + 1) / n.factorial * |s| ^ n).intervalIntegrable _ _)
    refine h2.trans (le_of_eq ?_)
    have h3 : |∫ s in (0 : ℝ)..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1) := by
      rcases le_total 0 t with ht | ht
      · rw [intervalIntegral.integral_congr (g := fun s => s ^ n) fun s hs => by
          rw [uIcc_of_le ht] at hs
          simp only [abs_of_nonneg hs.1], integral_pow]
        simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
          sub_zero]
        rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
      · rw [intervalIntegral.integral_symm, abs_neg,
          intervalIntegral.integral_congr (g := fun s => (-s) ^ n) fun s hs => by
          rw [uIcc_of_le ht] at hs
          simp only [abs_of_nonpos hs.2]]
        rw [intervalIntegral.integral_comp_neg (fun s => s ^ n), integral_pow]
        simp only [neg_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
          zero_pow, sub_zero]
        rw [abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    rw [intervalIntegral.integral_const_mul, abs_mul, h3,
      abs_of_nonneg (by positivity : 0 ≤ ‖φ‖ * K ^ (n + 1) / n.factorial), Nat.factorial_succ,
      mul_pow]
    push_cast
    field_simp

/-- A linear equation `ċ = A(t)c` with bounded maps that are continuous on each vector has a
solution at all times. -/
theorem exists_linear_solution (hA : ∀ x, Continuous fun t => A t x) (hK0 : 0 ≤ K)
    (hK : ∀ t x, ‖A t x‖ ≤ K * ‖x‖) (φ : E) :
    ∃ c : ℝ → E, c 0 = φ ∧ ∀ t, HasDerivAt c (A t (c t)) t := by
  have hsum : ∀ t, Summable fun n => orderTerm A φ n t := fun t =>
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (K * |t|)).mul_left ‖φ‖)
      fun n => norm_orderTerm_le hK0 hK φ n t
  refine ⟨fun t => ∑' n, orderTerm A φ n t, ?_, fun t => ?_⟩
  · change ∑' n, orderTerm A φ n 0 = φ
    rw [tsum_eq_single 0 fun n hn => ?_]
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact intervalIntegral.integral_same
  · -- all orders but the zeroth, term by term
    set T := |t| + 1 with hT
    have hT0 : 0 < T := by positivity
    have b1 : Summable fun n : ℕ => K * (‖φ‖ * ((K * T) ^ n / n.factorial)) :=
      ((Real.summable_pow_div_factorial (K * T)).mul_left ‖φ‖).mul_left K
    have b2 : ∀ (n : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) T →
        ‖A s (orderTerm A φ n s)‖ ≤ K * (‖φ‖ * ((K * T) ^ n / n.factorial)) := fun n s hs => by
      have hs' : |s| ≤ T := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs; exact hs.le
      refine (hK s _).trans (mul_le_mul_of_nonneg_left ((norm_orderTerm_le hK0 hK φ n s).trans ?_)
        hK0)
      gcongr
    have b3 : t ∈ Metric.ball (0 : ℝ) T := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, hT]; linarith
    have b4 : Summable fun n => orderTerm A φ (n + 1) 0 := (summable_nat_add_iff 1).2 (hsum 0)
    have h1 : HasDerivAt (fun t => ∑' n, orderTerm A φ (n + 1) t)
        (∑' n, A t (orderTerm A φ n t)) t :=
      hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := fun n s => orderTerm A φ (n + 1) s)
        (g' := fun n s => A s (orderTerm A φ n s)) b1 Metric.isOpen_ball
        (convex_ball _ _).isPreconnected (fun n s _ => hasDerivAt_orderTerm hA hK φ n s) b2
        (Metric.mem_ball_self hT0) b4 b3
    have e1 : (fun t => ∑' n, orderTerm A φ n t) =
        fun t => φ + ∑' n, orderTerm A φ (n + 1) t := by
      funext s
      rw [(hsum s).tsum_eq_zero_add]
      rfl
    have e2 : ∑' n, A t (orderTerm A φ n t) = A t (∑' n, orderTerm A φ n t) :=
      ((A t).map_tsum (hsum t)).symm
    have h2 : HasDerivAt (fun t => φ + ∑' n, orderTerm A φ (n + 1) t)
        (∑' n, A t (orderTerm A φ n t)) t := h1.const_add φ
    rwa [← e1, e2] at h2

/-- **The wave exists**, at all times and for every start. -/
theorem exists_isWave (ħ : ℝ) (hU : ∀ x, Continuous fun t => U t x) (V : E →L[ℂ] E) (φ : E) :
    ∃ c, IsWave ħ U V φ c := by
  set A : ℝ → E →L[ℂ] E := fun t => -(Complex.I / (ħ : ℂ)) •
    ((U t).symm.toContinuousLinearEquiv : E →L[ℂ] E) ∘L V ∘L
      ((U t).toContinuousLinearEquiv : E →L[ℂ] E) with hA
  have eA : ∀ t x, A t x = -(Complex.I / (ħ : ℂ)) • (U t).symm (V (U t x)) := fun t x => rfl
  set K := ‖(Complex.I / (ħ : ℂ))‖ * ‖V‖ with hK
  have hAK : ∀ t x, ‖A t x‖ ≤ K * ‖x‖ := fun t x => by
    rw [eA, norm_smul, norm_neg, LinearIsometryEquiv.norm_map, hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [LinearIsometryEquiv.norm_map]
  -- the inverse of the free motion is continuous on each vector too
  have hUs : ∀ x, Continuous fun t => (U t).symm x := fun x => by
    refine continuous_iff_continuousAt.2 fun t => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h1 : ∀ s, ‖(U s).symm x - (U t).symm x‖ =
        ‖U t ((U t).symm x) - U s ((U t).symm x)‖ := fun s => by
      rw [← (U s).norm_map, map_sub, (U s).apply_symm_apply, (U t).apply_symm_apply]
    simp only [h1]
    have h2 : Tendsto (fun s => ‖U t ((U t).symm x) - U s ((U t).symm x)‖) (𝓝 t)
        (𝓝 ‖U t ((U t).symm x) - U t ((U t).symm x)‖) :=
      ((continuous_const.sub (hU _)).norm).tendsto t
    simpa using h2
  have hAc : ∀ x, Continuous fun t => A t x := fun x => by
    simp only [eA]
    refine continuous_const.smul ?_
    exact continuous_apply_path (A := fun t => ((U t).symm.toContinuousLinearEquiv : E →L[ℂ] E))
      (K := 1) hUs (fun t y => by rw [one_mul]; exact ((U t).symm.norm_map y).le)
      (V.continuous.comp (hU x))
  obtain ⟨c, h0, h1⟩ := exists_linear_solution hAc (by positivity) hAK φ
  exact ⟨c, h0, fun t => by simpa only [eA] using h1 t⟩

end Existence

end PhyslibColdAtoms.Scattering
