/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PhyslibColdAtoms.Condensate.GrossPitaevskii

/-!
# The size of a cloud without a trap

## Overview

Let `ψ` solve the time-dependent Gross-Pitaevskii equation with no trap. Along each axis `i` let

`Wᵢ = ∫ xᵢ² |ψ|²`, `Sᵢ = ∫ xᵢ jᵢ`, `Tᵢ = (ħ²/2m) ∫ |∂ᵢψ|²`, `I = ½g ∫ |ψ|⁴`,

with `jᵢ = (ħ/m) Im(ψ* ∂ᵢψ)` the current of atoms. Then

* `hasDerivAt_meanSquare` : `Ẇᵢ = 2 Sᵢ`;
* `hasDerivAt_outflow` : `m Ṡᵢ = 2 Tᵢ + I`.

These are exact; the quantum pressure is included. The waves are those of `GrossPitaevskii.IsGPSolution`:
twice continuously differentiable, and falling off faster than `|x|⁻ᵈ` with the derivatives that occur.
Both follow from `integral_div_eq_zero`: the divergence of an integrable field integrates to zero.

`kinetic_moving` is about any wave: seen from a frame that moves with the velocity `a xᵢ` along axis `i`
the kinetic energy `Tᵢ - m a Sᵢ + ½m a² Wᵢ` is not negative.
-/

namespace PhyslibColdAtoms.GrossPitaevskii

open MeasureTheory Filter Topology Finset Constants ManyAtoms
open Complex (I)
open scoped ContDiff

variable {d : ℕ} {m g : ℝ}

local notation "⟪" x ", " y "⟫" => inner ℝ (x : ℂ) (y : ℂ)

/-! ## A. The averages -/

/-- The mean square `∫ xᵢ² |φ|²`, not divided by the number of atoms. -/
noncomputable def meanSquare (φ : Pos d → ℂ) (i : Fin d) : ℝ := ∫ x, x i ^ 2 * ‖φ x‖ ^ 2

/-- `∫ xᵢ jᵢ` with the current `jᵢ = (ħ/m) Im(φ* ∂ᵢφ)`. -/
noncomputable def outflow (m : ℝ) (φ : Pos d → ℂ) (i : Fin d) : ℝ :=
  ℏ / m * ∫ x, x i * ⟪I * φ x, partialD i φ x⟫

/-- The kinetic energy `(ħ²/2m) ∫ |∂ᵢφ|²` along axis `i`. -/
noncomputable def axisKinetic (m : ℝ) (φ : Pos d → ℂ) (i : Fin d) : ℝ :=
  ℏ ^ 2 / (2 * m) * ∫ x, ‖partialD i φ x‖ ^ 2

/-- The interaction energy `½g ∫ |φ|⁴`. -/
noncomputable def interaction (g : ℝ) (φ : Pos d → ℂ) : ℝ := g / 2 * ∫ x, ‖φ x‖ ^ 4

/-- **The kinetic energy in a moving frame is not negative**, `Tᵢ - m a Sᵢ + ½m a² Wᵢ ≥ 0`: it is
`(1/2m) ∫ |(-iħ∂ᵢ - m a xᵢ)φ|²`. -/
theorem kinetic_moving (hm : 0 < m) {φ : Pos d → ℂ} {i : Fin d}
    (h1 : Integrable fun x => ‖partialD i φ x‖ ^ 2) (h2 : Integrable fun x => x i ^ 2 * ‖φ x‖ ^ 2)
    (h3 : Integrable fun x => x i * ⟪I * φ x, partialD i φ x⟫) (a : ℝ) :
    0 ≤ axisKinetic m φ i - m * a * outflow m φ i + m / 2 * a ^ 2 * meanSquare φ i := by
  have e : ∀ x, ‖(ℏ : ℝ) • partialD i φ x - (m * a * x i) • (I * φ x)‖ ^ 2 =
      ℏ ^ 2 * ‖partialD i φ x‖ ^ 2 - 2 * ℏ * m * a * (x i * ⟪I * φ x, partialD i φ x⟫) +
        m ^ 2 * a ^ 2 * (x i ^ 2 * ‖φ x‖ ^ 2) := fun x => by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, mul_pow,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, norm_mul, Complex.norm_I, one_mul,
      real_inner_comm]
    ring
  have h0 : 0 ≤ ∫ x, ‖(ℏ : ℝ) • partialD i φ x - (m * a * x i) • (I * φ x)‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have j1 := h1.const_mul ((ℏ : ℝ) ^ 2)
  have j3 := h3.const_mul (2 * ℏ * m * a)
  have j13 : Integrable fun x => (ℏ : ℝ) ^ 2 * ‖partialD i φ x‖ ^ 2 -
      2 * ℏ * m * a * (x i * ⟪I * φ x, partialD i φ x⟫) := j1.sub j3
  simp only [e] at h0
  rw [integral_add j13 (h2.const_mul _), integral_sub j1 j3, integral_const_mul, integral_const_mul,
    integral_const_mul] at h0
  rw [axisKinetic, outflow, meanSquare]
  have h4 := mul_nonneg (show 0 ≤ 1 / (2 * m) by positivity) h0
  refine h4.trans_eq ?_
  field_simp

/-! ## B. The divergence of an integrable field -/

/-- **A field that is integrable, and whose divergence is, has no net divergence.** -/
theorem integral_div_eq_zero {f : Fin d → Pos d → ℝ} (hf : ∀ a, ContDiff ℝ 1 (f a))
    (hi : ∀ a, Integrable (f a))
    (hd : Integrable fun x => ∑ a, fderiv ℝ (f a) x (Pi.single a 1)) :
    ∫ x, ∑ a, fderiv ℝ (f a) x (Pi.single a 1) = 0 := by
  let β : ContDiffBump (0 : Pos d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hβ : ContDiff ℝ 1 (β : Pos d → ℝ) := β.contDiff
  obtain ⟨C, hC⟩ := (β.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hβ.continuous_fderiv one_ne_zero)
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hr : ∀ n, 0 < r n := fun n => by positivity
  let χ : ℕ → Pos d → ℝ := fun n x => β (r n • x)
  have hχ : ∀ n, ContDiff ℝ 1 (χ n) := fun n => hβ.comp (contDiff_id.const_smul (r n))
  have hχc : ∀ n, HasCompactSupport (χ n) := fun n =>
    β.hasCompactSupport.comp_smul (hr n).ne'
  have dχ : ∀ n x a, fderiv ℝ (χ n) x (Pi.single a 1) =
      r n * fderiv ℝ (β : Pos d → ℝ) (r n • x) (Pi.single a 1) := fun n x a => by
    have h1 : HasFDerivAt (fun x : Pos d => r n • x) (r n • ContinuousLinearMap.id ℝ (Pos d)) x :=
      (hasFDerivAt_id x).const_smul (r n)
    have h2 := ((hβ.differentiable one_ne_zero (r n • x)).hasFDerivAt.comp x h1).fderiv
    rw [show χ n = (β : Pos d → ℝ) ∘ fun x => r n • x from rfl, h2]
    simp
  have hbound : ∀ n x a, |fderiv ℝ (χ n) x (Pi.single a 1)| ≤ r n * C := fun n x a => by
    rw [dχ, abs_mul, abs_of_pos (hr n)]
    refine mul_le_mul_of_nonneg_left ?_ (hr n).le
    refine ((fderiv ℝ (β : Pos d → ℝ) (r n • x)).le_opNorm (Pi.single a 1)).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hC _
  set D : Pos d → ℝ := fun x => ∑ a, fderiv ℝ (f a) x (Pi.single a 1) with hD
  have cD : ∀ a, Continuous fun x => fderiv ℝ (f a) x (Pi.single a 1) := fun a =>
    ((hf a).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- integration by parts with the cut-off
  have parts : ∀ n, ∫ x, χ n x * D x = -∑ a, ∫ x, fderiv ℝ (χ n) x (Pi.single a 1) * f a x := by
    intro n
    have cχ : ∀ a, Continuous fun x => fderiv ℝ (χ n) x (Pi.single a 1) := fun a =>
      ((hχ n).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have i1 : ∀ a, Integrable fun x => χ n x * fderiv ℝ (f a) x (Pi.single a 1) := fun a =>
      ((hχ n).continuous.mul (cD a)).integrable_of_hasCompactSupport (hχc n).mul_right
    have i2 : ∀ a, Integrable fun x => fderiv ℝ (χ n) x (Pi.single a 1) * f a x := fun a =>
      ((cχ a).mul (hf a).continuous).integrable_of_hasCompactSupport
        ((hχc n).fderiv_apply ℝ _).mul_right
    have i3 : ∀ a, Integrable fun x => χ n x * f a x := fun a =>
      ((hχ n).continuous.mul (hf a).continuous).integrable_of_hasCompactSupport (hχc n).mul_right
    simp only [hD, mul_sum]
    rw [integral_finsetSum _ fun a _ => i1 a, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 a) (i1 a)
      (i3 a) (fun x _ => (hχ n).differentiable one_ne_zero x)
      fun x _ => (hf a).differentiable one_ne_zero x
  have small : ∀ n, |∫ x, χ n x * D x| ≤ r n * (C * ∑ a, ∫ x, |f a x|) := by
    intro n
    rw [parts, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_assoc, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x => abs_nonneg _) ((hi a).abs.const_mul _)
      (Eventually.of_forall fun x => ?_))
    simp only [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound n x a) (abs_nonneg _)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have l1 : Tendsto (fun n => ∫ x, χ n x * D x) atTop (𝓝 0) := by
    refine squeeze_zero_norm small ?_
    simpa using hr0.mul_const (C * ∑ a, ∫ x, |f a x|)
  have l2 : Tendsto (fun n => ∫ x, χ n x * D x) atTop (𝓝 (∫ x, D x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |D x|)
      (fun n => ((hχ n).continuous.mul (continuous_finsetSum _ fun a _ => cD a)).aestronglyMeasurable)
      hd.abs (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_of_nonneg β.nonneg]
      exact β.le_one
    · have h1 : Tendsto (fun n => χ n x) atTop (𝓝 (β (0 : Pos d))) := by
        have h2 : Tendsto (fun n => r n • x) atTop (𝓝 0) := by simpa using hr0.smul_const x
        exact (β.continuous.tendsto 0).comp h2
      have h3 : β (0 : Pos d) = 1 := β.one_of_mem_closedBall (by simp [β])
      rw [h3] at h1
      simpa using h1.mul_const (D x)
  exact tendsto_nhds_unique l2 l1

/-! ## C. Derivatives of products -/

/-- The derivative of an inner product along an axis. -/
theorem fderiv_inner_axis {u w : Pos d → ℂ} {x : Pos d} (hu : DifferentiableAt ℝ u x)
    (hw : DifferentiableAt ℝ w x) (a : Fin d) :
    fderiv ℝ (fun x => ⟪u x, w x⟫) x (Pi.single a 1) =
      ⟪u x, partialD a w x⟫ + ⟪partialD a u x, w x⟫ := fderiv_inner_apply ℝ hu hw _

theorem contDiff_coord (i : Fin d) {n : WithTop ℕ∞} : ContDiff ℝ n fun x : Pos d => x i :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff

/-- The derivative of a coordinate times a function along an axis. -/
theorem fderiv_coord_mul {F : Pos d → ℝ} {x : Pos d} (hF : DifferentiableAt ℝ F x) (i a : Fin d) :
    fderiv ℝ (fun x => x i * F x) x (Pi.single a 1) =
      x i * fderiv ℝ F x (Pi.single a 1) + (if i = a then 1 else 0) * F x := by
  have h1 : HasFDerivAt (fun x : Pos d => x i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
    hasFDerivAt_apply i x
  change fderiv ℝ ((fun x : Pos d => x i) * F) x (Pi.single a 1) = _
  rw [(h1.mul hF.hasFDerivAt).fderiv]
  simp [Pi.single_apply, mul_comm]

/-- Second derivatives commute. -/
theorem partialD_comm {φ : Pos d → ℂ} (h : ContDiff ℝ 2 φ) (a i : Fin d) (x : Pos d) :
    partialD a (partialD i φ) x = partialD i (partialD a φ) x := by
  have h1 : ∀ (w : Pos d), HasFDerivAt (fun y => fderiv ℝ φ y w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ φ) x)) x := fun w =>
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x
      (((h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
  change fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x (Pi.single a 1) =
    fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single a 1)) x (Pi.single i 1)
  rw [(h1 _).fderiv, (h1 _).fderiv]
  exact (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) _ _

/-! ## D. Integrability -/

theorem abs_coord_le (x : Pos d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  simpa using norm_le_pi_norm x i

/-- A weight `|x|²` does not spoil the fall-off of a product of two functions. -/
theorem weight_falloff_le {r : ℝ} (hr : 2 ≤ r) (x : Pos d) :
    (1 + ‖x‖) ^ 2 * falloff r x ^ 2 ≤ falloff r x := by
  have h1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h0 : 0 < 1 + ‖x‖ := by linarith
  have h2 : (1 + ‖x‖) ^ 2 * falloff r x ≤ 1 := by
    rw [falloff, Real.rpow_neg h0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h0 _)]
    calc (1 + ‖x‖) ^ 2 = (1 + ‖x‖) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 hr
  calc _ = ((1 + ‖x‖) ^ 2 * falloff r x) * falloff r x := by ring
    _ ≤ 1 * falloff r x := mul_le_mul_of_nonneg_right h2 (falloff_nonneg r x)
    _ = _ := one_mul _

/-- A product of two functions that fall off, with a weight of at most `(1 + |x|)²`. -/
theorem weighted_bound {C r p : ℝ} (hC : 0 ≤ C) (hr : 2 ≤ r) {x : Pos d} {u w : ℂ}
    (hp : |p| ≤ (1 + ‖x‖) ^ 2) (h1 : ‖u‖ ≤ C * falloff r x) (h2 : ‖w‖ ≤ C * falloff r x) :
    |p * ⟪u, w⟫| ≤ C ^ 2 * falloff r x := by
  have hB := falloff_nonneg r x
  rw [abs_mul]
  calc _ ≤ (1 + ‖x‖) ^ 2 * ((C * falloff r x) * (C * falloff r x)) := by
        refine mul_le_mul hp ((abs_real_inner_le_norm _ _).trans ?_) (abs_nonneg _) (by positivity)
        gcongr
    _ = C ^ 2 * ((1 + ‖x‖) ^ 2 * falloff r x ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_falloff_le hr x) (sq_nonneg C)

theorem abs_coord_weight (x : Pos d) (i : Fin d) : |x i| ≤ (1 + ‖x‖) ^ 2 := by
  have := abs_coord_le x i
  nlinarith [norm_nonneg x]

theorem sq_coord_weight (x : Pos d) (i : Fin d) : |x i ^ 2| ≤ (1 + ‖x‖) ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le x i).trans (by linarith)) 2

theorem weighted_integrable {C r : ℝ} (hC : 0 ≤ C) (hr : (d : ℝ) < r) (hr2 : 2 ≤ r) {p : Pos d → ℝ}
    {u w : Pos d → ℂ} (cp : Continuous p) (cu : Continuous u) (cw : Continuous w)
    (hp : ∀ x, |p x| ≤ (1 + ‖x‖) ^ 2) (h1 : ∀ x, ‖u x‖ ≤ C * falloff r x)
    (h2 : ∀ x, ‖w x‖ ≤ C * falloff r x) : Integrable fun x => p x * ⟪u x, w x⟫ :=
  ((integrable_falloff hr).const_mul (C ^ 2)).mono' (cp.mul (cu.inner cw)).aestronglyMeasurable
    (Eventually.of_forall fun x => weighted_bound hC hr2 (hp x) (h1 x) (h2 x))

/-- `⟪iu, v⟫ = -⟪iv, u⟫`. -/
theorem inner_I_swap (u w : ℂ) : ⟪I * u, w⟫ = -⟪I * w, u⟫ := by
  simp only [Complex.inner]; simp; ring

theorem inner_I_self (u : ℂ) : ⟪I * u, u⟫ = 0 := by
  have := inner_I_swap u u; linarith

/-- An average may be differentiated in time under one integrable bound. -/
theorem hasDerivAt_integral_of_falloff {F F' : ℝ → Pos d → ℝ} {t : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 t)
    {K r : ℝ} (hr : (d : ℝ) < r) (cF : ∀ s, Continuous (F s)) (hi : Integrable (F t))
    (cF' : Continuous (F' t)) (hb : ∀ s ∈ S, ∀ x, |F' s x| ≤ K * falloff r x)
    (hF : ∀ s x, HasDerivAt (fun s => F s x) (F' s x) s) :
    HasDerivAt (fun s => ∫ x, F s x) (∫ x, F' t x) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) hS
    (Eventually.of_forall fun s => (cF s).aestronglyMeasurable) hi cF'.aestronglyMeasurable
    (Eventually.of_forall fun x s hs => hb s hs x) ((integrable_falloff hr).const_mul K)
    (Eventually.of_forall fun x s _ => hF s x)).2

section Solution

variable {ψ : ℝ → Pos d → ℂ} (h : IsGPSolution m g (fun _ => 0) ψ) (hd : 2 ≤ d)

/-- The solution and the derivatives that occur, all below one integrable function near time `t`. -/
def Below (ψ : ℝ → Pos d → ℂ) (C r : ℝ) (s : ℝ) : Prop := ∀ x,
  ‖ψ s x‖ ≤ C * falloff r x ∧ ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x ∧
    ∀ a, ‖partialD a (ψ s) x‖ ≤ C * falloff r x ∧ ‖partialD a (partialD a (ψ s)) x‖ ≤ C * falloff r x ∧
      ‖partialD a (fun y => deriv (fun s => ψ s y) s) x‖ ≤ C * falloff r x

include h in
theorem below (t : ℝ) : ∃ C r : ℝ, 0 ≤ C ∧ d < r ∧ ∀ᶠ s in 𝓝 t, Below ψ C r s := by
  obtain ⟨C, r, hC, hr, hev⟩ := potential_decay h t
  exact ⟨C, r, hC, hr, hev.mono fun s hs x => ⟨(hs x).1, (hs x).2.1, (hs x).2.2.2⟩⟩

/-! ## E. The two equations -/

include h in
private theorem wave_facts (t : ℝ) : ContDiff ℝ 2 (ψ t) ∧ ContDiff ℝ 1 (ψ t) ∧
    (∀ a, ContDiff ℝ 1 (partialD a (ψ t))) ∧ ContDiff ℝ 1 (fun x => deriv (fun s => ψ s x) t) :=
  ⟨contDiff_slice h.smooth t, (contDiff_slice h.smooth t).of_le (by norm_num),
    contDiff_partialD (contDiff_slice h.smooth t), contDiff_deriv h.smooth t⟩

theorem norm_I_mul (u : ℂ) : ‖I * u‖ = ‖u‖ := by rw [norm_mul, Complex.norm_I, one_mul]

theorem partialD_I_mul {φ : Pos d → ℂ} (hφ : ContDiff ℝ 1 φ) (a : Fin d) (x : Pos d) :
    partialD a (fun x => I * φ x) x = I * partialD a φ x :=
  partialD_const_mul (hφ.differentiable one_ne_zero x) I a

include h in
/-- The equation without a trap, inside an inner product. -/
theorem inner_free (t : ℝ) (x : Pos d) (z : ℂ) :
    ℏ * ⟪I * deriv (fun s => ψ s x) t, z⟫ =
      -(ℏ ^ 2 / (2 * m) * ⟪lap (ψ t) x, z⟫) + g * ‖ψ t x‖ ^ 2 * ⟪ψ t x, z⟫ := by
  rw [← inner_eqn h, gpOperator]
  simp only [zero_smul, add_zero, inner_add_left, inner_neg_left, real_inner_smul_left]

include h hd in
/-- `∫ xᵢ² Re(ψ* ∂ₜψ) = (ħ/m) ∫ xᵢ Im(ψ* ∂ᵢψ)`. -/
theorem integral_sq_deriv (t : ℝ) (i : Fin d) :
    ∫ x, x i ^ 2 * ⟪ψ t x, deriv (fun s => ψ s x) t⟫ = outflow m (ψ t) i := by
  obtain ⟨C, r, hC, hr, hev⟩ := below h t
  have hb := hev.self_of_nhds
  have hr2 : (2 : ℝ) ≤ r := le_trans (by exact_mod_cast hd) hr.le
  obtain ⟨h2, h1, h1', ht⟩ := wave_facts h t
  have hh := ℏ_pos
  set φ := ψ t
  set χ : Pos d → ℂ := fun x => deriv (fun s => ψ s x) t
  have hI : ContDiff ℝ 1 fun x => I * φ x := contDiff_const.mul h1
  have cx : Continuous fun x : Pos d => x i := continuous_apply i
  -- the field
  let f : Fin d → Pos d → ℝ := fun a x =>
    -(ℏ ^ 2 / (2 * m)) * (x i * (x i * ⟪partialD a φ x, I * φ x⟫))
  have cF : ∀ a, ContDiff ℝ 1 fun x => ⟪partialD a φ x, I * φ x⟫ := fun a => (h1' a).inner ℝ hI
  have cc : ContDiff ℝ 1 fun x : Pos d => x i := contDiff_coord i
  have hf : ∀ a, ContDiff ℝ 1 (f a) := fun a => contDiff_const.mul (cc.mul (cc.mul (cF a)))
  have hfi : ∀ a, Integrable (f a) := fun a => by
    refine ((weighted_integrable (p := fun x => x i ^ 2) hC hr hr2 (cx.pow 2)
      (h1' a).continuous hI.continuous
      (fun x => sq_coord_weight x i) (fun x => ((hb x).2.2 a).1)
      fun x => by rw [norm_I_mul]; exact (hb x).1).const_mul (-(ℏ ^ 2 / (2 * m)) : ℝ)).congr
        (Eventually.of_forall fun x => ?_)
    simp only [f]; ring
  have hdiv : ∀ x, ∑ a, fderiv ℝ (f a) x (Pi.single a 1) =
      ℏ * (x i ^ 2 * ⟪φ x, χ x⟫) - ℏ ^ 2 / m * (x i * ⟪I * φ x, partialD i φ x⟫) := by
    intro x
    have e : ∀ a, fderiv ℝ (f a) x (Pi.single a 1) =
        -(ℏ ^ 2 / (2 * m)) * (x i ^ 2 * ⟪partialD a (partialD a φ) x, I * φ x⟫) +
          (if i = a then 1 else 0) * (-(ℏ ^ 2 / (2 * m)) * (2 * (x i * ⟪partialD a φ x, I * φ x⟫))) := by
      intro a
      have dF := (cF a).differentiable one_ne_zero x
      have e1 : fderiv ℝ (f a) x (Pi.single a 1) = -(ℏ ^ 2 / (2 * m)) *
          fderiv ℝ (fun x => x i * (x i * ⟪partialD a φ x, I * φ x⟫)) x (Pi.single a 1) := by
        rw [show f a = fun x => -(ℏ ^ 2 / (2 * m)) * (x i * (x i * ⟪partialD a φ x, I * φ x⟫)) from rfl,
          fderiv_const_mul (((cc.mul (cc.mul (cF a))).differentiable one_ne_zero) x)]
        rfl
      rw [e1, fderiv_coord_mul ((cc.mul (cF a)).differentiable one_ne_zero x), fderiv_coord_mul dF,
        fderiv_inner_axis ((h1' a).differentiable one_ne_zero x) (hI.differentiable one_ne_zero x),
        partialD_I_mul h1, real_inner_comm (I * partialD a φ x), inner_I_self]
      ring
    simp only [e, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    have e2 : ∑ a, -(ℏ ^ 2 / (2 * m)) * (x i ^ 2 * ⟪partialD a (partialD a φ) x, I * φ x⟫) =
        x i ^ 2 * -(ℏ ^ 2 / (2 * m) * ⟪lap φ x, I * φ x⟫) := by
      rw [lap, sum_inner, mul_sum, ← sum_neg_distrib, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have e3 := inner_free h t x (I * φ x)
    have e4 : ⟪φ x, I * φ x⟫ = 0 := by rw [real_inner_comm]; exact inner_I_self _
    have e5 : ⟪I * χ x, I * φ x⟫ = ⟪φ x, χ x⟫ := by simp only [Complex.inner]; simp; ring
    rw [show ψ t x = φ x from rfl, e4, mul_zero, add_zero, show deriv (fun s => ψ s x) t = χ x from rfl,
      e5] at e3
    have e6 : ⟪partialD i φ x, I * φ x⟫ = ⟪I * φ x, partialD i φ x⟫ := real_inner_comm _ _
    rw [e2, ← e3, e6]
    rcases eq_or_ne m 0 with rfl | hm
    · simp; ring
    · field_simp; ring
  have i1 : Integrable fun x => x i ^ 2 * ⟪φ x, χ x⟫ := weighted_integrable
    (p := fun x => x i ^ 2) hC hr hr2 (cx.pow 2) h1.continuous ht.continuous
    (fun x => sq_coord_weight x i) (fun x => (hb x).1) fun x => (hb x).2.1
  have i2 : Integrable fun x => x i * ⟪I * φ x, partialD i φ x⟫ := weighted_integrable hC hr hr2 cx
    hI.continuous (h1' i).continuous (fun x => abs_coord_weight x i)
    (fun x => by rw [norm_I_mul]; exact (hb x).1) fun x => ((hb x).2.2 i).1
  have key := integral_div_eq_zero hf hfi (by
    simp only [hdiv]; exact (i1.const_mul _).sub (i2.const_mul _))
  simp only [hdiv] at key
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at key
  have e : ℏ * ∫ x, x i ^ 2 * ⟪φ x, χ x⟫ = ℏ * outflow m φ i := by
    rw [outflow]
    linear_combination key
  exact mul_left_cancel₀ hh.ne' e

include h hd in
/-- **The mean square grows by the current**, `Ẇᵢ = 2 Sᵢ`. -/
theorem hasDerivAt_meanSquare (t : ℝ) (i : Fin d) :
    HasDerivAt (fun t => meanSquare (ψ t) i) (2 * outflow m (ψ t) i) t := by
  obtain ⟨C, r, hC, hr, hev⟩ := below h t
  have hb := hev.self_of_nhds
  have hr2 : (2 : ℝ) ≤ r := le_trans (by exact_mod_cast hd) hr.le
  have cx : Continuous fun x : Pos d => x i := continuous_apply i
  obtain ⟨-, h1, -, ht⟩ := wave_facts h t
  have i0 : Integrable fun x => x i ^ 2 * ‖ψ t x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using weighted_integrable (p := fun x => x i ^ 2) hC hr hr2
      (cx.pow 2) h1.continuous h1.continuous (fun x => sq_coord_weight x i) (fun x => (hb x).1)
        fun x => (hb x).1
  have b0 : ∀ s, Below ψ C r s → ∀ x, |2 * (x i ^ 2 * ⟪ψ s x, deriv (fun s => ψ s x) s⟫)| ≤
      2 * C ^ 2 * falloff r x := fun s hs x => by
    rw [abs_mul, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_bound hC hr2 (sq_coord_weight x i) (hs x).1 (hs x).2.1)
      zero_le_two
  have d0 : ∀ s x, HasDerivAt (fun s => x i ^ 2 * ‖ψ s x‖ ^ 2)
      (2 * (x i ^ 2 * ⟪ψ s x, deriv (fun s => ψ s x) s⟫)) s := fun s x => by
    have a1 := hasDerivAt_time h.smooth s x
    rw [← a1.deriv] at a1
    exact (a1.norm_sq.const_mul (x i ^ 2)).congr_deriv (by ring)
  have main := hasDerivAt_integral_of_falloff (F := fun s x => x i ^ 2 * ‖ψ s x‖ ^ 2)
    (F' := fun s x => 2 * (x i ^ 2 * ⟪ψ s x, deriv (fun s => ψ s x) s⟫)) hev hr
    (fun s => (cx.pow 2).mul ((wave_facts h s).2.1.continuous.norm.pow 2)) i0
    (((cx.pow 2).mul (h1.continuous.inner ht.continuous)).const_mul 2) b0 d0
  refine main.congr_deriv ?_
  rw [integral_const_mul, integral_sq_deriv h hd]

include h hd in
/-- The change of the current, before the integral is taken apart. -/
theorem integral_outflow_deriv (t : ℝ) (i : Fin d) :
    ℏ * ∫ x, x i * (⟪I * deriv (fun s => ψ s x) t, partialD i (ψ t) x⟫ +
      ⟪I * ψ t x, partialD i (fun y => deriv (fun s => ψ s y) t) x⟫) =
        2 * axisKinetic m (ψ t) i + interaction g (ψ t) := by
  obtain ⟨C, r, hC, hr, hev⟩ := below h t
  have hb := hev.self_of_nhds
  have hr2 : (2 : ℝ) ≤ r := le_trans (by exact_mod_cast hd) hr.le
  obtain ⟨h2, h1, h1', ht⟩ := wave_facts h t
  set φ := ψ t
  set χ : Pos d → ℂ := fun x => deriv (fun s => ψ s x) t
  have hI : ContDiff ℝ 1 fun x => I * φ x := contDiff_const.mul h1
  have cx : Continuous fun x : Pos d => x i := continuous_apply i
  have cc : ContDiff ℝ 1 fun x : Pos d => x i := contDiff_coord i
  set k : ℝ := ℏ ^ 2 / (2 * m) with hk
  -- the pieces of the field
  let A : Fin d → Pos d → ℝ := fun a x => ⟪partialD a φ x, φ x⟫
  let B : Fin d → Pos d → ℝ := fun a x => ⟪partialD a φ x, partialD i φ x⟫
  let J : Pos d → ℝ := fun x => ⟪I * φ x, χ x⟫
  let N : Pos d → ℝ := fun x => ⟪φ x, φ x⟫
  let H : Pos d → ℝ := fun x => ℏ * J x + k * ∑ a, ⟪partialD a φ x, partialD a φ x⟫ + g / 2 * N x ^ 2
  have cA : ∀ a, ContDiff ℝ 1 (A a) := fun a => (h1' a).inner ℝ h1
  have cB : ∀ a, ContDiff ℝ 1 (B a) := fun a => (h1' a).inner ℝ (h1' i)
  have cJ : ContDiff ℝ 1 J := hI.inner ℝ ht
  have cN : ContDiff ℝ 1 N := h1.inner ℝ h1
  have cK : ∀ a, ContDiff ℝ 1 fun x => ⟪partialD a φ x, partialD a φ x⟫ := fun a =>
    (h1' a).inner ℝ (h1' a)
  have cH : ContDiff ℝ 1 H := ((contDiff_const.mul cJ).add (contDiff_const.mul
    (ContDiff.sum fun a _ => cK a))).add (contDiff_const.mul (cN.pow 2))
  let f : Fin d → Pos d → ℝ := fun a x =>
    -k * (A a x + 2 * (x i * B a x)) + (if a = i then 1 else 0) * (x i * H x)
  have hf : ∀ a, ContDiff ℝ 1 (f a) := fun a =>
    (contDiff_const.mul ((cA a).add (contDiff_const.mul (cc.mul (cB a))))).add
      (contDiff_const.mul (cc.mul cH))
  -- everything is integrable
  have one : ∀ x : Pos d, |(1 : ℝ)| ≤ (1 + ‖x‖) ^ 2 := fun x => by
    rw [abs_one]; nlinarith [norm_nonneg x]
  have W := fun (p : Pos d → ℝ) (u w : Pos d → ℂ) => weighted_integrable (p := p) (u := u) (w := w) hC hr hr2
  have hφb : ∀ x, ‖φ x‖ ≤ C * falloff r x := fun x => (hb x).1
  have hχb : ∀ x, ‖χ x‖ ≤ C * falloff r x := fun x => (hb x).2.1
  have hDb : ∀ a x, ‖partialD a φ x‖ ≤ C * falloff r x := fun a x => ((hb x).2.2 a).1
  have hIb : ∀ x, ‖I * φ x‖ ≤ C * falloff r x := fun x => by rw [norm_I_mul]; exact hφb x
  have iA : ∀ a, Integrable (A a) := fun a => by
    simpa only [one_mul] using W (fun _ => 1) _ _ continuous_const (h1' a).continuous h1.continuous one
      (hDb a) hφb
  have iB : ∀ a, Integrable fun x => x i * B a x := fun a =>
    W _ _ _ cx (h1' a).continuous (h1' i).continuous (fun x => abs_coord_weight x i) (hDb a) (hDb i)
  have iJ : Integrable fun x => x i * J x :=
    W _ _ _ cx hI.continuous ht.continuous (fun x => abs_coord_weight x i) hIb hχb
  have iK : ∀ a, Integrable fun x => x i * ⟪partialD a φ x, partialD a φ x⟫ := fun a =>
    W _ _ _ cx (h1' a).continuous (h1' a).continuous (fun x => abs_coord_weight x i) (hDb a) (hDb a)
  have small : ∀ x, ‖N x‖ ≤ C ^ 2 := fun x => by
    have h3 : ‖φ x‖ ≤ C := (hφb x).trans (mul_le_of_le_one_right hC (falloff_le_one hr x))
    simp only [N, real_inner_self_eq_norm_sq, norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have iN2 : ∀ p : Pos d → ℝ, Continuous p → (∀ x, |p x| ≤ (1 + ‖x‖) ^ 2) →
      Integrable fun x => p x * N x ^ 2 := fun p cp hp => by
    refine ((W p φ φ cp h1.continuous h1.continuous hp hφb hφb).bdd_mul (c := C ^ 2)
      cN.continuous.aestronglyMeasurable (Eventually.of_forall small)).congr
        (Eventually.of_forall fun x => ?_)
    simp only [N]; ring
  have iH : Integrable fun x => x i * H x := by
    refine (((iJ.const_mul ℏ).add ((integrable_finsetSum univ fun a _ => iK a).const_mul k)).add
      ((iN2 _ cx fun x => abs_coord_weight x i).const_mul (g / 2))).congr
        (Eventually.of_forall fun x => ?_)
    simp only [H, Pi.add_apply, ← mul_sum]; ring
  have hfi : ∀ a, Integrable (f a) := fun a =>
    (((iA a).add ((iB a).const_mul 2)).const_mul (-k)).add (iH.const_mul _)
  -- the divergence, point by point
  let R : Pos d → ℝ := fun x => x i * (⟪I * χ x, partialD i φ x⟫ + ⟪I * φ x, partialD i χ x⟫)
  have hdiv : ∀ x, ∑ a, fderiv ℝ (f a) x (Pi.single a 1) =
      ℏ * R x - 2 * k * ‖partialD i φ x‖ ^ 2 - g / 2 * ‖φ x‖ ^ 4 := by
    intro x
    have dφ := h1.differentiable one_ne_zero x
    have dD := fun a => (h1' a).differentiable one_ne_zero x
    have dχ := ht.differentiable one_ne_zero x
    have eA : ∀ a, fderiv ℝ (A a) x (Pi.single a 1) =
        ‖partialD a φ x‖ ^ 2 + ⟪partialD a (partialD a φ) x, φ x⟫ := fun a => by
      rw [show A a = fun x => ⟪partialD a φ x, φ x⟫ from rfl, fderiv_inner_axis (dD a) dφ,
        real_inner_self_eq_norm_sq]
    have eB : ∀ a, fderiv ℝ (B a) x (Pi.single a 1) =
        ⟪partialD a φ x, partialD i (partialD a φ) x⟫ + ⟪partialD a (partialD a φ) x, partialD i φ x⟫ :=
      fun a => by
        rw [show B a = fun x => ⟪partialD a φ x, partialD i φ x⟫ from rfl,
          fderiv_inner_axis (dD a) (dD i), partialD_comm h2]
    have eK : ∀ a, fderiv ℝ (fun x => ⟪partialD a φ x, partialD a φ x⟫) x (Pi.single i 1) =
        2 * ⟪partialD a φ x, partialD i (partialD a φ) x⟫ := fun a => by
      rw [fderiv_inner_axis (dD a) (dD a), real_inner_comm (partialD a φ x)]; ring
    have eN : fderiv ℝ N x (Pi.single i 1) = 2 * ⟪φ x, partialD i φ x⟫ := by
      rw [show N = fun x => ⟪φ x, φ x⟫ from rfl, fderiv_inner_axis dφ dφ, real_inner_comm (φ x)]; ring
    have eJ : fderiv ℝ J x (Pi.single i 1) = ⟪I * φ x, partialD i χ x⟫ + ⟪I * partialD i φ x, χ x⟫ := by
      rw [show J = fun x => ⟪I * φ x, χ x⟫ from rfl,
        fderiv_inner_axis (hI.differentiable one_ne_zero x) dχ, partialD_I_mul h1]
    have eH : fderiv ℝ H x (Pi.single i 1) = ℏ * (⟪I * φ x, partialD i χ x⟫ + ⟪I * partialD i φ x, χ x⟫) +
        k * ∑ a, 2 * ⟪partialD a φ x, partialD i (partialD a φ) x⟫ +
          g / 2 * (2 * N x * (2 * ⟪φ x, partialD i φ x⟫)) := by
      have p1 := (cJ.differentiable one_ne_zero x).hasFDerivAt.const_mul (ℏ : ℝ)
      have p2 := (HasFDerivAt.fun_sum (u := univ) fun a _ =>
        ((cK a).differentiable one_ne_zero x).hasFDerivAt).const_mul k
      have p3 := ((cN.differentiable one_ne_zero x).hasFDerivAt.pow 2).const_mul (g / 2)
      have p := ((p1.add p2).add p3).fderiv
      rw [show H = _ from rfl]
      refine (congrArg (fun L : Pos d →L[ℝ] ℝ => L (Pi.single i 1)) p).trans ?_
      simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
        nsmul_eq_mul, eJ, eK, eN]
      push_cast
      ring
    have ef : ∀ a, fderiv ℝ (f a) x (Pi.single a 1) =
        -k * (‖partialD a φ x‖ ^ 2 + ⟪partialD a (partialD a φ) x, φ x⟫ + 2 * (x i *
          (⟪partialD a φ x, partialD i (partialD a φ) x⟫ + ⟪partialD a (partialD a φ) x, partialD i φ x⟫))) +
        (if i = a then 1 else 0) * (-k * (2 * B a x) + (x i * fderiv ℝ H x (Pi.single a 1) + H x)) := by
      intro a
      have q1 := ((cA a).differentiable one_ne_zero x).hasFDerivAt
      have q2 := ((cc.mul (cB a)).differentiable one_ne_zero x).hasFDerivAt
      have q3 := ((cc.mul cH).differentiable one_ne_zero x).hasFDerivAt
      have q := (((q1.add (q2.const_mul 2)).const_mul (-k)).add
        (q3.const_mul (if a = i then (1 : ℝ) else 0))).fderiv
      refine (congrArg (fun L : Pos d →L[ℝ] ℝ => L (Pi.single a 1)) q).trans ?_
      have r2 : fderiv ℝ (fun x : Pos d => x i * B a x) x (Pi.single a 1) = _ :=
        fderiv_coord_mul ((cB a).differentiable one_ne_zero x) i a
      have r3 : fderiv ℝ (fun x : Pos d => x i * H x) x (Pi.single a 1) = _ :=
        fderiv_coord_mul (cH.differentiable one_ne_zero x) i a
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      rw [r2, r3, eA, eB]
      rcases eq_or_ne a i with rfl | hai
      · simp; ring
      · simp [hai, hai.symm]
    simp only [ef, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, eH]
    -- the equation, twice
    have g1 := inner_free h t x (φ x)
    have g2 := inner_free h t x (partialD i φ x)
    rw [show ψ t x = φ x from rfl, show deriv (fun s => ψ s x) t = χ x from rfl] at g1 g2
    rw [lap, sum_inner, ← hk] at g1 g2
    rw [real_inner_self_eq_norm_sq] at g1
    have g3 := inner_I_swap (φ x) (χ x)
    have g4 := inner_I_swap (partialD i φ x) (χ x)
    have g5 : B i x = ‖partialD i φ x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have g6 : N x = ‖φ x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have g7 : H x = ℏ * ⟪I * φ x, χ x⟫ + k * ∑ a, ‖partialD a φ x‖ ^ 2 + g / 2 * (‖φ x‖ ^ 2) ^ 2 := by
      simp only [H, J, g6, real_inner_self_eq_norm_sq]
    have g8 : ∑ a, -k * (‖partialD a φ x‖ ^ 2 + ⟪partialD a (partialD a φ) x, φ x⟫ + 2 * (x i *
          (⟪partialD a φ x, partialD i (partialD a φ) x⟫ + ⟪partialD a (partialD a φ) x, partialD i φ x⟫))) =
        -k * (∑ a, ‖partialD a φ x‖ ^ 2 + ∑ a, ⟪partialD a (partialD a φ) x, φ x⟫ + 2 * (x i *
          (∑ a, ⟪partialD a φ x, partialD i (partialD a φ) x⟫ +
            ∑ a, ⟪partialD a (partialD a φ) x, partialD i φ x⟫))) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    rw [g8, g5, g7, g6, ← mul_sum]
    simp only [R]
    rw [g3, g4]
    generalize ∑ a, ‖partialD a φ x‖ ^ 2 = s₁
    generalize ∑ a, ⟪partialD a (partialD a φ) x, φ x⟫ = s₂ at g1 ⊢
    generalize ∑ a, ⟪partialD a φ x, partialD i (partialD a φ) x⟫ = s₃
    generalize ∑ a, ⟪partialD a (partialD a φ) x, partialD i φ x⟫ = s₄ at g2 ⊢
    linear_combination (-1 : ℝ) * g1 - 2 * x i * g2
  have iR : Integrable R := by
    refine ((W (fun x => x i) (fun x => I * χ x) (partialD i φ) cx (continuous_const.mul ht.continuous)
      (h1' i).continuous (fun x => abs_coord_weight x i) (fun x => by rw [norm_I_mul]; exact hχb x)
        (hDb i)).add (W (fun x => x i) (fun x => I * φ x) (partialD i χ) cx hI.continuous
          (continuous_partialD ht i) (fun x => abs_coord_weight x i) hIb
            fun x => ((hb x).2.2 i).2.2)).congr (Eventually.of_forall fun x => ?_)
    simp only [R, Pi.add_apply]; ring
  have iD : Integrable fun x => ‖partialD i φ x‖ ^ 2 := by
    simpa only [one_mul, real_inner_self_eq_norm_sq] using W (fun _ => 1) _ _ continuous_const
      (h1' i).continuous (h1' i).continuous one (hDb i) (hDb i)
  have i4 : Integrable fun x => ‖φ x‖ ^ 4 := by
    refine (iN2 (fun _ => 1) continuous_const one).congr (Eventually.of_forall fun x => ?_)
    simp only [N, real_inner_self_eq_norm_sq]; ring
  have j1 : Integrable fun x => ℏ * R x - 2 * k * ‖partialD i φ x‖ ^ 2 :=
    (iR.const_mul _).sub (iD.const_mul _)
  have key := integral_div_eq_zero hf hfi (by simp only [hdiv]; exact j1.sub (i4.const_mul _))
  simp only [hdiv] at key
  rw [integral_sub j1 (i4.const_mul _), integral_sub (iR.const_mul _) (iD.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at key
  rw [axisKinetic, interaction, ← hk]
  linear_combination key

include h hd in
/-- **The current grows by the kinetic and the interaction energy**, `m Ṡᵢ = 2 Tᵢ + I`. -/
theorem hasDerivAt_outflow (t : ℝ) (i : Fin d) : HasDerivAt (fun t => outflow m (ψ t) i)
    ((2 * axisKinetic m (ψ t) i + interaction g (ψ t)) / m) t := by
  obtain ⟨C, r, hC, hr, hev⟩ := below h t
  have hb := hev.self_of_nhds
  have hr2 : (2 : ℝ) ≤ r := le_trans (by exact_mod_cast hd) hr.le
  have cx : Continuous fun x : Pos d => x i := continuous_apply i
  obtain ⟨-, h1, h1', ht⟩ := wave_facts h t
  have cI : ∀ {u : Pos d → ℂ}, Continuous u → Continuous fun x => I * u x := fun hu =>
    continuous_const.mul hu
  have i0 : Integrable fun x => x i * ⟪I * ψ t x, partialD i (ψ t) x⟫ :=
    weighted_integrable (p := fun x => x i) hC hr hr2 cx (cI h1.continuous) (h1' i).continuous
      (fun x => abs_coord_weight x i) (fun x => by rw [norm_I_mul]; exact (hb x).1)
        fun x => ((hb x).2.2 i).1
  have b0 : ∀ s, Below ψ C r s → ∀ x, |x i * (⟪I * deriv (fun s => ψ s x) s, partialD i (ψ s) x⟫ +
      ⟪I * ψ s x, partialD i (fun y => deriv (fun s => ψ s y) s) x⟫)| ≤ 2 * C ^ 2 * falloff r x :=
    fun s hs x => by
      have q1 := weighted_bound (u := I * deriv (fun s => ψ s x) s) (w := partialD i (ψ s) x) hC hr2
        (abs_coord_weight x i) (by rw [norm_I_mul]; exact (hs x).2.1) ((hs x).2.2 i).1
      have q2 := weighted_bound (u := I * ψ s x) (w := partialD i (fun y => deriv (fun s => ψ s y) s) x)
        hC hr2 (abs_coord_weight x i) (by rw [norm_I_mul]; exact (hs x).1) ((hs x).2.2 i).2.2
      rw [mul_add]
      exact (abs_add_le _ _).trans ((add_le_add q1 q2).trans (le_of_eq (by ring)))
  have d0 : ∀ s x, HasDerivAt (fun s => x i * ⟪I * ψ s x, partialD i (ψ s) x⟫)
      (x i * (⟪I * deriv (fun s => ψ s x) s, partialD i (ψ s) x⟫ +
        ⟪I * ψ s x, partialD i (fun y => deriv (fun s => ψ s y) s) x⟫)) s := fun s x => by
    have a1 := hasDerivAt_time h.smooth s x
    rw [← a1.deriv] at a1
    have a2 := hasDerivAt_partialD h.smooth s x i
    exact (((a1.const_mul I).inner ℝ a2).const_mul (x i)).congr_deriv (by ring)
  have main := hasDerivAt_integral_of_falloff
    (F := fun s x => x i * ⟪I * ψ s x, partialD i (ψ s) x⟫)
    (F' := fun s x => x i * (⟪I * deriv (fun s => ψ s x) s, partialD i (ψ s) x⟫ +
      ⟪I * ψ s x, partialD i (fun y => deriv (fun s => ψ s y) s) x⟫)) hev hr
    (fun s => cx.mul ((cI (wave_facts h s).2.1.continuous).inner ((wave_facts h s).2.2.1 i).continuous))
    i0 (cx.mul (((cI ht.continuous).inner (h1' i).continuous).add
      ((cI h1.continuous).inner (continuous_partialD ht i)))) b0 d0
  refine (main.const_mul (ℏ / m)).congr_deriv ?_
  rw [← integral_outflow_deriv h hd]
  ring

end Solution

end PhyslibColdAtoms.GrossPitaevskii
