/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PhyslibColdAtoms.TimeOfFlight.FreeWave

/-!
# A long flight shows the momentum distribution

## Overview

An atom with wave number density `|𝓕 ψ₀(w)|²`, `w = p/h`, is found after a flight of time `t` near
`x = ½ t² g + L w`, where `L = ht/m` (`reach`) is how far a wave number of one goes. Up to a phase and
the magnification `L`, the wave at time `t` is **exactly** the Fourier transform of `ψ₀` times the
phase factor `chirp L y = e^{iπ|y|²/L}`. That factor is close to one when `L` is large compared with the square of the
size of the source, and this gives the error at a finite time.

## Key results

* `norm_sq_wave_eq` : `Lᵈ |Ψ(½ t² g + L w, t)|² = |𝓕(chirp L · ψ₀)(w)|²`, at every `t > 0`.
* `norm_fourier_chirp_sub_le` : at every `w` the amplitude is off by at most `(π/L) ∫ |y|² |ψ₀|`.
* `far_field_error` : **the picture against the momentum distribution**. The integral over all
  positions of `| |Ψ(x,t)|² - |𝓕 ψ₀((x - ½ t² g)/L)|²/Lᵈ |` is at most
  `(m/ħt) (∫ |ψ₀|²)^{1/2} (∫ |y|⁴ |ψ₀|²)^{1/2}`. `far_field_error_gas` is the same for a gas with `Nⱼ`
  atoms in each wave `ψⱼ`.
* `tendsto_far_field` : without the fourth moment the integral still tends to zero.
* `integral_norm_sq_wave` : the number of atoms is conserved.

`fourier_toLp_ae` and `integral_norm_sq_fourier` are Plancherel's theorem for a function that is
integrable and square integrable, in terms of the Fourier integral itself.

## Hypotheses

No interactions during the flight. `ψ₀` and `𝓕 ψ₀` are integrable, and `ψ₀` is square integrable.
-/

namespace PhyslibColdAtoms.TimeOfFlight

open MeasureTheory Filter Topology Complex FourierTransform
open scoped Real RealInnerProductSpace ENNReal ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## A. Plancherel's theorem for the Fourier integral -/

theorem continuous_fourier {f : V → ℂ} (h1 : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h1

/-- For a function that is integrable and square integrable, the Fourier transform on `L²` is the
Fourier integral. -/
theorem fourier_toLp_ae {f : V → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourier h1).locallyIntegrable fun g hg hs => ?_
  -- a real test function as a complex Schwartz function
  have hs' : HasCompactSupport fun x => (g x : ℂ) := hs.comp_left (g := fun r : ℝ => (r : ℂ)) ofReal_zero
  have hg' : ContDiff ℝ ∞ fun x => (g x : ℂ) := ofRealCLM.contDiff.comp hg
  let G : SchwartzMap V ℂ := hs'.toSchwartzMap hg'
  have hG : ∀ x, G x = (g x : ℂ) := fun x => rfl
  have e1 : ∫ x, g x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure V)) x =
      Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure V)) G := by
    rw [Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hG, real_smul, smul_eq_mul])
  have e2 : Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure V)) G =
      ∫ x, (𝓕 G) x • f x := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have hflip : (innerₗ V).flip = innerₗ V := by
    ext a b; exact real_inner_comm a b
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure V))
    (ν := (volume : Measure V)) (L := innerₗ V) Real.continuous_fourierChar
    (by exact continuous_inner) (G.integrable (μ := volume)) h1
  rw [hflip] at key
  rw [e1, e2, SchwartzMap.fourier_coe]
  refine Eq.trans key (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [hG, real_smul, smul_eq_mul]
  rfl

theorem memLp_fourier {f : V → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (memLp_congr_ae (fourier_toLp_ae h1 h2)).1 (Lp.memLp _)

/-- The norm of a square integrable function, as an integral. -/
theorem integral_norm_sq_Lp (F : Lp ℂ 2 (volume : Measure V)) : ∫ x, ‖F x‖ ^ 2 = ‖F‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) F F
  simp only [inner_self_eq_norm_sq_to_K] at h
  have e : ∫ x, ((‖F x‖ : ℂ)) ^ 2 = ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp
  have h' : ((‖F‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖F x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← e]; push_cast; exact h
  exact (ofReal_injective h').symm

/-- **Plancherel**: `∫ |𝓕 f|² = ∫ |f|²`. -/
theorem integral_norm_sq_fourier {f : V → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ w, ‖𝓕 f w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have a := integral_norm_sq_Lp (𝓕 (h2.toLp f))
  have b := integral_norm_sq_Lp (h2.toLp f)
  rw [Lp.norm_fourier_eq, ← b] at a
  have c : ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure V)) x‖ ^ 2 = ∫ w, ‖𝓕 f w‖ ^ 2 :=
    integral_congr_ae (by filter_upwards [fourier_toLp_ae h1 h2] with x hx; rw [hx])
  rw [← c, a]
  exact integral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx; rw [hx])

/-! ## B. The wave after the flight is a Fourier transform -/

/-- The distance `ht/m` that a wave number of one goes in the time `t`. -/
noncomputable def reach (ħ m t : ℝ) : ℝ := 2 * π * ħ * t / m

theorem reach_pos {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) : 0 < reach ħ m t := by
  unfold reach; positivity

/-- The phase factor `e^{iπ|y|²/L}`. -/
noncomputable def chirp (L : ℝ) (y : V) : ℂ := cexp (I * (π * ‖y‖ ^ 2 / L : ℝ))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_chirp (L : ℝ) (y : V) : ‖chirp L y‖ = 1 := by
  rw [chirp, mul_comm]; exact norm_exp_ofReal_mul_I _

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_chirp (L : ℝ) : Continuous (chirp L : V → ℂ) := by unfold chirp; fun_prop

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_chirp_sub_one_le {L : ℝ} (hL : 0 < L) (y : V) : ‖chirp L y - 1‖ ≤ π / L * ‖y‖ ^ 2 := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (by positivity)]; ring

theorem integrable_chirp {f : V → ℂ} (h1 : Integrable f) (L : ℝ) :
    Integrable fun y => chirp L y * f y :=
  h1.bdd_mul (continuous_chirp L).aestronglyMeasurable
    (Eventually.of_forall fun y => (norm_chirp L y).le)

theorem memLp_chirp {f : V → ℂ} (h2 : MemLp f 2) (L : ℝ) : MemLp (fun y => chirp L y * f y) 2 :=
  h2.of_le ((continuous_chirp L).aestronglyMeasurable.mul h2.aestronglyMeasurable)
    (Eventually.of_forall fun y => by rw [norm_mul, norm_chirp, one_mul])

/-- **The density after a flight is the momentum density of `chirp L · ψ₀`**, magnified by `L = ht/m`
and moved by `½ t² g`. This is exact at every `t > 0`. -/
theorem norm_sq_wave_eq {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
    (h1 : Integrable ψ₀) (hF : Integrable (𝓕 ψ₀)) (w : V) :
    reach ħ m t ^ Module.finrank ℝ V *
        ‖wave ħ m g (𝓕 ψ₀) ((t ^ 2 / 2) • g + reach ħ m t • w) t‖ ^ 2 =
      ‖𝓕 (fun y => chirp (reach ħ m t) y * ψ₀ y) w‖ ^ 2 := by
  have hL := reach_pos hħ hm ht
  rw [norm_wave_gravity, add_sub_cancel_left, wave_eq_fresnel hħ hm ht h1 hF]
  have hpre : ‖(m / (2 * π * I * ħ * t) : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ)‖ ^ 2 =
      (reach ħ m t ^ Module.finrank ℝ V)⁻¹ := by
    have e1 : ‖(m / (2 * π * I * ħ * t) : ℂ)‖ = (reach ħ m t)⁻¹ := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, norm_real,
        norm_real, Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hħ.le, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg Real.pi_pos.le, reach, Complex.norm_ofNat, mul_one, inv_div]
    have e2 : (Module.finrank ℝ V / 2 : ℂ) = ((Module.finrank ℝ V / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e2, norm_cpow_real, e1, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hL).le]
    push_cast
    rw [div_mul_cancel₀ _ (two_ne_zero), Real.rpow_natCast, inv_pow]
  have hint : ∫ y, cexp (I * (m * ‖reach ħ m t • w - y‖ ^ 2 / (2 * ħ * t) : ℝ)) * ψ₀ y =
      cexp (I * (π * reach ħ m t * ‖w‖ ^ 2 : ℝ)) *
        𝓕 (fun y => chirp (reach ħ m t) y * ψ₀ y) w := by
    rw [Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, chirp]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    have e3 : m * ‖reach ħ m t • w - y‖ ^ 2 / (2 * ħ * t) =
        π * reach ħ m t * ‖w‖ ^ 2 + -2 * π * ⟪y, w⟫ + π * ‖y‖ ^ 2 / reach ħ m t := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hL.le, inner_smul_left, real_inner_comm,
        conj_trivial, reach]
      have := Real.pi_pos
      field_simp
      ring
    rw [e3]; push_cast; ring
  rw [hint, norm_mul, norm_mul, mul_pow, mul_pow, hpre, mul_comm I, norm_exp_ofReal_mul_I]
  have := (pow_pos hL (Module.finrank ℝ V)).ne'
  field_simp

/-! ## C. The error at a finite time -/

/-- **Amplitudes.** At every `w` the transform with the phase factor differs from the momentum
amplitude by at most `(π/L) ∫ |y|² |ψ₀|`. -/
theorem norm_fourier_chirp_sub_le {L : ℝ} (hL : 0 < L) {ψ₀ : V → ℂ} (h1 : Integrable ψ₀)
    (hm2 : Integrable fun y => ‖y‖ ^ 2 * ‖ψ₀ y‖) (w : V) :
    ‖𝓕 (fun y => chirp L y * ψ₀ y) w - 𝓕 ψ₀ w‖ ≤ π / L * ∫ y, ‖y‖ ^ 2 * ‖ψ₀ y‖ := by
  have e : 𝓕 (fun y => chirp L y * ψ₀ y) w - 𝓕 ψ₀ w =
      ∫ y, cexp ((↑(-2 * π * ⟪y, w⟫) * I)) * ((chirp L y - 1) * ψ₀ y) := by
    have hc : AEStronglyMeasurable (fun y : V => cexp ((↑(-2 * π * ⟪y, w⟫) * I))) volume :=
      (by fun_prop : Continuous fun y : V => cexp ((↑(-2 * π * ⟪y, w⟫) * I))).aestronglyMeasurable
    have hb : ∀ᵐ y : V, ‖cexp ((↑(-2 * π * ⟪y, w⟫) * I))‖ ≤ 1 :=
      Eventually.of_forall fun y => (norm_exp_ofReal_mul_I _).le
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_sub]
    · exact integral_congr_ae (Eventually.of_forall fun y => by simp only [smul_eq_mul]; ring)
    · exact (integrable_chirp h1 L).bdd_mul hc hb
    · exact h1.bdd_mul hc hb
  rw [e, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hm2.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_chirp_sub_one_le hL y) (norm_nonneg _)

/-- Cauchy-Schwarz for the norms of two square integrable functions. -/
private theorem integral_mul_norm_le {f h : V → ℂ} (hf : MemLp f 2) (hh : MemLp h 2) :
    ∫ x, ‖f x‖ * ‖h x‖ ≤ √(∫ x, ‖f x‖ ^ 2) * √(∫ x, ‖h x‖ ^ 2) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure V)) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (Eventually.of_forall fun x => norm_nonneg (f x))
    (Eventually.of_forall fun x => norm_nonneg (h x)) (by simpa using hf.norm) (by simpa using hh.norm)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_ofNat] using this

/-- Two square integrable amplitudes have densities that differ by at most
`‖f - h‖ (‖f‖ + ‖h‖)`. -/
private theorem integral_abs_sq_sub_le {f h : V → ℂ} (hf : MemLp f 2) (hh : MemLp h 2) :
    ∫ x, |‖f x‖ ^ 2 - ‖h x‖ ^ 2| ≤
      √(∫ x, ‖f x - h x‖ ^ 2) * (√(∫ x, ‖f x‖ ^ 2) + √(∫ x, ‖h x‖ ^ 2)) := by
  have hd : MemLp (fun x => f x - h x) 2 := hf.sub hh
  have i1 : Integrable fun x => ‖f x - h x‖ * ‖f x‖ := hd.norm.integrable_mul hf.norm
  have i2 : Integrable fun x => ‖f x - h x‖ * ‖h x‖ := hd.norm.integrable_mul hh.norm
  calc ∫ x, |‖f x‖ ^ 2 - ‖h x‖ ^ 2| ≤ ∫ x, (‖f x - h x‖ * ‖f x‖ + ‖f x - h x‖ * ‖h x‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (i1.add i2)
          (Eventually.of_forall fun x => ?_)
        simp only
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm, ← mul_add]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    _ = _ := integral_add i1 i2
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (integral_mul_norm_le hd hf) (integral_mul_norm_le hd hh)

/-- The density that the momentum distribution alone would give after the time `t`. -/
noncomputable def farField (ħ m : ℝ) (g : V) (ψ₀ : V → ℂ) (x : V) (t : ℝ) : ℝ :=
  (reach ħ m t ^ Module.finrank ℝ V)⁻¹ * ‖𝓕 ψ₀ ((reach ħ m t)⁻¹ • (x - (t ^ 2 / 2) • g))‖ ^ 2

/-- Integrals over the picture as integrals over the wave number. -/
private theorem integral_picture {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V)
    (G : V → ℝ) : ∫ x, (reach ħ m t ^ Module.finrank ℝ V)⁻¹ *
      G ((reach ħ m t)⁻¹ • (x - (t ^ 2 / 2) • g)) = ∫ w, G w := by
  have hL := reach_pos hħ hm ht
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => G ((reach ħ m t)⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg _ _ hL.le, smul_eq_mul, inv_mul_cancel_left₀]
  exact (pow_pos hL _).ne'

private theorem density_eq {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
    (h1 : Integrable ψ₀) (hF : Integrable (𝓕 ψ₀)) (x : V) :
    ‖wave ħ m g (𝓕 ψ₀) x t‖ ^ 2 = (reach ħ m t ^ Module.finrank ℝ V)⁻¹ *
      ‖𝓕 (fun y => chirp (reach ħ m t) y * ψ₀ y) ((reach ħ m t)⁻¹ • (x - (t ^ 2 / 2) • g))‖ ^ 2 := by
  have hL := reach_pos hħ hm ht
  rw [← norm_sq_wave_eq hħ hm ht g h1 hF, inv_mul_cancel_left₀ (pow_pos hL _).ne',
    smul_inv_smul₀ hL.ne', add_sub_cancel]

/-- **The number of atoms is conserved**: `∫ |Ψ(x,t)|² dx = ∫ |ψ₀|²`. -/
theorem integral_norm_sq_wave {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
    (h1 : Integrable ψ₀) (h2 : MemLp ψ₀ 2) (hF : Integrable (𝓕 ψ₀)) :
    ∫ x, ‖wave ħ m g (𝓕 ψ₀) x t‖ ^ 2 = ∫ y, ‖ψ₀ y‖ ^ 2 := by
  simp_rw [density_eq hħ hm ht g h1 hF]
  rw [integral_picture hħ hm ht g fun w => ‖𝓕 (fun y => chirp (reach ħ m t) y * ψ₀ y) w‖ ^ 2,
    integral_norm_sq_fourier (integrable_chirp h1 _) (memLp_chirp h2 _)]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only [norm_mul, norm_chirp, one_mul])

/-- The error in terms of how far the phase factor is from one over the source. -/
theorem far_field_error_chirp {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V)
    {ψ₀ : V → ℂ} (h1 : Integrable ψ₀) (h2 : MemLp ψ₀ 2) (hF : Integrable (𝓕 ψ₀)) :
    ∫ x, |‖wave ħ m g (𝓕 ψ₀) x t‖ ^ 2 - farField ħ m g ψ₀ x t| ≤
      2 * √(∫ y, ‖(chirp (reach ħ m t) y - 1) * ψ₀ y‖ ^ 2) * √(∫ y, ‖ψ₀ y‖ ^ 2) := by
  have hL := reach_pos hħ hm ht
  set L := reach ħ m t with hLdef
  have c1 := integrable_chirp h1 L
  have c2 := memLp_chirp h2 L
  have e1 : ∀ x, |‖wave ħ m g (𝓕 ψ₀) x t‖ ^ 2 - farField ħ m g ψ₀ x t| =
      (L ^ Module.finrank ℝ V)⁻¹ * (fun w => |‖𝓕 (fun y => chirp L y * ψ₀ y) w‖ ^ 2 - ‖𝓕 ψ₀ w‖ ^ 2|)
        (L⁻¹ • (x - (t ^ 2 / 2) • g)) := fun x => by
    rw [density_eq hħ hm ht g h1 hF, farField, ← hLdef, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 (pow_pos hL _))]
  have e0 := integral_picture hħ hm ht g
    fun w => |‖𝓕 (fun y => chirp L y * ψ₀ y) w‖ ^ 2 - ‖𝓕 ψ₀ w‖ ^ 2|
  rw [← hLdef] at e0
  rw [integral_congr_ae (Eventually.of_forall e1), e0]
  refine (integral_abs_sq_sub_le (memLp_fourier c1 c2) (memLp_fourier h1 h2)).trans (le_of_eq ?_)
  have e2 : ∀ w, 𝓕 (fun y => chirp L y * ψ₀ y) w - 𝓕 ψ₀ w =
      𝓕 (fun y => (chirp L y - 1) * ψ₀ y) w := fun w => by
    have hc : Continuous fun y : V => cexp ((↑(-2 * π * ⟪y, w⟫) * I)) := by fun_prop
    have hb : ∀ᵐ y : V, ‖cexp ((↑(-2 * π * ⟪y, w⟫) * I))‖ ≤ 1 :=
      Eventually.of_forall fun y => (norm_exp_ofReal_mul_I _).le
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    simp only [smul_eq_mul]
    rw [← integral_sub (c1.bdd_mul hc.aestronglyMeasurable hb) (h1.bdd_mul hc.aestronglyMeasurable hb)]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have d1 : Integrable fun y => (chirp L y - 1) * ψ₀ y :=
    (c1.sub h1).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have d2 : MemLp (fun y => (chirp L y - 1) * ψ₀ y) 2 :=
    (c2.sub h2).ae_eq (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  simp_rw [e2]
  rw [integral_norm_sq_fourier d1 d2, integral_norm_sq_fourier c1 c2, integral_norm_sq_fourier h1 h2]
  simp only [norm_mul, norm_chirp, one_mul]
  ring

/-- **A long flight shows the momentum distribution.** Summed over all positions, the density at time
`t` differs from the magnified momentum density by at most
`(m/ħt) (∫ |ψ₀|²)^{1/2} (∫ |y|⁴ |ψ₀|²)^{1/2}`. For one atom in a source of size `s` that is of the
order of `m s²/ħt`. -/
theorem far_field_error {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V)
    {ψ₀ : V → ℂ} (h1 : Integrable ψ₀) (h2 : MemLp ψ₀ 2) (hF : Integrable (𝓕 ψ₀))
    (h4 : Integrable fun y => ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2) :
    ∫ x, |‖wave ħ m g (𝓕 ψ₀) x t‖ ^ 2 - farField ħ m g ψ₀ x t| ≤
      m / (ħ * t) * √(∫ y, ‖ψ₀ y‖ ^ 2) * √(∫ y, ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2) := by
  have hL := reach_pos hħ hm ht
  refine (far_field_error_chirp hħ hm ht g h1 h2 hF).trans ?_
  have hle : ∫ y, ‖(chirp (reach ħ m t) y - 1) * ψ₀ y‖ ^ 2 ≤
      (π / reach ħ m t) ^ 2 * ∫ y, ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) (h4.const_mul _)
      (Eventually.of_forall fun y => ?_)
    simp only
    rw [norm_mul, mul_pow]
    calc ‖chirp (reach ħ m t) y - 1‖ ^ 2 * ‖ψ₀ y‖ ^ 2 ≤
          (π / reach ħ m t * ‖y‖ ^ 2) ^ 2 * ‖ψ₀ y‖ ^ 2 := by
          gcongr; exact norm_chirp_sub_one_le hL y
      _ = _ := by ring
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hs
  have e : m / (ħ * t) = 2 * (π / reach ħ m t) := by
    have := Real.pi_pos
    rw [reach]; field_simp
  rw [e]
  calc _ ≤ 2 * (π / reach ħ m t * √(∫ y, ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2)) * √(∫ y, ‖ψ₀ y‖ ^ 2) := by gcongr
    _ = _ := by ring

/-- The same for a gas: `N j` atoms in the wave `ψ j`, with no interactions. The errors add up. -/
theorem far_field_error_gas {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V)
    {J : Type*} (s : Finset J) {N : J → ℝ} (hN : ∀ j, 0 ≤ N j) {ψ : J → V → ℂ}
    (h1 : ∀ j, Integrable (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2) (hF : ∀ j, Integrable (𝓕 (ψ j)))
    (h4 : ∀ j, Integrable fun y => ‖y‖ ^ 4 * ‖ψ j y‖ ^ 2) :
    ∫ x, |∑ j ∈ s, N j * ‖wave ħ m g (𝓕 (ψ j)) x t‖ ^ 2 - ∑ j ∈ s, N j * farField ħ m g (ψ j) x t| ≤
      m / (ħ * t) * ∑ j ∈ s, N j * (√(∫ y, ‖ψ j y‖ ^ 2) * √(∫ y, ‖y‖ ^ 4 * ‖ψ j y‖ ^ 2)) := by
  have hi : ∀ j, Integrable fun x => |‖wave ħ m g (𝓕 (ψ j)) x t‖ ^ 2 - farField ħ m g (ψ j) x t| := by
    intro j
    have hL := (reach_pos hħ hm ht).ne'
    have a : ∀ {f : V → ℂ}, MemLp f 2 → Integrable fun x : V =>
        (reach ħ m t ^ Module.finrank ℝ V)⁻¹ * ‖f ((reach ħ m t)⁻¹ • (x - (t ^ 2 / 2) • g))‖ ^ 2 :=
      fun {f} hf => (((integrable_comp_smul_iff volume (fun w => ‖f w‖ ^ 2) (inv_ne_zero hL)).2
        (by simpa using hf.integrable_norm_pow two_ne_zero)).comp_sub_right _).const_mul _
    refine ((a (memLp_fourier (integrable_chirp (h1 j) (reach ħ m t)) (memLp_chirp (h2 j) _))).sub
      (a (memLp_fourier (h1 j) (h2 j)))).abs.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [density_eq hħ hm ht g (h1 j) (hF j), farField]
  calc _ ≤ ∫ x, ∑ j ∈ s, N j * |‖wave ħ m g (𝓕 (ψ j)) x t‖ ^ 2 - farField ħ m g (ψ j) x t| := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (integrable_finsetSum _ fun j _ => (hi j).const_mul _) (Eventually.of_forall fun x => ?_)
        simp only
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [← mul_sub, abs_mul, abs_of_nonneg (hN j)]
    _ = ∑ j ∈ s, N j * ∫ x, |‖wave ħ m g (𝓕 (ψ j)) x t‖ ^ 2 - farField ħ m g (ψ j) x t| := by
        rw [integral_finsetSum _ fun j _ => (hi j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        refine (mul_le_mul_of_nonneg_left (far_field_error hħ hm ht g (h1 j) (h2 j) (hF j) (h4 j))
          (hN j)).trans (le_of_eq (by ring))

/-- **The limit of long flights** needs no fourth moment: the difference, summed over all positions,
tends to zero. -/
theorem tendsto_far_field {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (g : V) {ψ₀ : V → ℂ}
    (h1 : Integrable ψ₀) (h2 : MemLp ψ₀ 2) (hF : Integrable (𝓕 ψ₀)) :
    Tendsto (fun t => ∫ x, |‖wave ħ m g (𝓕 ψ₀) x t‖ ^ 2 - farField ħ m g ψ₀ x t|) atTop (𝓝 0) := by
  have hsq : Integrable fun y => ‖ψ₀ y‖ ^ 2 := by simpa using h2.integrable_norm_pow two_ne_zero
  have hr : Tendsto (fun t => (reach ħ m t)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have hp : 0 < 2 * π * ħ / m := by have := Real.pi_pos; positivity
    exact (tendsto_id.const_mul_atTop hp).congr fun t => by simp only [reach, id_eq]; ring
  have hint : Tendsto (fun t => ∫ y, ‖(chirp (reach ħ m t) y - 1) * ψ₀ y‖ ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _y : V, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 4 * ‖ψ₀ y‖ ^ 2) ?_ ?_
      (hsq.const_mul 4) ?_
    · exact Eventually.of_forall fun t => (((continuous_chirp _).sub
        continuous_const).aestronglyMeasurable.mul h1.aestronglyMeasurable).norm.pow 2
    · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have h3 : ‖chirp (reach ħ m t) y - 1‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_chirp, norm_one]; norm_num
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖ψ₀ y‖)]
    · refine Eventually.of_forall fun y => ?_
      have hc : Continuous fun r : ℝ => ‖(cexp (I * (π * ‖y‖ ^ 2 * r : ℝ)) - 1) * ψ₀ y‖ ^ 2 := by
        fun_prop
      have := (hc.tendsto 0).comp hr
      simp only [mul_zero, ofReal_zero, Complex.exp_zero, sub_self, zero_mul, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
      exact this.congr fun t => by simp only [Function.comp, chirp, div_eq_mul_inv]
  have hlim : Tendsto (fun t => 2 * √(∫ y, ‖(chirp (reach ħ m t) y - 1) * ψ₀ y‖ ^ 2) *
      √(∫ y, ‖ψ₀ y‖ ^ 2)) atTop (𝓝 0) := by
    have := ((hint.sqrt).const_mul 2).mul_const √(∫ y, ‖ψ₀ y‖ ^ 2)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => integral_nonneg fun x => abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact far_field_error_chirp hħ hm ht g h1 h2 hF

end PhyslibColdAtoms.TimeOfFlight
