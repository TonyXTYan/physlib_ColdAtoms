/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.ScatteredWave
import PhyslibColdAtoms.TimeOfFlight.FarField
import PhyslibQuantumMechanics.Dynamics.BraggPulse

/-!
# Wave packets in a potential: how much is not an s-wave

## Overview

The relative motion of two atoms is a square-integrable function `φ k` of the relative wave vector,
in turns per length. The kinetic energy multiplies it by a phase `e^{-iω(k)t}`; the potential `W`
multiplies its Fourier transform, the function of the distance vector `r`. All results hold to all
orders in the potential, for every packet, and with **every** partial wave included.

## Key results

* `norm_potentialOp_free_le` : if the free wave vanishes at `r = 0` at all times, the potential does
  at most `2π ∫|k||φ|dk · (∫W²|r|²dr)^{1/2}` to it.
* `norm_scattered_le_of_odd` : **fermions stop colliding.** For an odd packet the scattered wave has
  at most the norm `(t/ħ)` times that, and for wave vectors up to `q` this is of order `q`
  (`norm_scattered_le_of_odd_of_le`). No partial wave is left out.
* `norm_scattered_le` : without the symmetry it is at most `(t/ħ)∫|φ|dk·(∫W²dr)^{1/2}`.
* `norm_anisotropy_le` : **the scattered wave of any packet is even over all directions** up to
  `(t/ħ) 4π ∫|k||φ|dk · (∫W²|r|²dr)^{1/2}`; this one number bounds the p-wave, the d-wave and all
  higher waves together.

## Hypotheses

The potential is measurable and bounded, with a finite `∫W²|r|²`; its tail may be long, as `1/r⁶`.
A hard core is not covered; for sharp momenta `HigherWaves` has a bound that does not depend on
the height of the potential. The bounds grow with the time, because a packet that stays at the
potential keeps scattering.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter FourierTransform
open PhyslibQuantumMechanics.Bragg PhyslibColdAtoms.TimeOfFlight
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

variable (S) in
/-- Wave packets: square-integrable functions of the wave vector. -/
noncomputable abbrev Packet := Lp ℂ 2 (volume : Measure S)

/-! ## A. Multiplication by a bounded function -/

lemma memLp_mul_packet {m : S → ℂ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, ‖m x‖ ≤ C)
    (f : Packet S) : MemLp (fun x => m x * f x) 2 (volume : Measure S) :=
  (Lp.memLp f).of_le_mul (c := C) (hm.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

lemma norm_sq_packet (f : Packet S) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K] at h
  have e : ∫ x, ((‖f x‖ : ℂ)) ^ 2 = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp
  have h' : ((‖f‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← e]; push_cast; exact h
  exact Complex.ofReal_injective h'

lemma norm_packet_le_of_ae {f g : Packet S} {C : ℝ} (h : ∀ᵐ x, ‖f x‖ ≤ C * ‖g x‖) :
    ‖f‖ ≤ C * ‖g‖ := Lp.norm_le_mul_norm_of_ae_le_mul h

/-- Multiplication by a bounded function. -/
noncomputable def mulBy (m : S → ℂ) (hm : Measurable m) (C : ℝ) (hC : ∀ x, ‖m x‖ ≤ C) :
    Packet S →L[ℂ] Packet S :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_packet hm hC f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    |C| fun f => by
      refine norm_packet_le_of_ae ?_
      filter_upwards [(memLp_mul_packet hm hC f).coeFn_toLp] with x hx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) (norm_nonneg _)

lemma coeFn_mulBy {m : S → ℂ} (hm : Measurable m) {C : ℝ} (hC : ∀ x, ‖m x‖ ≤ C) (f : Packet S) :
    mulBy m hm C hC f =ᵐ[volume] fun x => m x * f x :=
  (memLp_mul_packet hm hC f).coeFn_toLp

/-! ## B. Free motion -/

/-- The phase `e^{-iω(k)t}`. -/
noncomputable def freePhase (ω : S → ℝ) (t : ℝ) (k : S) : ℂ := ph (-(ω k * t))

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
lemma measurable_freePhase {ω : S → ℝ} (hω : Measurable ω) (t : ℝ) : Measurable (freePhase ω t) := by
  unfold freePhase ph
  fun_prop

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] in
lemma norm_freePhase (ω : S → ℝ) (t : ℝ) (k : S) : ‖freePhase ω t k‖ ≤ 1 := (norm_ph _).le

/-- Free motion for the time `t`: every wave vector turns its phase with its own frequency. -/
noncomputable def freeMotion (ω : S → ℝ) (hω : Measurable ω) (t : ℝ) : Packet S ≃ₗᵢ[ℂ] Packet S where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (mulBy (freePhase ω t) (measurable_freePhase hω t) 1 (norm_freePhase ω t) :
      Packet S →ₗ[ℂ] Packet S)
    (mulBy (freePhase ω (-t)) (measurable_freePhase hω (-t)) 1 (norm_freePhase ω (-t)) :
      Packet S →ₗ[ℂ] Packet S)
    (LinearMap.ext fun f => by
      refine Lp.ext ?_
      have h1 := coeFn_mulBy (measurable_freePhase hω (-t)) (norm_freePhase ω (-t)) f
      filter_upwards [coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t)
        (mulBy (freePhase ω (-t)) (measurable_freePhase hω (-t)) 1 (norm_freePhase ω (-t)) f), h1]
        with x hx hx1
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      rw [hx, hx1, ← mul_assoc, freePhase, freePhase, ← ph_add]
      simp)
    (LinearMap.ext fun f => by
      refine Lp.ext ?_
      have h1 := coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t) f
      filter_upwards [coeFn_mulBy (measurable_freePhase hω (-t)) (norm_freePhase ω (-t))
        (mulBy (freePhase ω t) (measurable_freePhase hω t) 1 (norm_freePhase ω t) f), h1]
        with x hx hx1
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.id_apply]
      rw [hx, hx1, ← mul_assoc, freePhase, freePhase, ← ph_add]
      simp)
  norm_map' f := by
    have h1 := coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t) f
    have h2 : ‖mulBy (freePhase ω t) (measurable_freePhase hω t) 1 (norm_freePhase ω t) f‖ ^ 2 =
        ‖f‖ ^ 2 := by
      rw [norm_sq_packet, norm_sq_packet]
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx
      rw [hx, norm_mul, freePhase, norm_ph, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

lemma coeFn_freeMotion {ω : S → ℝ} (hω : Measurable ω) (t : ℝ) (f : Packet S) :
    freeMotion ω hω t f =ᵐ[volume] fun k => freePhase ω t k * f k :=
  coeFn_mulBy (measurable_freePhase hω t) (norm_freePhase ω t) f

/-- The free motion of a packet is continuous in time. -/
lemma continuous_freeMotion {ω : S → ℝ} (hω : Measurable ω) (f : Packet S) :
    Continuous fun t => freeMotion ω hω t f := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : ∀ k, Continuous fun s => freePhase ω s k := fun k => by unfold freePhase ph; fun_prop
  have hi4 : Integrable (fun k => 4 * ‖f k‖ ^ 2) (volume : Measure S) :=
    ((Lp.memLp f).integrable_norm_pow (by norm_num)).const_mul 4
  have hm4 : ∀ s, AEStronglyMeasurable (fun k => ‖(freePhase ω s k - freePhase ω t k) * f k‖ ^ 2)
      (volume : Measure S) := fun s =>
    ((((measurable_freePhase hω s).sub (measurable_freePhase hω t)).aestronglyMeasurable.mul
        (Lp.memLp f).aestronglyMeasurable).norm).pow 2
  have h1 : ∀ s, ‖freeMotion ω hω s f - freeMotion ω hω t f‖ ^ 2 =
      ∫ k, ‖(freePhase ω s k - freePhase ω t k) * f k‖ ^ 2 := fun s => by
    rw [norm_sq_packet]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (freeMotion ω hω s f) (freeMotion ω hω t f),
      coeFn_freeMotion hω s f, coeFn_freeMotion hω t f] with k h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, sub_mul]
  have h2 : Tendsto (fun s => ‖freeMotion ω hω s f - freeMotion ω hω t f‖ ^ 2) (𝓝 t) (𝓝 0) := by
    simp only [h1]
    have h3 : (0 : ℝ) = ∫ k, ‖(freePhase ω t k - freePhase ω t k) * f k‖ ^ 2 := by simp
    rw [h3]
    refine tendsto_integral_filter_of_dominated_convergence (fun k => 4 * ‖f k‖ ^ 2)
      (Eventually.of_forall hm4) (Eventually.of_forall fun s => ae_of_all _ fun k => ?_)
      hi4 (ae_of_all _ fun k => ?_)
    · rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      have h4 : ‖freePhase ω s k - freePhase ω t k‖ ≤ 2 := (norm_sub_le _ _).trans (by
        have a := norm_freePhase ω s k
        have b := norm_freePhase ω t k
        linarith)
      have h5 : ‖freePhase ω s k - freePhase ω t k‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (freePhase ω s k - freePhase ω t k)]
      gcongr
    · exact ((((hc k).sub continuous_const).mul continuous_const).norm.pow 2).tendsto t
  have h3 := h2.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h3

/-! ## C. The potential -/

/-- The potential `W`, a bounded function of the distance vector, acting on functions of the wave
vector. -/
noncomputable def potentialOp (W : S → ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ r, |W r| ≤ C) :
    Packet S →L[ℂ] Packet S :=
  ((Lp.fourierTransformₗᵢ S ℂ).symm.toContinuousLinearEquiv : Packet S →L[ℂ] Packet S) ∘L
    mulBy (fun r => (W r : ℂ)) (by fun_prop) C (fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r) ∘L
    ((Lp.fourierTransformₗᵢ S ℂ).toContinuousLinearEquiv : Packet S →L[ℂ] Packet S)

variable {W : S → ℝ} {hW : Measurable W} {C : ℝ} {hC : ∀ r, |W r| ≤ C}

lemma potentialOp_apply (f : Packet S) : potentialOp W hW C hC f =
    (Lp.fourierTransformₗᵢ S ℂ).symm (mulBy (fun r => (W r : ℂ)) (by fun_prop) C (fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r) (𝓕 f)) := rfl

/-- A real potential is a symmetric operator. -/
lemma isSymmetric_potentialOp : (potentialOp W hW C hC : Packet S →ₗ[ℂ] Packet S).IsSymmetric := by
  intro f g
  have hm : ∀ a b : Packet S,
      ⟪mulBy (fun r => (W r : ℂ)) (by fun_prop) C (fun r => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r) a, b⟫_ℂ =
      ⟪a, mulBy (fun r => (W r : ℂ)) (by fun_prop) C (fun r => by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r) b⟫_ℂ := fun a b => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    have hb : ∀ r, ‖(W r : ℂ)‖ ≤ C := fun r => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r
    filter_upwards [coeFn_mulBy (m := fun r => (W r : ℂ)) (by fun_prop) hb a,
      coeFn_mulBy (m := fun r => (W r : ℂ)) (by fun_prop) hb b] with r h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  simp only [ContinuousLinearMap.coe_coe, potentialOp_apply]
  rw [← (Lp.fourierTransformₗᵢ S ℂ).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    ← (Lp.fourierTransformₗᵢ S ℂ).inner_map_map f, LinearIsometryEquiv.apply_symm_apply]
  exact hm _ _

/-- What the potential does to a packet, as an integral over the distance. -/
lemma norm_sq_potentialOp (f : Packet S) :
    ‖potentialOp W hW C hC f‖ ^ 2 = ∫ r, W r ^ 2 * ‖(𝓕 f : Packet S) r‖ ^ 2 := by
  rw [potentialOp_apply, LinearIsometryEquiv.norm_map, norm_sq_packet]
  refine integral_congr_ae ?_
  have hb : ∀ r, ‖(W r : ℂ)‖ ≤ C := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r
  filter_upwards [coeFn_mulBy (m := fun r => (W r : ℂ)) (by fun_prop) hb (𝓕 f)] with r h1
  rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The potential on a packet whose Fourier transform is bounded by `D·h`. -/
lemma norm_potentialOp_le_of_bound {f : Packet S} {h : S → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ᵐ r, ‖(𝓕 f : Packet S) r‖ ≤ D * h r) (hi : Integrable fun r => W r ^ 2 * h r ^ 2) :
    ‖potentialOp W hW C hC f‖ ≤ D * Real.sqrt (∫ r, W r ^ 2 * h r ^ 2) := by
  have hI : 0 ≤ ∫ r, W r ^ 2 * h r ^ 2 := integral_nonneg fun r => by positivity
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_potentialOp, mul_pow, Real.sq_sqrt hI, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun r => by positivity) (hi.const_mul _) ?_
  filter_upwards [hb] with r hr
  calc W r ^ 2 * ‖(𝓕 f : Packet S) r‖ ^ 2 ≤ W r ^ 2 * (D * h r) ^ 2 := by gcongr
    _ = _ := by ring

variable {ω : S → ℝ} {hω : Measurable ω} {φ : Packet S}

lemma integrable_freePhase_mul (hω : Measurable ω) (h1 : Integrable φ) (s : ℝ) :
    Integrable fun k => freePhase ω s k * φ k :=
  h1.norm.mono' ((measurable_freePhase hω s).aestronglyMeasurable.mul h1.aestronglyMeasurable)
    (ae_of_all _ fun k => by rw [norm_mul, freePhase, norm_ph, one_mul])

/-- The free packet as a function of the distance vector is a Fourier integral. -/
lemma fourier_freeMotion_ae (h1 : Integrable φ) (s : ℝ) :
    (𝓕 (freeMotion ω hω s φ) : Packet S) =ᵐ[volume] 𝓕 fun k => freePhase ω s k * φ k := by
  have hm := memLp_mul_packet (measurable_freePhase hω s) (norm_freePhase ω s) φ
  have e : freeMotion ω hω s φ = hm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_freeMotion hω s φ, hm.coeFn_toLp] with k a b
    rw [a, b]
  rw [e]
  exact fourier_toLp_ae (integrable_freePhase_mul hω h1 s) hm

/-- At every distance the free packet is at most `∫|φ|`. -/
lemma norm_fourier_free_le (s : ℝ) (r : S) :
    ‖𝓕 (fun k => freePhase ω s k * φ k) r‖ ≤ ∫ k, ‖φ k‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ ?_)))
  intro k
  simp only [Circle.norm_smul, norm_mul, freePhase, norm_ph, one_mul]

/-- A free packet that vanishes at distance zero is at most `2π|r|∫|k||φ|` at the distance `r`. -/
lemma norm_fourier_free_le_mul (h1 : Integrable φ) (hk : Integrable fun k => ‖k‖ * ‖φ k‖)
    (s : ℝ) (h0 : ∫ k, freePhase ω s k * φ k = 0) (hω : Measurable ω) (r : S) :
    ‖𝓕 (fun k => freePhase ω s k * φ k) r‖ ≤ 2 * Real.pi * (∫ k, ‖k‖ * ‖φ k‖) * ‖r‖ := by
  have hi := integrable_freePhase_mul hω h1 s
  have hi' : Integrable fun k => (Real.fourierChar (-⟪k, r⟫_ℝ)) • (freePhase ω s k * φ k) :=
    (Real.fourierIntegral_convergent_iff r).2 hi
  rw [Real.fourier_eq, ← sub_zero (∫ k, _), ← h0, ← integral_sub hi' hi]
  have e : 2 * Real.pi * (∫ k, ‖k‖ * ‖φ k‖) * ‖r‖ =
      ∫ k, 2 * Real.pi * ‖r‖ * (‖k‖ * ‖φ k‖) := by rw [integral_const_mul]; ring
  rw [e]
  refine norm_integral_le_of_norm_le (hk.const_mul _) (ae_of_all _ fun k => ?_)
  rw [Circle.smul_def, smul_eq_mul, ← sub_one_mul, norm_mul, norm_mul, freePhase, norm_ph, one_mul,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.fourierChar_apply]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * -⟪k, r⟫_ℝ)
  rw [mul_comm Complex.I] at h2
  refine h2.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have h3 := abs_real_inner_le_norm k r
  calc 2 * Real.pi * |⟪k, r⟫_ℝ| ≤ 2 * Real.pi * (‖k‖ * ‖r‖) := by gcongr
    _ = _ := by ring

/-- **The potential hardly meets a wave that vanishes at distance zero.** -/
theorem norm_potentialOp_free_le (h1 : Integrable φ) (hk : Integrable fun k => ‖k‖ * ‖φ k‖)
    (hr : Integrable fun r => W r ^ 2 * ‖r‖ ^ 2) (s : ℝ) (h0 : ∫ k, freePhase ω s k * φ k = 0) :
    ‖potentialOp W hW C hC (freeMotion ω hω s φ)‖ ≤
      2 * Real.pi * (∫ k, ‖k‖ * ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2 * ‖r‖ ^ 2) := by
  have hM : 0 ≤ ∫ k, ‖k‖ * ‖φ k‖ := integral_nonneg fun k => by positivity
  refine norm_potentialOp_le_of_bound (by positivity) ?_ hr
  filter_upwards [fourier_freeMotion_ae (hω := hω) h1 s] with r e
  rw [e]
  exact norm_fourier_free_le_mul h1 hk s h0 hω r

/-! ## D. How much is scattered -/

variable {ħ : ℝ} {c : ℝ → Packet S}

lemma integral_const_bound {f : ℝ → ℝ} {B t : ℝ} (hħ : 0 < ħ) (ht : 0 ≤ t) (hf : Continuous f)
    (h : ∀ s, f s ≤ B) : (∫ s in (0 : ℝ)..t, f s) / ħ ≤ t / ħ * B := by
  have h1 : ∫ s in (0 : ℝ)..t, f s ≤ ∫ _s in (0 : ℝ)..t, B :=
    intervalIntegral.integral_mono_on ht (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun s _ => h s
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [div_mul_eq_mul_div]
  gcongr

lemma continuous_norm_potential (χ : Packet S) :
    Continuous fun s => ‖potentialOp W hW C hC (freeMotion ω hω s χ)‖ :=
  ((potentialOp W hW C hC).continuous.comp (continuous_freeMotion hω χ)).norm

/-- For every packet the scattered wave is at most `(t/ħ)∫|φ|·(∫W²)^{1/2}`. -/
theorem norm_scattered_le (h : IsWave ħ (freeMotion ω hω) (potentialOp W hW C hC) φ c) (hħ : 0 < ħ)
    (h1 : Integrable φ) (hr : Integrable fun r => W r ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖c t - φ‖ ≤ t / ħ * ((∫ k, ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2)) := by
  refine (h.norm_sub_le isSymmetric_potentialOp hħ (continuous_freeMotion hω) ht).trans
    (integral_const_bound hħ ht (continuous_norm_potential φ) fun s => ?_)
  have := norm_potentialOp_le_of_bound (W := W) (hW := hW) (C := C) (hC := hC)
    (f := freeMotion ω hω s φ) (h := fun _ => 1) (D := ∫ k, ‖φ k‖)
    (integral_nonneg fun k => norm_nonneg _) (by
      filter_upwards [fourier_freeMotion_ae (hω := hω) h1 s] with r e
      rw [e, mul_one]
      exact norm_fourier_free_le s r) (by simpa using hr)
  simpa using this

/-- An odd packet vanishes at distance zero, at all times. -/
lemma integral_free_odd (hodd : ∀ᵐ k, φ (-k) = -φ k) (heven : ∀ k, ω (-k) = ω k) (s : ℝ) :
    ∫ k, freePhase ω s k * φ k = 0 := by
  have h1 : ∫ k, freePhase ω s k * φ k = ∫ k, freePhase ω s (-k) * φ (-k) :=
    (integral_neg_eq_self (fun k => freePhase ω s k * φ k) volume).symm
  have h2 : ∫ k, freePhase ω s (-k) * φ (-k) = -∫ k, freePhase ω s k * φ k := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hodd] with k hk
    rw [hk, freePhase, heven, freePhase]
    ring
  rw [h2] at h1
  linear_combination h1 / 2

/-- **Identical fermions stop colliding when they are slow**, with all partial waves and all orders
of the potential included: for an odd packet the scattered wave has at most the norm
`(t/ħ) 2π∫|k||φ|dk (∫W²|r|²dr)^{1/2}`. -/
theorem norm_scattered_le_of_odd (h : IsWave ħ (freeMotion ω hω) (potentialOp W hW C hC) φ c)
    (hħ : 0 < ħ) (hodd : ∀ᵐ k, φ (-k) = -φ k) (heven : ∀ k, ω (-k) = ω k) (h1 : Integrable φ)
    (hk : Integrable fun k => ‖k‖ * ‖φ k‖) (hr : Integrable fun r => W r ^ 2 * ‖r‖ ^ 2) {t : ℝ}
    (ht : 0 ≤ t) : ‖c t - φ‖ ≤
      t / ħ * (2 * Real.pi * (∫ k, ‖k‖ * ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2 * ‖r‖ ^ 2)) :=
  (h.norm_sub_le isSymmetric_potentialOp hħ (continuous_freeMotion hω) ht).trans
    (integral_const_bound hħ ht (continuous_norm_potential φ) fun s =>
      norm_potentialOp_free_le h1 hk hr s (integral_free_odd hodd heven s))

/-- For wave vectors up to `q` the bound is `q` times a number that does not know about the
momentum. For a general packet that factor `2πq|r|` is missing (`norm_scattered_le`). -/
theorem norm_scattered_le_of_odd_of_le
    (h : IsWave ħ (freeMotion ω hω) (potentialOp W hW C hC) φ c) (hħ : 0 < ħ)
    (hodd : ∀ᵐ k, φ (-k) = -φ k) (heven : ∀ k, ω (-k) = ω k) (h1 : Integrable φ) {q : ℝ}
    (hq : ∀ᵐ k, φ k ≠ 0 → ‖k‖ ≤ q) (hr : Integrable fun r => W r ^ 2 * ‖r‖ ^ 2) {t : ℝ}
    (ht : 0 ≤ t) : ‖c t - φ‖ ≤
      t / ħ * (2 * Real.pi * q * (∫ k, ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2 * ‖r‖ ^ 2)) := by
  have hb : ∀ᵐ k, ‖k‖ * ‖φ k‖ ≤ q * ‖φ k‖ := by
    filter_upwards [hq] with k hk
    by_cases h0 : φ k = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hk h0) (norm_nonneg _)
  have hk : Integrable fun k => ‖k‖ * ‖φ k‖ :=
    (h1.norm.const_mul q).mono' (continuous_norm.aestronglyMeasurable.mul h1.norm.aestronglyMeasurable)
      (by filter_upwards [hb] with k hk; rwa [Real.norm_of_nonneg (by positivity)])
  refine (norm_scattered_le_of_odd h hħ hodd heven h1 hk hr ht).trans ?_
  have h2 : ∫ k, ‖k‖ * ‖φ k‖ ≤ q * ∫ k, ‖φ k‖ := by
    rw [← integral_const_mul]
    exact integral_mono_ae hk (h1.norm.const_mul q) hb
  rw [mul_assoc _ q]
  gcongr

/-! ## E. How uneven the scattered wave is -/

section Turn

variable (σ : S ≃ₗᵢ[ℝ] S)

/-- A packet seen from a turned (or mirrored) frame, `k ↦ φ(σk)`. -/
noncomputable def turnedOp : Packet S →L[ℂ] Packet S :=
  (Lp.compMeasurePreservingₗᵢ ℂ σ σ.measurePreserving).toContinuousLinearMap

lemma coeFn_turnedOp (f : Packet S) : turnedOp σ f =ᵐ[volume] fun k => f (σ k) :=
  Lp.coeFn_compMeasurePreserving f σ.measurePreserving

lemma turnedOp_freeMotion (hσ : ∀ k, ω (σ k) = ω k) (t : ℝ) (f : Packet S) :
    turnedOp σ (freeMotion ω hω t f) = freeMotion ω hω t (turnedOp σ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turnedOp σ (freeMotion ω hω t f), coeFn_freeMotion hω t (turnedOp σ f),
    coeFn_turnedOp σ f, σ.measurePreserving.quasiMeasurePreserving.ae (coeFn_freeMotion hω t f)]
    with k a b d e
  rw [a, b, d, e, freePhase, freePhase, hσ]

/-- The Fourier transform of a turned packet is the turned Fourier transform. -/
lemma fourier_turnedOp (f : Packet S) :
    (𝓕 (turnedOp σ f) : Packet S) = turnedOp σ (𝓕 f : Packet S) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := S) (F := ℂ) (p := 2)
    (μ := (volume : Measure S)) ENNReal.ofNat_ne_top
  refine hd.induction_on (p := fun f : Packet S =>
    (𝓕 (turnedOp σ f) : Packet S) = turnedOp σ (𝓕 f : Packet S)) f ?_ fun g => ?_
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ S ℂ).continuous.comp (turnedOp σ).continuous)
      ((turnedOp σ).continuous.comp (Lp.fourierTransformₗᵢ S ℂ).continuous)
  · have h1 : Integrable (g : S → ℂ) := g.integrable
    have h2 : MemLp (g : S → ℂ) 2 (volume : Measure S) := g.memLp 2
    have e0 : SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure S) g = h2.toLp g := rfl
    rw [e0]
    have h1' : Integrable (fun k => g (σ k)) := σ.measurePreserving.integrable_comp_of_integrable h1
    have h2' : MemLp (fun k => g (σ k)) 2 (volume : Measure S) :=
      h2.comp_measurePreserving σ.measurePreserving
    have e1 : turnedOp σ (h2.toLp g) = h2'.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [coeFn_turnedOp σ (h2.toLp g), h2'.coeFn_toLp,
        σ.measurePreserving.quasiMeasurePreserving.ae h2.coeFn_toLp] with k a b d
      rw [a, b, d]
    rw [e1]
    refine Lp.ext ?_
    filter_upwards [fourier_toLp_ae h1' h2', coeFn_turnedOp σ (𝓕 (h2.toLp g) : Packet S),
      σ.measurePreserving.quasiMeasurePreserving.ae (fourier_toLp_ae h1 h2)] with r a b d
    rw [a, b, d]
    exact Real.fourier_comp_linearIsometry σ (g : S → ℂ) r

lemma turnedOp_potentialOp (hσ : ∀ r, W (σ r) = W r) (f : Packet S) :
    turnedOp σ (potentialOp W hW C hC f) = potentialOp W hW C hC (turnedOp σ f) := by
  have hb : ∀ r, ‖(W r : ℂ)‖ ≤ C := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hC r
  have e : ∀ g : Packet S, (𝓕 (potentialOp W hW C hC g) : Packet S) =
      mulBy (fun r => (W r : ℂ)) (by fun_prop) C hb (𝓕 g) := fun g =>
    (Lp.fourierTransformₗᵢ S ℂ).apply_symm_apply _
  refine (Lp.fourierTransformₗᵢ S ℂ).injective ?_
  change (𝓕 (turnedOp σ (potentialOp W hW C hC f)) : Packet S) =
    𝓕 (potentialOp W hW C hC (turnedOp σ f))
  rw [fourier_turnedOp, e, e, fourier_turnedOp]
  refine Lp.ext ?_
  have hm : Measurable fun r => (W r : ℂ) := by fun_prop
  filter_upwards [coeFn_turnedOp σ (mulBy (fun r => (W r : ℂ)) hm C hb (𝓕 f)),
    coeFn_mulBy hm hb (turnedOp σ (𝓕 f : Packet S)), coeFn_turnedOp σ (𝓕 f : Packet S),
    σ.measurePreserving.quasiMeasurePreserving.ae (coeFn_mulBy hm hb (𝓕 f : Packet S))]
    with r a b d g
  rw [a, b, d, g, hσ]

lemma integral_turned {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : S → F) :
    ∫ k, g (σ k) = ∫ k, g k :=
  σ.measurePreserving.integral_comp σ.toHomeomorph.measurableEmbedding g

lemma integrable_turned {F : Type*} [NormedAddCommGroup F] {g : S → F} (hg : Integrable g) :
    Integrable fun k => g (σ k) := σ.measurePreserving.integrable_comp_of_integrable hg

lemma coeFn_turned_sub (f : Packet S) :
    (turnedOp σ f - f : Packet S) =ᵐ[volume] fun k => f (σ k) - f k := by
  filter_upwards [Lp.coeFn_sub (turnedOp σ f) f, coeFn_turnedOp σ f] with k a b
  rw [a, Pi.sub_apply, b]

/-- The difference of a packet and its turned copy vanishes at distance zero, at all times. -/
lemma integral_free_turned_sub (hω : Measurable ω) (hσω : ∀ k, ω (σ k) = ω k) (h1 : Integrable φ)
    (s : ℝ) : ∫ k, freePhase ω s k * (turnedOp σ φ - φ : Packet S) k = 0 := by
  have i3 := integrable_freePhase_mul hω h1 s
  have i4 := integrable_turned σ i3
  have e3 : ∫ k, freePhase ω s k * (turnedOp σ φ - φ : Packet S) k =
      ∫ k, (freePhase ω s (σ k) * φ (σ k) - freePhase ω s k * φ k) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_turned_sub σ φ] with k e
    rw [e, mul_sub, freePhase, freePhase, hσω]
  rw [e3, integral_sub i4 i3, integral_turned σ fun k => freePhase ω s k * φ k, sub_self]

/-- Its first moment is at most twice that of the packet. -/
lemma turned_sub_moment (hk : Integrable fun k => ‖k‖ * ‖φ k‖) :
    Integrable (fun k => ‖k‖ * ‖(turnedOp σ φ - φ : Packet S) k‖) ∧
      ∫ k, ‖k‖ * ‖(turnedOp σ φ - φ : Packet S) k‖ ≤ 2 * ∫ k, ‖k‖ * ‖φ k‖ := by
  have eφ := coeFn_turned_sub σ φ
  have i2 : Integrable fun k => ‖k‖ * ‖φ (σ k)‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using integrable_turned σ hk
  have hb : ∀ᵐ k, ‖k‖ * ‖(turnedOp σ φ - φ : Packet S) k‖ ≤ ‖k‖ * ‖φ (σ k)‖ + ‖k‖ * ‖φ k‖ := by
    filter_upwards [eφ] with k e
    rw [e, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
  have hm : AEStronglyMeasurable (fun k => ‖k‖ * ‖(turnedOp σ φ - φ : Packet S) k‖)
      (volume : Measure S) :=
    continuous_norm.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable.norm
  have hi : Integrable fun k => ‖k‖ * ‖(turnedOp σ φ - φ : Packet S) k‖ :=
    (i2.add hk).mono' hm (by
      filter_upwards [hb] with k e
      rwa [Real.norm_of_nonneg (by positivity)])
  have e2 : ∫ k, ‖k‖ * ‖φ (σ k)‖ = ∫ k, ‖k‖ * ‖φ k‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using integral_turned σ fun k => ‖k‖ * ‖φ k‖
  refine ⟨hi, (integral_mono_ae hi (i2.add hk) hb).trans (le_of_eq ?_)⟩
  rw [integral_add' i2 hk, e2]
  ring

/-- **Everything beyond the s-wave, bounded at once.** For a potential and a kinetic energy that do
not change under the rotation or reflection `σ`, the scattered wave of **any** packet is unchanged
too, up to the norm `(t/ħ) 4π∫|k||φ|dk (∫W²|r|²dr)^{1/2}`. A pure s-wave would not change at all, so
this bounds the p-wave, the d-wave and all higher waves together, to all orders. -/
theorem norm_anisotropy_le (h : IsWave ħ (freeMotion ω hω) (potentialOp W hW C hC) φ c)
    (hħ : 0 < ħ) (hσω : ∀ k, ω (σ k) = ω k) (hσW : ∀ r, W (σ r) = W r) (h1 : Integrable φ)
    (hk : Integrable fun k => ‖k‖ * ‖φ k‖) (hr : Integrable fun r => W r ^ 2 * ‖r‖ ^ 2) {t : ℝ}
    (ht : 0 ≤ t) : ‖turnedOp σ (c t - φ) - (c t - φ)‖ ≤
      t / ħ * (4 * Real.pi * (∫ k, ‖k‖ * ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2 * ‖r‖ ^ 2)) := by
  refine (h.norm_symmetry_sub_le isSymmetric_potentialOp hħ (continuous_freeMotion hω) (turnedOp σ)
    (turnedOp_freeMotion σ hσω) (turnedOp_potentialOp σ hσW) ht).trans
    (integral_const_bound hħ ht (continuous_norm_potential _) fun s => ?_)
  have hχ : Integrable (turnedOp σ φ - φ : Packet S) :=
    ((integrable_turned σ h1).sub h1).congr (coeFn_turned_sub σ φ).symm
  obtain ⟨hχk, hM⟩ := turned_sub_moment σ hk
  refine (norm_potentialOp_free_le hχ hχk hr s (integral_free_turned_sub σ hω hσω h1 s)).trans ?_
  calc _ ≤ 2 * Real.pi * (2 * ∫ k, ‖k‖ * ‖φ k‖) * Real.sqrt (∫ r, W r ^ 2 * ‖r‖ ^ 2) := by gcongr
    _ = _ := by ring

end Turn

end PhyslibColdAtoms.Scattering
