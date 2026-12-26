/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.OtherStates

/-!
# Two free atoms spread out, and a force between them fades

## Overview

The wave of a free atom spreads over a volume that grows like the cube of the time `τ`. The chance to find it within the reach of a force of another atom then falls like `1/τ³`, wherever the two atoms fly. This file shows it for a dense set of
pairs of packets, with the explicit wave of a free Gaussian packet.

## Key results

* `inSpace_ae` : the wave in space of an integrable amplitude is its Fourier integral.
* `Kinetic` : the energy of two free atoms, up to a shift of the momenta and a constant.
* `Reach` : what depends on the places of two atoms and is at most a square-integrable function of their distance vector.
* `Reach.gauss_sq_le` : **on a pair of free Gaussian packets such a force is at most of the order `τ^(-3/2)`**.
* `dense_gauss` : the Gaussian packets with all phases span all packets.
* `Reach.exists_near` : every packet is as close as we like to one with this bound.
* `Reach.tendsto_zero` : **on every packet the force fades.**

## Hypotheses

None beyond the ones in the statements: the force is bounded, and square-integrable as a function of the distance vector. A force that falls faster than `r^(-3/2)` is, with any bounded values at short distances.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter FourierTransform
open PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate ContDiff

/-! ## A. The wave in space as an integral -/

section Fourier

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]

lemma fourierInv_swap {u f : S → ℂ} (hu : Integrable u) (hf : Integrable f) : ∫ x, 𝓕⁻ u x • f x = ∫ x, u x • 𝓕⁻ f x := by
  have flip : (-innerₗ S).flip = -innerₗ S := by
    ext a b; simp [real_inner_comm]
  have q := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure S)) (ν := (volume : Measure S)) (L := -innerₗ S) (f := u) (g := f) Real.continuous_fourierChar
    (by exact continuous_inner.neg) hu hf
  rw [flip] at q
  exact q

lemma continuous_fourierInv {f : S → ℂ} (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  have : 𝓕⁻ f = fun y => 𝓕 f (-y) := funext fun y => Real.fourierInv_eq_fourier_neg _ _
  rw [this]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by exact continuous_inner) hf).comp continuous_neg

lemma inSpace_test (f : Packet S) (φ : SchwartzMap S ℂ) : ∫ x, φ x • inSpace f x = ∫ x, 𝓕⁻ (φ : S → ℂ) x • f x := by
  have k := congrArg (fun F : TemperedDistribution S ℂ => F φ) (Lp.fourierInv_toTemperedDistribution_eq f)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at k
  rw [SchwartzMap.fourierInv_coe] at k
  exact k.symm

/-- **The wave in space of an integrable amplitude is its Fourier integral.** -/
theorem inSpace_ae {f : Packet S} (hf : Integrable f) : (inSpace f : S → ℂ) =ᵐ[volume] 𝓕⁻ (f : S → ℂ) := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_fourierInv hf).locallyIntegrable fun g g1 g2 => ?_
  have h1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := g2.comp_left rfl
  have h2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  obtain ⟨φ, hφ⟩ : ∃ φ : SchwartzMap S ℂ, φ = h1.toSchwartzMap h2 := ⟨_, rfl⟩
  have e : ∀ x, φ x = (g x : ℂ) := fun x => by rw [hφ]; rfl
  have r : ∀ (u : S → ℂ), ∫ x, g x • u x = ∫ x, φ x • u x := fun u => integral_congr_ae (ae_of_all _ fun x => by simp only [e]; simp)
  rw [r, r, inSpace_test, fourierInv_swap φ.integrable hf]

end Fourier

/-! ## B. A free Gaussian packet of two atoms -/

section Gauss

/-- **The amplitude of two free Gaussian atoms**: `exp(-z₁κ₁² - z₂κ₂² + i⟨w, κ⟩)`. After the free flight of a time `τ` the numbers `z` have an imaginary part that is proportional to `τ`. -/
noncomputable def gauss (z₁ z₂ : ℂ) (w : Both Space3 Space3) (κ : Both Space3 Space3) : ℂ :=
  Complex.exp (-z₁ * ‖κ.fst‖ ^ 2 + Complex.I * ⟪w.fst, κ.fst⟫_ℝ) * Complex.exp (-z₂ * ‖κ.snd‖ ^ 2 + Complex.I * ⟪w.snd, κ.snd⟫_ℝ)

/-- The density in space of one free Gaussian atom, up to a constant. -/
noncomputable def cloud (z : ℂ) (w : Space3) : ℝ := (Real.pi / ‖z‖) ^ 3 * Real.exp (-(‖w‖ ^ 2 / (2 * ‖z‖ ^ 2)))

lemma cloud_nonneg (z : ℂ) (w : Space3) : 0 ≤ cloud z w := by unfold cloud; positivity

lemma cloud_le (z : ℂ) (w : Space3) : cloud z w ≤ (Real.pi / ‖z‖) ^ 3 :=
  mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

variable {z₁ z₂ : ℂ}

lemma integral_one {z : ℂ} (hz : z.re = 1) (w : Space3) : ‖∫ κ : Space3, Complex.exp (-z * ‖κ‖ ^ 2 + Complex.I * ⟪w, κ⟫_ℝ)‖ ^ 2 = cloud z w := by
  have z0 : z ≠ 0 := fun h => by simp [h] at hz
  have n0 : 0 < ‖z‖ := norm_pos_iff.2 z0
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by rw [hz]; exact one_pos), norm_mul, mul_pow, cloud]
  have d : ((Module.finrank ℝ Space3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by simp
  congr 1
  · rw [d, Complex.norm_cpow_real, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  · rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    have e : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * z) = ((-(‖w‖ ^ 2 / 4) : ℝ) : ℂ) * z⁻¹ := by rw [Complex.I_sq]; push_cast; field_simp
    rw [e, Complex.re_ofReal_mul, Complex.inv_re, hz, Complex.normSq_eq_norm_sq]
    push_cast; field_simp; ring

lemma integral_cloud {z : ℂ} (hz : z ≠ 0) (b : Space3) : ∫ x : Space3, cloud z (b + (2 * Real.pi) • x) = (Real.pi / 2) ^ (3 / 2 : ℝ) ∧ Integrable fun x : Space3 => cloud z (b + (2 * Real.pi) • x) := by
  have n0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have p0 := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.pi ^ 2 / ‖z‖ ^ 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have e : (fun x : Space3 => cloud z (b + (2 * Real.pi) • x)) = fun x => (Real.pi / ‖z‖) ^ 3 * Real.exp (-c * ‖(2 * Real.pi)⁻¹ • b + x‖ ^ 2) := funext fun x => by
    have : b + (2 * Real.pi) • x = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • b + x) := by rw [smul_add, smul_inv_smul₀ (by positivity)]
    rw [cloud, this, norm_smul, Real.norm_of_nonneg (by positivity), hc]
    congr 2; field_simp
  have i := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space3) c0
  have j : Integrable fun x : Space3 => Real.exp (-c * ‖x‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at i
    have : 0 < (Real.pi / c) ^ (Module.finrank ℝ Space3 / 2 : ℝ) := by positivity
    linarith
  rw [e]
  refine ⟨?_, (j.comp_add_left ((2 * Real.pi)⁻¹ • b)).const_mul _⟩
  rw [integral_const_mul, integral_add_left_eq_self (fun x : Space3 => Real.exp (-c * ‖x‖ ^ 2)), i, hc]
  have d : (Module.finrank ℝ Space3 / 2 : ℝ) = 3 / 2 := by simp
  have q : (Real.pi / ‖z‖) ^ 3 = ((Real.pi / ‖z‖) ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [d, q, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1; field_simp

lemma integrable_gauss (h₁ : z₁.re = 1) (h₂ : z₂.re = 1) (w : Both Space3 Space3) : Integrable (gauss z₁ z₂ w) := by
  have a := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space3) (b := z₁) (by rw [h₁]; exact one_pos) Complex.I w.fst
  have b := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space3) (b := z₂) (by rw [h₂]; exact one_pos) Complex.I w.snd
  have k := (WithLp.volume_preserving_ofLp Space3 Space3).integrable_comp (a.mul_prod b).aestronglyMeasurable
  exact (k.2 (a.mul_prod b)).congr (ae_of_all _ fun κ => rfl)

lemma integral_gauss (w : Both Space3 Space3) : ∫ κ, gauss z₁ z₂ w κ =
    (∫ κ : Space3, Complex.exp (-z₁ * ‖κ‖ ^ 2 + Complex.I * ⟪w.fst, κ⟫_ℝ)) * ∫ κ : Space3, Complex.exp (-z₂ * ‖κ‖ ^ 2 + Complex.I * ⟪w.snd, κ⟫_ℝ) := by
  rw [← integral_prod_mul]
  exact (WithLp.volume_preserving_ofLp Space3 Space3).integral_comp' (f := (MeasurableEquiv.toLp 2 (Space3 × Space3)).symm)
    fun κ : Space3 × Space3 => Complex.exp (-z₁ * ‖κ.1‖ ^ 2 + Complex.I * ⟪w.fst, κ.1⟫_ℝ) * Complex.exp (-z₂ * ‖κ.2‖ ^ 2 + Complex.I * ⟪w.snd, κ.2⟫_ℝ)

lemma norm_gauss (w κ : Both Space3 Space3) : ‖gauss z₁ z₂ w κ‖ = Real.exp (-(z₁.re * ‖κ.fst‖ ^ 2 + z₂.re * ‖κ.snd‖ ^ 2)) := by
  rw [gauss, norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  congr 1
  have e : ∀ (z : ℂ) (a r : ℝ), (-z * (a : ℂ) ^ 2 + Complex.I * (r : ℂ)).re = -(z.re * a ^ 2) := fun z a r => by
    rw [← Complex.ofReal_pow, Complex.add_re, Complex.re_mul_ofReal, Complex.neg_re, mul_comm Complex.I, Complex.re_ofReal_mul]; simp
  rw [e, e]; ring

lemma continuous_gauss (w : Both Space3 Space3) : Continuous (gauss z₁ z₂ w) := by
  have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
  have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
  unfold gauss; fun_prop

lemma memLp_gauss (w : Both Space3 Space3) : MemLp (gauss 1 1 w) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_gauss w).aestronglyMeasurable).2 ?_
  refine (integrable_gauss (z₁ := 1) (z₂ := 1) rfl rfl w).norm.mono' ((continuous_gauss w).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun κ => ?_)
  have h1 : ‖gauss 1 1 w κ‖ ≤ 1 := by rw [norm_gauss]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by simp; positivity))
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma both_inner (a κ : Both Space3 Space3) : ⟪a, κ⟫_ℝ = ⟪a.fst, κ.fst⟫_ℝ + ⟪a.snd, κ.snd⟫_ℝ := WithLp.prod_inner_apply _ _

/-- A plane wave times a Gaussian at rest. -/
lemma wave_mul_gauss (y κ : Both Space3 Space3) :
    Complex.exp (((2 * Real.pi * ⟪κ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) * gauss 1 1 0 κ = conj (gauss 1 1 (-((2 * Real.pi) • y)) κ) := by
  simp only [gauss, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [both_inner, real_inner_comm y.fst, real_inner_comm y.snd]
  simp only [WithLp.neg_fst, WithLp.neg_snd, WithLp.smul_fst, WithLp.smul_snd, WithLp.zero_fst, WithLp.zero_snd, inner_neg_left, inner_zero_left, real_inner_smul_left, map_add, map_mul, map_neg, map_pow, map_one,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- **The density of the pair in space** is the product of two Gaussians. -/
lemma fourierInv_gauss (h₁ : z₁.re = 1) (h₂ : z₂.re = 1) (w y : Both Space3 Space3) :
    ‖𝓕⁻ (gauss z₁ z₂ w) y‖ ^ 2 = cloud z₁ (w.fst + (2 * Real.pi) • y.fst) * cloud z₂ (w.snd + (2 * Real.pi) • y.snd) := by
  have e : 𝓕⁻ (gauss z₁ z₂ w) y = ∫ κ, gauss z₁ z₂ (w + (2 * Real.pi) • y) κ := by
    rw [Real.fourierInv_eq']
    refine integral_congr_ae (ae_of_all _ fun κ => ?_)
    simp only [gauss, smul_eq_mul, ← Complex.exp_add]
    congr 1
    simp only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, inner_add_left, inner_smul_left, WithLp.prod_inner_apply]
    simp only [real_inner_comm κ.fst, real_inner_comm κ.snd]
    push_cast; simp; ring
  rw [e, integral_gauss, norm_mul, mul_pow, integral_one h₁, integral_one h₂]
  rfl

end Gauss

/-! ## C. A force of finite reach -/

/-- **What depends on the places of two atoms and has a finite reach**: it is at most `g(x₁ - x₂)` for a function `g` that is square-integrable. -/
structure Reach (W : Both Space3 Space3 → ℂ) (g : Space3 → ℝ) : Prop where
  meas : Measurable W
  meas' : Measurable g
  bdd : ∃ C, ∀ x, ‖W x‖ ≤ C
  sq : Integrable fun x => g x ^ 2
  le : ∀ x, ‖W x‖ ≤ g (x.fst - x.snd)

/-- The number that bounds a force on free Gaussian packets. -/
noncomputable def reachBound (g : Space3 → ℝ) : ℝ := Real.pi ^ 3 * (∫ x : Space3, g ((2 * Real.pi) • x) ^ 2) * (Real.pi / 2) ^ (3 / 2 : ℝ)

lemma reachBound_nonneg (g : Space3 → ℝ) : 0 ≤ reachBound g := by
  have : 0 ≤ ∫ x : Space3, g ((2 * Real.pi) • x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  unfold reachBound; positivity

namespace Reach

variable {W : Both Space3 Space3 → ℂ} {g : Space3 → ℝ} (R : Reach W g)
include R

lemma tame : Tame W := ⟨R.meas, R.bdd⟩

/-- **On two free Gaussian packets the force is at most of the order `τ^(-3/2)`**, for the time `τ` in units of the first atom, whatever the packets' momenta and places. -/
theorem gauss_sq_le {z₁ z₂ : ℂ} (h₁ : z₁.re = 1) (h₂ : z₂.re = 1) (w : Both Space3 Space3) {f : Packet (Both Space3 Space3)} (hf : f =ᵐ[volume] gauss z₁ z₂ w) :
    ‖atPlace W 1 f‖ ^ 2 ≤ reachBound g / ‖z₁‖ ^ 3 := by
  have i := (integrable_gauss h₁ h₂ w).congr hf.symm
  have e1 : (inSpace f : Both Space3 Space3 → ℂ) =ᵐ[volume] 𝓕⁻ (gauss z₁ z₂ w) := by
    refine (inSpace_ae i).trans (ae_of_all _ fun y => ?_)
    rw [Real.fourierInv_eq', Real.fourierInv_eq']
    exact integral_congr_ae (hf.mono fun κ h => by simp only [h])
  rw [atPlace_apply, LinearIsometryEquiv.norm_map, norm_mult_sq (R.tame.scaled _)]
  have n1 : 0 < ‖z₁‖ := norm_pos_iff.2 fun h => by simp [h] at h₁
  have z2 : z₂ ≠ 0 := fun h => by simp [h] at h₂
  obtain ⟨c2, i2⟩ := integral_cloud z2 w.snd
  -- the bound as a function of the two places
  obtain ⟨G, hG⟩ : ∃ G : Space3 → ℝ, G = fun x => g ((2 * Real.pi) • x) ^ 2 := ⟨_, rfl⟩
  have iG : Integrable G := by rw [hG]; exact R.sq.comp_smul (by positivity)
  obtain ⟨H, hH⟩ : ∃ H : Space3 × Space3 → ℝ, H = fun y => (Real.pi / ‖z₁‖) ^ 3 * (cloud z₂ (w.snd + (2 * Real.pi) • y.2) * G (y.1 - y.2)) := ⟨_, rfl⟩
  have j := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) i2 iG
  have iH : Integrable H := by rw [hH]; exact j.const_mul _
  have vH : ∫ y, H y = reachBound g / ‖z₁‖ ^ 3 := by
    have c := integral_convolution (μ := (volume : Measure Space3)) (ν := (volume : Measure Space3)) (ContinuousLinearMap.mul ℝ ℝ) i2 iG
    simp only [convolution, ContinuousLinearMap.mul_apply'] at c
    rw [hH, integral_const_mul]
    have d := integral_prod _ j
    simp only [ContinuousLinearMap.mul_apply'] at d
    rw [Measure.volume_eq_prod, d, c, c2, hG, reachBound]
    field_simp
  have mp := WithLp.volume_preserving_ofLp Space3 Space3
  have iH' : Integrable fun y : Both Space3 Space3 => H (WithLp.ofLp y) := (mp.integrable_comp iH.aestronglyMeasurable).2 iH
  rw [← vH, ← mp.integral_comp' (f := (MeasurableEquiv.toLp 2 (Space3 × Space3)).symm) H]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) iH' ?_
  filter_upwards [e1] with y hy
  change _ ≤ H (WithLp.ofLp y)
  rw [hy, fourierInv_gauss h₁ h₂, hH]
  have a1 := R.le ((2 * Real.pi / 1) • y)
  have a2 : ((2 * Real.pi / 1) • y).fst - ((2 * Real.pi / 1) • y).snd = (2 * Real.pi) • (y.fst - y.snd) := by
    rw [div_one, WithLp.smul_fst, WithLp.smul_snd, smul_sub]
  rw [a2] at a1
  have a3 := pow_le_pow_left₀ (norm_nonneg _) a1 2
  have a4 := cloud_le z₁ (w.fst + (2 * Real.pi) • y.fst)
  have a5 := cloud_nonneg z₂ (w.snd + (2 * Real.pi) • y.snd)
  have a6 := cloud_nonneg z₁ (w.fst + (2 * Real.pi) • y.fst)
  calc _ ≤ g ((2 * Real.pi) • (y.fst - y.snd)) ^ 2 * ((Real.pi / ‖z₁‖) ^ 3 * cloud z₂ (w.snd + (2 * Real.pi) • y.snd)) := mul_le_mul a3 (mul_le_mul_of_nonneg_right a4 a5) (mul_nonneg a6 a5) (sq_nonneg _)
    _ = (Real.pi / ‖z₁‖) ^ 3 * (cloud z₂ (w.snd + (2 * Real.pi) • y.snd) * g ((2 * Real.pi) • (y.fst - y.snd)) ^ 2) := by ring
    _ = _ := by rw [hG]; rfl

end Reach

/-! ## D. All packets -/

section Dense

/-- **The energy of two free atoms**, over `ħ`: `α₁κ₁² + α₂κ₂²` with a shift of the momenta and a constant. All states of a pair have such an energy, with the same `α₁` and `α₂`. -/
def Kinetic (α₁ α₂ : ℝ) (E : Both Space3 Space3 → ℝ) : Prop := ∃ (b : Both Space3 Space3) (c : ℝ), ∀ κ, E κ = α₁ * ‖κ.fst‖ ^ 2 + α₂ * ‖κ.snd‖ ^ 2 + ⟪b, κ⟫_ℝ + c

/-- The energies of two atoms add up. -/
lemma FlyingAtom.Kinetic₁.pair {α₁ α₂ : ℝ} {E₁ E₂ : Space3 → ℝ} (h₁ : FlyingAtom.Kinetic₁ α₁ E₁) (h₂ : FlyingAtom.Kinetic₁ α₂ E₂) : Kinetic α₁ α₂ fun κ => E₁ κ.fst + E₂ κ.snd := by
  obtain ⟨b, c, h₁⟩ := h₁
  obtain ⟨b', c', h₂⟩ := h₂
  refine ⟨WithLp.toLp 2 (b, b'), c + c', fun κ => ?_⟩
  rw [both_inner]
  change E₁ κ.fst + E₂ κ.snd = α₁ * ‖κ.fst‖ ^ 2 + α₂ * ‖κ.snd‖ ^ 2 + (⟪b, κ.fst⟫_ℝ + ⟪b', κ.snd⟫_ℝ) + (c + c')
  rw [h₁, h₂]; ring

namespace Kinetic

variable {α₁ α₂ β₁ β₂ : ℝ} {E E' : Both Space3 Space3 → ℝ}

lemma continuous (h : Kinetic α₁ α₂ E) : Continuous E := by
  obtain ⟨b, c, h⟩ := h
  rw [funext h]
  have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
  have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
  fun_prop

lemma add (h : Kinetic α₁ α₂ E) (h' : Kinetic β₁ β₂ E') : Kinetic (α₁ + β₁) (α₂ + β₂) fun κ => E κ + E' κ := by
  obtain ⟨b, c, h⟩ := h
  obtain ⟨b', c', h'⟩ := h'
  exact ⟨b + b', c + c', fun κ => by simp only [h, h', inner_add_left]; ring⟩

lemma mul (h : Kinetic α₁ α₂ E) (t : ℝ) : Kinetic (t * α₁) (t * α₂) fun κ => t * E κ := by
  obtain ⟨b, c, h⟩ := h
  exact ⟨t • b, t * c, fun κ => by simp only [h, real_inner_smul_left]; ring⟩

end Kinetic

/-- A Gaussian packet of two atoms at rest, with any phases that are linear in the momenta. -/
noncomputable def gaussPacket (w : Both Space3 Space3) : Packet (Both Space3 Space3) := (memLp_gauss w).toLp (gauss 1 1 w)

lemma tame_gauss : Tame (gauss 1 1 0) := ⟨(continuous_gauss 0).measurable, 1, fun κ => by
  rw [norm_gauss]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by simp; positivity))⟩

lemma integrable_gauss_mul (f : Packet (Both Space3 Space3)) : Integrable (mult (gauss 1 1 0) f) :=
  ((memLp_gauss 0).integrable_mul (Lp.memLp f)).congr (coeFn_mult tame_gauss f).symm

lemma fourierInv_gauss_mul {f : Packet (Both Space3 Space3)} (zero : ∀ w, ∫ κ, conj (gauss 1 1 w κ) * f κ = 0) : 𝓕⁻ (mult (gauss 1 1 0) f : Both Space3 Space3 → ℂ) = 0 := funext fun y => by
  rw [Real.fourierInv_eq', Pi.zero_apply, ← zero (-((2 * Real.pi) • y))]
  refine integral_congr_ae ((coeFn_mult tame_gauss f).mono fun κ hκ => ?_)
  beta_reduce
  rw [hκ, smul_eq_mul, ← mul_assoc, wave_mul_gauss]

lemma eq_zero_of_gauss {f : Packet (Both Space3 Space3)} (zero : ∀ w, ∫ κ, conj (gauss 1 1 w κ) * f κ = 0) : f = 0 := by
  have z : mult (gauss 1 1 0) f = 0 := by
    have k := inSpace_ae (integrable_gauss_mul f)
    rw [fourierInv_gauss_mul zero] at k
    exact inSpace.map_eq_zero_iff.1 (Lp.eq_zero_iff_ae_eq_zero.2 k)
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [coeFn_mult tame_gauss f, Lp.eq_zero_iff_ae_eq_zero.1 z] with κ h1 h2
  rw [h2] at h1
  refine (mul_eq_zero.1 h1.symm).resolve_left fun h => ?_
  have := norm_gauss (z₁ := 1) (z₂ := 1) 0 κ
  rw [h, norm_zero] at this
  exact (Real.exp_pos _).ne this

/-- **The Gaussian packets with all linear phases span all packets.** -/
theorem dense_gauss : Dense (Submodule.span ℂ (range gaussPacket) : Set (Packet (Both Space3 Space3))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  refine eq_zero_of_gauss fun w => ?_
  have k := (Submodule.mem_orthogonal _ _).1 hf (gaussPacket w) (Submodule.subset_span (mem_range_self w))
  rw [L2.inner_def] at k
  refine Eq.trans (integral_congr_ae ?_) k
  filter_upwards [(memLp_gauss w).coeFn_toLp] with κ hκ
  rw [gaussPacket, hκ, RCLike.inner_apply, mul_comm]

lemma mult_const {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (c : ℂ) (f : Packet S) : mult (fun _ => c) f = c • f :=
  Lp.ext ((coeFn_mult (tame_const c) f).trans (Lp.coeFn_smul c f).symm)

/-- The phase of a free flight takes a Gaussian packet to another one. -/
lemma phase_gaussPacket {α₁ α₂ : ℝ} {E : Both Space3 Space3 → ℝ} (h : Kinetic α₁ α₂ E) (w : Both Space3 Space3) :
    ∃ (w' : Both Space3 Space3) (γ : ℝ), mult (fun _ => ph (-γ)) (mult (fun κ => ph (-E κ)) (gaussPacket w)) =ᵐ[volume] gauss (1 + α₁ * Complex.I) (1 + α₂ * Complex.I) w' := by
  have cE := h.continuous
  obtain ⟨b, c, h⟩ := h
  refine ⟨w - b, -c, ?_⟩
  filter_upwards [coeFn_mult (tame_const (ph (-(-c)))) (mult (fun κ => ph (-E κ)) (gaussPacket w)), coeFn_mult (tame_ph_neg cE.measurable) (gaussPacket w), (memLp_gauss w).coeFn_toLp] with κ h1 h2 h3
  rw [h1, h2, gaussPacket, h3, h]
  simp only [ph, gauss, ← Complex.exp_add]
  congr 1
  rw [both_inner, WithLp.sub_fst, WithLp.sub_snd, inner_sub_left, inner_sub_left]
  push_cast; ring

namespace Reach

/-- **Every packet is close to one on which the force fades like `τ^(-3/2)`.** The number `K` depends on the reach `g` alone, and not on the momenta, the places or the mass of the second atom. -/
theorem exists_near (g : Space3 → ℝ) (G : Packet (Both Space3 Space3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G', ‖G - G'‖ ≤ ε ∧ ∃ K, 0 ≤ K ∧ ∀ {W : Both Space3 Space3 → ℂ}, Reach W g → ∀ {α₁ α₂ : ℝ} {E : Both Space3 Space3 → ℝ}, Kinetic α₁ α₂ E → 0 < α₁ → ‖atPlace W 1 (mult (fun κ => ph (-E κ)) G')‖ ≤ K / √(α₁ ^ 3) := by
  obtain ⟨G', hG', hd⟩ := Metric.dense_iff.1 dense_gauss G ε hε
  refine ⟨G', by rw [← dist_eq_norm, dist_comm]; exact (Metric.mem_ball.1 hG').le, ?_⟩
  clear hG'
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨√(reachBound g), Real.sqrt_nonneg _, fun {W} R {α₁ α₂ E} h a0 => ?_⟩
    obtain ⟨w', γ, k⟩ := phase_gaussPacket h w
    have b := R.gauss_sq_le (z₁ := 1 + α₁ * Complex.I) (z₂ := 1 + α₂ * Complex.I) (by simp) (by simp) w' k
    rw [mult_const, map_smul, norm_smul, norm_ph, one_mul] at b
    rw [← Real.sqrt_div (reachBound_nonneg g)]
    refine Real.le_sqrt_of_sq_le (b.trans ?_)
    refine div_le_div_of_nonneg_left (reachBound_nonneg g) (by positivity) (pow_le_pow_left₀ a0.le ?_ 3)
    have := Complex.abs_im_le_norm (1 + α₁ * Complex.I)
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add] at this
    exact (le_abs_self _).trans this
  | zero => exact ⟨0, le_rfl, fun R _ _ _ h a0 => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨K, K0, hK⟩ := hx
    obtain ⟨K', K0', hK'⟩ := hy
    refine ⟨K + K', by positivity, fun R _ _ _ h a0 => ?_⟩
    rw [map_add, map_add, add_div]
    exact (norm_add_le _ _).trans (add_le_add (hK R h a0) (hK' R h a0))
  | smul c x _ hx =>
    obtain ⟨K, K0, hK⟩ := hx
    refine ⟨‖c‖ * K, by positivity, fun R _ _ _ h a0 => ?_⟩
    rw [map_smul, map_smul, norm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hK R h a0) (norm_nonneg _)

/-- **On every packet the force fades** when the free flight gets long, whatever the packet's momenta. -/
theorem tendsto_zero {W : Both Space3 Space3 → ℂ} {g : Space3 → ℝ} (R : Reach W g) {α₁ α₂ : ℕ → ℝ} {E : ℕ → Both Space3 Space3 → ℝ} (h : ∀ n, Kinetic (α₁ n) (α₂ n) (E n)) (lim : Tendsto α₁ atTop atTop)
    (G : Packet (Both Space3 Space3)) : Tendsto (fun n => ‖atPlace W 1 (mult (fun κ => ph (-E n κ)) G)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := R.bdd
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨G', hG', K, K0, hK⟩ := exists_near g G (show 0 < ε / (2 * (C + 1)) by positivity)
  have l1 : Tendsto (fun n => K / √(α₁ n ^ 3)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp ((tendsto_pow_atTop three_ne_zero).comp lim))
  filter_upwards [l1.eventually (gt_mem_nhds (half_pos hε)), lim.eventually_gt_atTop 0] with n h1 h2
  rw [norm_norm]
  have e : atPlace W 1 (mult (fun κ => ph (-E n κ)) G) = atPlace W 1 (mult (fun κ => ph (-E n κ)) (G - G')) + atPlace W 1 (mult (fun κ => ph (-E n κ)) G') := by rw [← map_add, ← map_add, sub_add_cancel]
  rw [e]
  have b1 := norm_atPlace_le R.meas hC 1 (mult (fun κ => ph (-E n κ)) (G - G'))
  rw [norm_mult_ph (θ := fun κ => -E n κ) (h n).continuous.measurable.neg] at b1
  have b2 : C * ‖G - G'‖ ≤ ε / 2 := by
    calc C * ‖G - G'‖ ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) hG' (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  linarith [norm_add_le (atPlace W 1 (mult (fun κ => ph (-E n κ)) (G - G'))) (atPlace W 1 (mult (fun κ => ph (-E n κ)) G')), hK R (h n) h2]

end Reach

end Dense

end PhyslibColdAtoms.Scattering
