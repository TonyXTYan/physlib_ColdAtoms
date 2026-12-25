/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.CrossedShare

/-!
# Two Gaussian atoms that miss each other

## Overview

The two atoms start as Gaussian packets about any two places `x₁`, `x₂`, so they may pass each other at a distance, or come to the
collision at different times. The relative wave then has the phase `e^{-iK·(x₁ - x₂)}`. It turns over the beam's spread of directions, and
fewer atoms scatter.

## Key results

* `integral_beam_spread` : the mean of `|e - m|²` in a Gaussian beam.
* `norm_integral_beam_ge` : how much of the beam's sum over the directions is left with such a phase.
* `twoAtomsAt`, `isPairWave_twoAtomsAt` : the wave of the two atoms.
* `twoAtomsAt_window` : the scattered atoms in the window.
* `norm_integral_twoAtomsAt_ge` : **the scattered amplitude keeps at least the part `1 - ν`** for
  `|x₁ - x₂|² ≤ 2ν(s₁² + s₂²)(1 - w/k)`, for each total momentum in the window `|P - P₀| < w`.

## Hypotheses

Those of `TwoGaussians`. The places are those of the free packets at the time `t = 0`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## A. A beam with a phase -/

/-- The mean of `|e - m|²` in a Gaussian beam over all directions is at most `1/y`. -/
theorem integral_beam_spread {y : ℝ} (hy : 0 < y) (m : Direction) :
    y * ∫ e : Direction, ‖(e : Space3) - m‖ ^ 2 * Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle ≤
      ∫ e : Direction, Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle := by
  have hπ := Real.pi_pos
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => ∫ e : Direction, Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle := ⟨_, rfl⟩
  have eF : ∀ y : ℝ, 0 < y → F y = Real.pi * (1 - Real.exp (-(4 * y))) / y := fun y hy => by
    have h := integral_exp_beam (Real.sqrt_pos.2 hy).ne' m
    rw [Real.sq_sqrt hy.le] at h
    rw [hF]; exact h
  obtain ⟨V, hV⟩ : ∃ V, V = ∫ e : Direction, ‖(e : Space3) - m‖ ^ 2 * Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle := ⟨_, rfl⟩
  have key : ∀ h ∈ Ioo 0 y, (y - h) * V ≤ F y := fun h hh => by
    have hh0 := hh.1
    have h1 : 0 < y - h := sub_pos.2 hh.2
    have i1 : ∀ x : ℝ, Integrable (fun e : Direction => Real.exp (-(x * ‖(e : Space3) - m‖ ^ 2))) solidAngle := fun x =>
      integrable_direction (by fun_prop)
    have h2 : h * V ≤ F (y - h) - F y := by
      rw [hV, hF, ← integral_const_mul]
      dsimp only
      rw [← integral_sub (i1 _) (i1 _)]
      refine integral_mono (integrable_direction (by fun_prop)) ((i1 _).sub (i1 _)) fun e => ?_
      dsimp only
      generalize ‖(e : Space3) - m‖ ^ 2 = v
      have e1 : Real.exp (-((y - h) * v)) = Real.exp (-(y * v)) * Real.exp (h * v) := by rw [← Real.exp_add]; congr 1; ring
      have e2 := Real.add_one_le_exp (h * v)
      rw [e1]
      nlinarith [Real.exp_pos (-(y * v))]
    have h3 : F (y - h) ≤ Real.pi * (1 - Real.exp (-(4 * y))) / (y - h) := by
      rw [eF _ h1]
      gcongr
      linarith
    have h4 : Real.pi * (1 - Real.exp (-(4 * y))) / (y - h) - Real.pi * (1 - Real.exp (-(4 * y))) / y =
        h * (F y / (y - h)) := by rw [eF y hy]; field_simp; ring
    have h5 : h * V ≤ h * (F y / (y - h)) := by rw [← h4, ← eF y hy] ; linarith
    have h6 := le_of_mul_le_mul_left h5 hh0
    rwa [le_div_iff₀ h1, mul_comm] at h6
  have lim : Tendsto (fun h : ℝ => (y - h) * V) (𝓝[>] 0) (𝓝 ((y - 0) * V)) :=
    ((tendsto_const_nhds.sub tendsto_id).mul_const V).mono_left nhdsWithin_le_nhds
  have h7 := le_of_tendsto lim (by filter_upwards [Ioo_mem_nhdsGT hy] with h hh using key h hh)
  rw [sub_zero, hV, hF] at h7
  exact h7

/-- **A beam with a phase that turns with the direction** keeps most of its sum: at least the part `1 - |r|²/(2y)`. -/
theorem norm_integral_beam_ge {y : ℝ} (hy : 0 < y) (m : Direction) (r : Space3) :
    (1 - ‖r‖ ^ 2 / (2 * y)) * ∫ e : Direction, Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle ≤
      ‖∫ e : Direction, (Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) : ℂ) * Complex.exp (-(Complex.I * (inner ℝ r (e : Space3) : ℝ))) ∂solidAngle‖ := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Complex.exp (Complex.I * (inner ℝ r (m : Space3) : ℝ)) := ⟨_, rfl⟩
  have nu : ‖u‖ = 1 := by rw [hu, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have h1 : ∀ e : Direction, (u * ((Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) : ℂ) * Complex.exp (-(Complex.I * (inner ℝ r (e : Space3) : ℝ))))).re =
      Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) * Real.cos (inner ℝ r ((e : Space3) - m)) := fun e => by
    have : u * ((Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) : ℂ) * Complex.exp (-(Complex.I * (inner ℝ r (e : Space3) : ℝ)))) =
        (Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) : ℝ) * Complex.exp ((-(inner ℝ r ((e : Space3) - m)) : ℝ) * Complex.I) := by
      rw [hu, mul_left_comm, ← Complex.exp_add, inner_sub_right]
      push_cast
      congr 2; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have i0 : Integrable (fun e : Direction => (Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) : ℂ) *
      Complex.exp (-(Complex.I * (inner ℝ r (e : Space3) : ℝ)))) solidAngle := integrable_direction (by fun_prop)
  have h2 := Complex.re_le_norm (∫ e : Direction, u * ((Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) : ℂ) *
    Complex.exp (-(Complex.I * (inner ℝ r (e : Space3) : ℝ)))) ∂solidAngle)
  rw [integral_const_mul, norm_mul, nu, one_mul, ← integral_const_mul] at h2
  refine le_trans ?_ h2
  have h3 := Complex.reCLM.integral_comp_comm (i0.const_mul u)
  simp only [Complex.reCLM_apply, h1] at h3
  rw [← h3]
  have h4 := integral_beam_spread hy m
  have i1 : Integrable (fun e : Direction => Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2))) solidAngle := integrable_direction (by fun_prop)
  have i2 : Integrable (fun e : Direction => ‖(e : Space3) - m‖ ^ 2 * Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2))) solidAngle :=
    integrable_direction (by fun_prop)
  have h5 : (∫ e : Direction, Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle) - ‖r‖ ^ 2 / 2 *
      ∫ e : Direction, ‖(e : Space3) - m‖ ^ 2 * Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle ≤
      ∫ e : Direction, Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) * Real.cos (inner ℝ r ((e : Space3) - m)) ∂solidAngle := by
    rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
    refine integral_mono (i1.sub (i2.const_mul _)) (integrable_direction (by fun_prop)) fun e => ?_
    dsimp only
    have a1 := Real.one_sub_sq_div_two_le_cos (x := inner ℝ r ((e : Space3) - m))
    have a2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm r ((e : Space3) - m)) 2
    rw [sq_abs, mul_pow] at a2
    have a3 := mul_le_mul_of_nonneg_left (show 1 - ‖r‖ ^ 2 * ‖(e : Space3) - m‖ ^ 2 / 2 ≤ Real.cos (inner ℝ r ((e : Space3) - m)) by linarith)
      (Real.exp_pos (-(y * ‖(e : Space3) - m‖ ^ 2))).le
    refine le_trans (le_of_eq (by ring)) a3
  refine le_trans ?_ h5
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ‖r‖ ^ 2 / (2 * y))
  have e : ‖r‖ ^ 2 / (2 * y) * (y * ∫ e : Direction, ‖(e : Space3) - m‖ ^ 2 * Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle) =
      ‖r‖ ^ 2 / 2 * ∫ e : Direction, ‖(e : Space3) - m‖ ^ 2 * Real.exp (-(y * ‖(e : Space3) - m‖ ^ 2)) ∂solidAngle := by field_simp
  rw [e] at h6
  linarith
/-! ## B. The two atoms -/

/-- **Two Gaussian atoms about the places `x₁`, `x₂`**, with the mean momenta `q₁`, `q₂` and the widths `1/s₁`, `1/s₂` in the momenta. -/
noncomputable def twoAtomsAt (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ x₁ x₂ P K : Space3) : ℂ :=
  gaussianPacket s₁ q₁ x₁ (μ₁ • P + K) * gaussianPacket s₂ q₂ x₂ (μ₂ • P - K)

/-- Both atoms about the origin. -/
lemma twoAtomsAt_zero (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ : Space3) : twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ 0 0 = twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ := rfl

section Wave

variable {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ x₁ x₂ : Space3)
include hμ

/-- The places give a phase for the total momentum and one for the relative momentum. -/
lemma twoAtomsAt_eq (P K : Space3) : twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P K =
    Complex.exp (-(Complex.I * (inner ℝ P (μ₁ • x₁ + μ₂ • x₂) : ℝ))) *
      ((pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K : ℂ) * Complex.exp (-(Complex.I * (inner ℝ (x₁ - x₂) K : ℝ)))) := by
  have h := twoAtoms_eq (s₁ := s₁) (s₂ := s₂) hμ q₁ q₂ P K
  rw [twoAtoms, gaussianPacket_zero, gaussianPacket_zero] at h
  have e : (inner ℝ (μ₁ • P + K) x₁ : ℝ) + inner ℝ (μ₂ • P - K) x₂ = inner ℝ P (μ₁ • x₁ + μ₂ • x₂) + inner ℝ (x₁ - x₂) K := by
    rw [inner_add_left, inner_sub_left, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm K x₁, real_inner_comm K x₂]
    ring
  have e' : Complex.exp (-(Complex.I * (inner ℝ (μ₁ • P + K) x₁ : ℝ))) * Complex.exp (-(Complex.I * (inner ℝ (μ₂ • P - K) x₂ : ℝ))) =
      Complex.exp (-(Complex.I * (inner ℝ P (μ₁ • x₁ + μ₂ • x₂) : ℝ))) * Complex.exp (-(Complex.I * (inner ℝ (x₁ - x₂) K : ℝ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have := congrArg (fun r : ℝ => (r : ℂ)) e
    push_cast at this
    linear_combination (-Complex.I) * this
  rw [twoAtomsAt, gaussianPacket, gaussianPacket, pairAmp, ← h, mul_mul_mul_comm, e']
  ring

/-- The places don't change how many atoms have each momentum. -/
lemma norm_twoAtomsAt (P K : Space3) : ‖twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P K‖ = pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K := by
  have n : ∀ r : ℝ, ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := fun r => by rw [Complex.norm_exp]; simp
  rw [twoAtomsAt_eq hμ, norm_mul, norm_mul, n, n, one_mul, mul_one, Complex.norm_real, Real.norm_of_nonneg (pairAmp_pos _ _ _ _).le]

omit hμ in
lemma continuous_twoAtomsAt : Continuous fun y : Space3 × Space3 => twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ y.1 y.2 := by
  unfold twoAtomsAt gaussianPacket; fun_prop

include h₁ h₂

/-- **Two Gaussian atoms about any two places are a pair wave.** -/
theorem isPairWave_twoAtomsAt : IsPairWave (volume : Measure Space3) (twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂) :=
  isPairWave_of_le h₁ h₂ hμ q₁ q₂ (continuous_twoAtomsAt q₁ q₂ x₁ x₂) fun P K => by
    rw [norm_twoAtomsAt hμ, ← twoAtomsAt_zero, norm_twoAtomsAt hμ]

/-- The number of scattered atoms can be summed over the total momentum. -/
lemma integrable_twoAtomsAt_sum (k : ℝ) :
    Integrable fun P => ‖∫ e : Direction, twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := by
  have co := continuous_twoAtomsAt (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ x₁ x₂
  have no := norm_twoAtomsAt (s₁ := s₁) (s₂ := s₂) hμ q₁ q₂ x₁ x₂
  generalize twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ = φ at co no ⊢
  have h2 : Continuous (Function.uncurry fun (P : Space3) (e : Direction) => φ P (k • (e : Space3))) :=
    co.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul k))
  have cI : Continuous fun P => ∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle := by
    simpa using continuous_parametric_integral_of_continuous (μ := solidAngle) h2 (isCompact_univ (X := Direction))
  refine (integrable_sphereSum_sq h₁ h₂ hμ q₁ q₂ k).mono' (cI.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun P => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) 2
  simp only [no]

variable {k : ℝ} (hk : 0 < k) {n₀ : Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3))
include hk hq

/-- For each total momentum the atoms on the sphere are a Gaussian beam about a direction of their own. -/
lemma pairAmp_ray {P c : Space3} (hc : c = k • (n₀ : Space3) + ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)))
    {m : Direction} (hm : c = ‖c‖ • (m : Space3)) : ∃ C : ℝ, 0 < C ∧ ∀ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) =
      C * Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * k * ‖c‖ * ‖(e : Space3) - m‖ ^ 2)) := by
  refine ⟨Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2 + (s₁ ^ 2 + s₂ ^ 2) * (k - ‖c‖) ^ 2)), Real.exp_pos _,
    fun e => ?_⟩
  have a1 : ‖(e : Space3)‖ = 1 := by simp
  have a2 : ‖(m : Space3)‖ = 1 := by simp
  have e1 : k • (e : Space3) - k • (n₀ : Space3) - ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)) =
      k • (e : Space3) - ‖c‖ • (m : Space3) := by rw [← hm, hc, sub_sub]
  have e2 : ‖k • (e : Space3) - ‖c‖ • (m : Space3)‖ ^ 2 = (k - ‖c‖) ^ 2 + k * ‖c‖ * ‖(e : Space3) - m‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, a1, a2, norm_norm,
      Real.norm_of_nonneg hk.le]
    ring
  rw [pairAmp, pairExponent_relative h₁ h₂ hμ, hq, e1, e2, ← Real.exp_add]
  congr 1; ring

/-- **What a missed collision costs the scattered atoms**, for a total momentum in the window: their amplitude keeps at least the part
`1 - ν`. -/
theorem norm_integral_twoAtomsAt_ge (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {w ν : ℝ} (hν : 0 ≤ ν)
    (hx : x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) {P : Space3} (hP : ‖P - (q₁ + q₂)‖ ≤ w) :
    (1 - ν) * ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle ≤
      ‖∫ e : Direction, twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ := by
  obtain ⟨S, hS⟩ : ∃ S, S = s₁ ^ 2 + s₂ ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have n1 : ∀ r : ℝ, ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := fun r => by rw [Complex.norm_exp]; simp
  have hI0 : 0 ≤ ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle :=
    integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le
  simp only [twoAtomsAt_eq hμ]
  rw [integral_const_mul, norm_mul, n1, one_mul]
  rcases eq_or_ne x₁ x₂ with h | h
  · have e : ∀ K : Space3, (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K : ℂ) * Complex.exp (-(Complex.I * (inner ℝ (x₁ - x₂) K : ℝ))) =
        (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K : ℝ) := fun K => by rw [h]; simp
    simp only [e]
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg hI0]
    linarith [mul_nonneg hν hI0]
  · have hd : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have hx := hx h
    rw [← hS] at hx
    have hwk : 0 < 1 - w / k := by
      by_contra h3
      have h4 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ν * S) (not_lt.1 h3)
      have : 0 < ‖x₁ - x₂‖ ^ 2 := by positivity
      linarith
    have hw : w < k := by rw [sub_pos, div_lt_one hk] at hwk; exact hwk
    obtain ⟨c, hc⟩ : ∃ c, c = k • (n₀ : Space3) + ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)) := ⟨_, rfl⟩
    have hck : k - w ≤ ‖c‖ := by
      have l1 : |(s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)| ≤ 1 := by
        have a1 : 0 ≤ s₂ ^ 2 * μ₂ := by positivity
        have a2 : 0 ≤ s₁ ^ 2 * μ₁ := by positivity
        have a3 : s₂ ^ 2 * μ₂ ≤ s₂ ^ 2 * 1 := by gcongr; linarith
        have a4 : s₁ ^ 2 * μ₁ ≤ s₁ ^ 2 * 1 := by gcongr; linarith
        have a5 := sq_nonneg s₁
        have a6 := sq_nonneg s₂
        rw [← hS, abs_div, abs_of_pos hS0, div_le_one hS0, abs_le, hS]
        constructor <;> linarith
      have l2 := norm_sub_le c (((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)))
      have l3 : c - ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)) = k • (n₀ : Space3) := by rw [hc, add_sub_cancel_right]
      have l4 : ‖k • (n₀ : Space3)‖ = k := LongTail.norm_ray hk n₀
      rw [l3, l4, norm_smul, Real.norm_eq_abs] at l2
      have l5 := mul_le_mul l1 hP (norm_nonneg _) zero_le_one
      linarith
    have hc0 : 0 < ‖c‖ := by linarith
    obtain ⟨m, hm⟩ : ∃ m : Direction, c = ‖c‖ • (m : Space3) :=
      ⟨⟨‖c‖⁻¹ • c, by simp [norm_smul, hc0.ne']⟩, by simp [smul_smul, hc0.ne']⟩
    obtain ⟨C, hC, hray⟩ := pairAmp_ray h₁ h₂ hμ q₁ q₂ hk hq hc hm
    rw [← hS] at hray
    have hy : 0 < S * k * ‖c‖ := by positivity
    have key := norm_integral_beam_ge hy m (k • (x₁ - x₂))
    have e3 : ∀ e : Direction, (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) : ℂ) *
        Complex.exp (-(Complex.I * (inner ℝ (x₁ - x₂) (k • (e : Space3)) : ℝ))) =
          (C : ℂ) * ((Real.exp (-(S * k * ‖c‖ * ‖(e : Space3) - m‖ ^ 2)) : ℂ) *
            Complex.exp (-(Complex.I * (inner ℝ (k • (x₁ - x₂)) (e : Space3) : ℝ)))) := fun e => by
      rw [hray, real_inner_smul_right, real_inner_smul_left]; push_cast; ring
    simp only [e3]
    simp only [hray]
    rw [integral_const_mul, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ key) hC.le
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => (Real.exp_pos _).le)
    have h5 : ‖k • (x₁ - x₂)‖ ^ 2 / (2 * (S * k * ‖c‖)) ≤ ν := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg hk.le, div_le_iff₀ (by positivity)]
      calc k ^ 2 * ‖x₁ - x₂‖ ^ 2 ≤ k ^ 2 * (2 * ν * S * (1 - w / k)) := by gcongr
        _ = 2 * ν * S * k * (k - w) := by field_simp
        _ ≤ 2 * ν * S * k * ‖c‖ := by gcongr
        _ = _ := by ring
    linarith

/-- **The scattered atoms in the window** `|P - P₀| < w`, for atoms that miss each other. -/
theorem twoAtomsAt_window (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) {w ν θ : ℝ} (hν : 0 ≤ ν) (hν1 : ν < 1)
    (hx : x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) (hw : 0 ≤ w) (hθ1 : θ ≤ 1)
    (hθ : 2 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ μ₁ μ₂) * Real.exp (-((s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ) :
    (∀ᵐ P ∂(volume.restrict (Metric.ball (q₁ + q₂) w)), ∫ e : Direction, ‖twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3))‖ ∂solidAngle ≤
        1 / (1 - ν) * ‖∫ e : Direction, twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖) ∧
      pairNumber s₁ s₂ μ₁ μ₂ * ((1 - ν) * (1 - θ) *
          (Real.pi * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))) / ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))) ^ 2 ≤
        ∫ P in Metric.ball (q₁ + q₂) w, ‖∫ e : Direction, twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := by
  have hν' : 0 < 1 - ν := sub_pos.2 hν1
  have miss : ∀ P ∈ Metric.ball (q₁ + q₂) w, (1 - ν) * ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle ≤
      ‖∫ e : Direction, twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ := fun P hP =>
    norm_integral_twoAtomsAt_ge h₁ h₂ hμ q₁ q₂ x₁ x₂ hk hq hμ₁ hμ₂ hν hx (by rw [Metric.mem_ball, dist_eq_norm] at hP; exact hP.le)
  constructor
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with P hP
    simp only [norm_twoAtomsAt hμ]
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hν', mul_comm]
    exact miss P hP
  · have win := integral_window_ge h₁ h₂ hμ q₁ q₂ hk hq hw hθ1 hθ
    have h3 : ∫ P in Metric.ball (q₁ + q₂) w, ((1 - ν) * ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 ≤
        ∫ P in Metric.ball (q₁ + q₂) w, ‖∫ e : Direction, twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := by
      refine setIntegral_mono_on ?_ (integrable_twoAtomsAt_sum h₁ h₂ hμ q₁ q₂ x₁ x₂ k).integrableOn Metric.isOpen_ball.measurableSet
        fun P hP => pow_le_pow_left₀ (mul_nonneg hν'.le (integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le)) (miss P hP) 2
      simp only [mul_pow (1 - ν)]
      exact ((integrable_sphereSum_sq h₁ h₂ hμ q₁ q₂ k).const_mul _).integrableOn
    refine le_trans ?_ h3
    simp only [mul_pow (1 - ν)]
    rw [integral_const_mul, mul_assoc (1 - ν), mul_pow (1 - ν), mul_left_comm]
    exact mul_le_mul_of_nonneg_left win (sq_nonneg _)

end Wave

end PhyslibColdAtoms.Scattering
