/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TwoGaussians

/-!
# The Bell test on two Gaussian atoms

## Overview

Two Gaussian atoms of any masses and widths collide. Their total and relative momentum are correlated in general. At low
energy this costs nothing in the scattered atoms, and it only makes the beam wider in the relative momentum: `σ` takes the place of
`s` in the beam's share of the atoms in the two directions.

## Key results

* `integral_beam` : the beam's atoms in one direction, summed over the total momentum.
* `integral_scattered_ge` : a lower bound for the scattered ones.
* `two_atoms_share`, `exists_narrow_share` : the beam's share of the atoms in one direction, and how it falls with the spread.
* `SixTail.two_gaussian_chsh` : **the bound on `S`**, with the beam's share
  `β = 2(sk)² e^{-(σk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))`, `s² = s₁² + s₂²`, `1/σ² = μ₂²/s₁² + μ₁²/s₂²`.
* `SixTail.two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs with narrow enough spreads of momenta, in any two
  directions other than the beam's.

## Hypotheses

Those of `PairBell` and `TwoGaussians`: a hard core and the whole `1/r⁶` tail are allowed, the pulses are ideal for every total
momentum and act long after the collision, there is one pair in each trial, and the selections are small.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## A. The beam and the scattered atoms, summed over the total momentum -/

section Share

variable {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3)

/-- The wave of two Gaussian atoms as a real number. -/
noncomputable def pairAmp (s₁ s₂ μ₁ μ₂ : ℝ) (q₁ q₂ P K : Space3) : ℝ :=
  Real.exp (-pairExponent s₁ s₂ μ₁ μ₂ (P - (q₁ + q₂)) (K - (μ₂ • q₁ - μ₁ • q₂)))

lemma continuous_pairAmp {α : Type*} [TopologicalSpace α] {f g : α → Space3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ (f a) (g a) := by
  unfold pairAmp pairExponent; fun_prop

lemma pairAmp_pos (P K : Space3) : 0 < pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K := Real.exp_pos _

/-- The number that all sums over the total momentum have in common. -/
noncomputable def pairNumber (s₁ s₂ μ₁ μ₂ : ℝ) : ℝ :=
  ∫ Q : Space3, Real.exp (-(2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖Q‖ ^ 2))

include h₁ h₂ hμ

lemma pairNumber_pos : 0 < pairNumber s₁ s₂ μ₁ μ₂ := by
  have h0 := totalWidth_pos h₁ h₂ hμ
  have hi := integrable_exp_sq (by positivity : 0 < 2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2)) 0
  simp only [sub_zero] at hi
  refine (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).2 ?_
  have e : (Function.support fun Q : Space3 => Real.exp (-(2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖Q‖ ^ 2))) = univ :=
    Set.eq_univ_of_forall fun Q => (Real.exp_pos _).ne'
  rw [e]; exact isOpen_univ.measure_pos _ univ_nonempty

/-- **Two relative momenta, summed over the total momentum.** -/
theorem integral_pairAmp_mul (K K' : Space3) :
    ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K' = pairNumber s₁ s₂ μ₁ μ₂ *
      Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖(K - (μ₂ • q₁ - μ₁ • q₂)) + (K' - (μ₂ • q₁ - μ₁ • q₂))‖ ^ 2 / 2 +
        (s₁ ^ 2 + s₂ ^ 2) * ‖(K - (μ₂ • q₁ - μ₁ • q₂)) - (K' - (μ₂ • q₁ - μ₁ • q₂))‖ ^ 2 / 2)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = K - (μ₂ • q₁ - μ₁ • q₂) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D, D = K' - (μ₂ • q₁ - μ₁ • q₂) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ((s₁ ^ 2 * μ₁ - s₂ ^ 2 * μ₂) / (2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2))) • (D + D') := ⟨_, rfl⟩
  have e : ∀ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K * pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K' =
      Real.exp (-(2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖P + (v - (q₁ + q₂))‖ ^ 2)) *
        Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖D + D'‖ ^ 2 / 2 + (s₁ ^ 2 + s₂ ^ 2) * ‖D - D'‖ ^ 2 / 2)) := fun P => by
    rw [pairAmp, pairAmp, ← hD, ← hD', ← Real.exp_add, ← Real.exp_add, ← neg_add, ← neg_add, pairExponent_add h₁ h₂ hμ, ← hv]
    have h3 : P - (q₁ + q₂) + v = P + (v - (q₁ + q₂)) := by abel
    rw [h3]
  rw [← hD, ← hD']
  simp only [e]
  rw [integral_mul_const, pairNumber,
    integral_add_right_eq_self (fun Q : Space3 => Real.exp (-(2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * ‖Q‖ ^ 2))) (v - (q₁ + q₂))]

lemma pairAmp_le (P K : Space3) : pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ≤
    Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) := by
  rw [pairAmp, Real.exp_le_exp, pairExponent_relative h₁ h₂ hμ, neg_le_neg_iff, le_add_iff_nonneg_right]
  positivity

variable {k : ℝ} (hk : 0 < k) {n₀ : Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3))
include hk hq

omit h₁ h₂ hμ in
lemma norm_ray_sub (e : Direction) : ‖k • (e : Space3) - (μ₂ • q₁ - μ₁ • q₂)‖ ^ 2 = k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2 := by
  rw [hq, ← smul_sub, norm_smul, Real.norm_of_nonneg hk.le, mul_pow]

/-- The beam's atoms in one direction, summed over the total momentum. -/
lemma integral_beam (n : Direction) : ∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n : Space3)) ^ 2 = pairNumber s₁ s₂ μ₁ μ₂ *
    Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖(n : Space3) - n₀‖ ^ 2)) ^ 2 := by
  simp only [pow_two (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ _ _)]
  rw [integral_pairAmp_mul h₁ h₂ hμ, sub_self, norm_zero, ← two_smul ℝ, norm_smul, mul_pow, norm_ray_sub q₁ q₂ hk hq, ← Real.exp_nat_mul]
  congr 2
  rw [Real.norm_of_nonneg zero_le_two]
  push_cast; ring

/-- **The scattered atoms, summed over the total momentum**: at least those of a beam with the width `√(s₁² + s₂²)`. -/
theorem integral_scattered_ge : pairNumber s₁ s₂ μ₁ μ₂ *
      (∫ e : Direction, Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) ∂solidAngle) ^ 2 ≤
    ∫ P, (∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 := by
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ e : Direction, Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) ∂solidAngle := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Space3 → ℝ, ∀ P, I P = ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Space3 → ℝ, ∀ P, h P = pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (n₀ : Space3)) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Space3 → ℝ, ∀ P, b P = Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  have hN := pairNumber_pos h₁ h₂ hμ
  have hJ0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg fun _ => (Real.exp_pos _).le
  have cu : Continuous (Function.uncurry fun (P : Space3) (e : Direction) => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3))) :=
    continuous_pairAmp q₁ q₂ continuous_fst ((continuous_subtype_val.comp continuous_snd).const_smul k)
  have cI : Continuous I := by
    rw [funext hI]
    simpa using continuous_parametric_integral_of_continuous (μ := solidAngle) cu (isCompact_univ (X := Direction))
  have ch : Continuous h := by rw [funext hh]; exact continuous_pairAmp q₁ q₂ continuous_id continuous_const
  have ib : Integrable fun P => b P ^ 2 := by
    refine (integrable_exp_sq (by positivity : 0 < 2 * (s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2))) (q₁ + q₂)).congr (ae_of_all _ fun P => ?_)
    dsimp only
    rw [hb, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have b0 : ∀ P, 0 ≤ b P := fun P => by rw [hb]; exact (Real.exp_pos _).le
  have Ab : ∀ P K, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K ≤ b P := fun P K => by rw [hb]; exact pairAmp_le h₁ h₂ hμ q₁ q₂ P K
  have h0 : ∀ P, 0 ≤ h P := fun P => by rw [hh]; exact (pairAmp_pos _ _ _ _).le
  have hb' : ∀ P, h P ≤ b P := fun P => by rw [hh]; exact Ab _ _
  have I0 : ∀ P, 0 ≤ I P := fun P => by rw [hI]; exact integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le
  have Ib : ∀ P, I P ≤ 4 * Real.pi * b P := fun P => by
    have h3 := integral_mono (μ := solidAngle) (integrable_direction (continuous_pairAmp q₁ q₂ (s₁ := s₁) (s₂ := s₂)
      (μ₁ := μ₁) (μ₂ := μ₂) (f := fun _ => P) continuous_const (continuous_subtype_val.const_smul k))) (integrable_const (b P))
      (fun e => Ab P (k • (e : Space3)))
    rw [hI]
    refine h3.trans (le_of_eq ?_)
    rw [integral_const, solidAngle_univ, smul_eq_mul]
  have hπ := Real.pi_pos
  have i1 : Integrable fun P => I P ^ 2 := (ib.const_mul ((4 * Real.pi) ^ 2)).mono' (cI.pow 2).aestronglyMeasurable
    (ae_of_all _ fun P => by
      rw [Real.norm_of_nonneg (by positivity), ← mul_pow]; exact pow_le_pow_left₀ (I0 P) (Ib P) 2)
  have i2 : Integrable fun P => h P ^ 2 := ib.mono' (ch.pow 2).aestronglyMeasurable
    (ae_of_all _ fun P => by rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (h0 P) (hb' P) 2)
  have i3 : Integrable fun P => I P * h P := (ib.const_mul (4 * Real.pi)).mono' (cI.mul ch).aestronglyMeasurable
    (ae_of_all _ fun P => by
      rw [Real.norm_of_nonneg (mul_nonneg (I0 P) (h0 P))]
      refine (mul_le_mul (Ib P) (hb' P) (h0 P) (mul_nonneg (by positivity) (b0 P))).trans (le_of_eq (by ring)))
  -- `∫ h² = N`
  have e2 : ∫ P, h P ^ 2 = pairNumber s₁ s₂ μ₁ μ₂ := by
    simp only [hh]
    rw [integral_beam h₁ h₂ hμ q₁ q₂ hk hq]; simp
  -- `∫ I h ≥ N J`
  have e3 : pairNumber s₁ s₂ μ₁ μ₂ * J ≤ ∫ P, I P * h P := by
    have i4 : Integrable (Function.uncurry fun (P : Space3) (e : Direction) => pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * h P)
        (volume.prod solidAngle) := by
      refine (ib.comp_fst solidAngle).mono' (cu.mul (ch.comp continuous_fst)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      have p1 := (pairAmp_pos (s₁ := s₁) (s₂ := s₂) (μ₁ := μ₁) (μ₂ := μ₂) q₁ q₂ y.1 (k • (y.2 : Space3))).le
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg p1 (h0 _)), pow_two]
      exact mul_le_mul (Ab _ _) (hb' _) (h0 _) (b0 _)
    have e4 : ∫ P, I P * h P = ∫ e : Direction, (∫ P, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) * h P) ∂solidAngle := by
      rw [← integral_integral_swap i4]
      refine integral_congr_ae (ae_of_all _ fun P => ?_)
      dsimp only
      rw [hI, integral_mul_const]
    rw [e4, hJ, ← integral_const_mul]
    refine integral_mono (integrable_direction (by fun_prop)) i4.integral_prod_right fun e => ?_
    simp only [hh]
    rw [integral_pairAmp_mul h₁ h₂ hμ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hN.le
    have z : k • (n₀ : Space3) - (μ₂ • q₁ - μ₁ • q₂) = 0 := by rw [hq, sub_self]
    rw [z, add_zero, sub_zero, norm_ray_sub q₁ q₂ hk hq]
    have h5 := mul_le_mul_of_nonneg_right (relativeWidthSq_le h₁ h₂ hμ) (by positivity : 0 ≤ k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)
    linarith
  have e5 : 0 ≤ ∫ P, (I P - J * h P) ^ 2 := integral_nonneg fun P => sq_nonneg _
  have e6 : ∫ P, (I P - J * h P) ^ 2 = (∫ P, I P ^ 2) - 2 * J * (∫ P, I P * h P) + J ^ 2 * ∫ P, h P ^ 2 := by
    have i5 : Integrable fun P => I P ^ 2 - 2 * J * (I P * h P) := i1.sub (i3.const_mul _)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i3.const_mul _), ← integral_add i5 (i2.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun P => by ring)
  rw [e6, e2] at e5
  simp only [← hI, ← hJ]
  nlinarith [mul_le_mul_of_nonneg_left e3 hJ0]

end Share

/-- The atoms of the beam that scatter into one direction, for each total momentum. -/
lemma norm_integral_twoAtoms {s₁ s₂ μ₁ μ₂ : ℝ} (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3) (k : ℝ) (P : Space3) :
    ‖∫ e : Direction, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle‖ =
      ∫ e : Direction, pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle := by
  have e1 : ∀ P K, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K = (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K : ℝ) := fun P K => twoAtoms_eq hμ q₁ q₂ P K
  simp only [e1]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => (pairAmp_pos _ _ _ _).le)]

/-- The number of pairs with the total momentum `P` falls off like a Gaussian. -/
lemma integral_twoAtoms_le {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3) :
    ∃ C : ℝ, ∀ P, ∫ K, ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖ ^ 2 ≤
      C * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2 := by
  have hS : 0 < 2 * (s₁ ^ 2 + s₂ ^ 2) := by positivity
  refine ⟨∫ K : Space3, Real.exp (-(2 * (s₁ ^ 2 + s₂ ^ 2) * ‖K‖ ^ 2)), fun P => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (μ₂ • q₁ - μ₁ • q₂) + ((s₂ ^ 2 * μ₂ - s₁ ^ 2 * μ₁) / (s₁ ^ 2 + s₂ ^ 2)) • (P - (q₁ + q₂)) := ⟨_, rfl⟩
  rw [mul_comm, ← integral_sub_right_eq_self (fun K : Space3 => Real.exp (-(2 * (s₁ ^ 2 + s₂ ^ 2) * ‖K‖ ^ 2))) w, ← integral_const_mul]
  refine integral_mono (((isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂).memLp P).integrable_norm_pow two_ne_zero)
    ((integrable_exp_sq hS w).const_mul _) fun K => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_twoAtoms_le h₁ h₂ hμ q₁ q₂ P K) 2
  refine h1.trans (le_of_eq ?_)
  have e : Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * ‖K - w‖ ^ 2)) ^ 2 = Real.exp (-(2 * (s₁ ^ 2 + s₂ ^ 2) * ‖K - w‖ ^ 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [sub_sub, ← hw, mul_pow, e]

/-- **The beam's share for two Gaussian atoms**, in the form that slow pairs of any wave need. -/
theorem two_atoms_share {L : LongTail} (ha : L.scatteringLength ≠ 0) {s₁ s₂ μ₁ μ₂ k β : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (hμ : μ₁ + μ₂ = 1) (q₁ q₂ : Space3) (hk0 : 0 < k) {n₀ : Direction} (hq : μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3)) :
    0 < ∫ P, ‖∫ e : Direction, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∧
      (∀ P, ∫ e : Direction, ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3))‖ ∂solidAngle ≤
        1 * ‖∫ e : Direction, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle‖) ∧
      ∀ m : Direction, 2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
          Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
            β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
        ∫ P, ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (m : Space3))‖ ^ 2 ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
            ∫ P, ‖∫ e : Direction, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := by
  have hπ := Real.pi_pos
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  have hN := pairNumber_pos h₁ h₂ hμ
  obtain ⟨y, hy⟩ : ∃ y, y = (s₁ ^ 2 + s₂ ^ 2) * k ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hE : 0 < 1 - Real.exp (-(4 * y)) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hJ : ∫ e : Direction, Real.exp (-((s₁ ^ 2 + s₂ ^ 2) * k ^ 2 * ‖(e : Space3) - n₀‖ ^ 2)) ∂solidAngle =
      Real.pi * (1 - Real.exp (-(4 * y))) / y := by
    have h3 := integral_exp_beam (Real.sqrt_pos.2 hy0).ne' n₀
    rw [Real.sq_sqrt hy0.le, hy] at h3
    rw [h3, hy]
  have e1 : ∀ P K, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K = (pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K : ℝ) := fun P K => twoAtoms_eq hμ q₁ q₂ P K
  have e2 : ∀ P K, ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P K‖ = pairAmp s₁ s₂ μ₁ μ₂ q₁ q₂ P K := fun P K => by
    rw [e1, Complex.norm_real, Real.norm_of_nonneg (pairAmp_pos _ _ _ _).le]
  have e3 := norm_integral_twoAtoms (s₁ := s₁) (s₂ := s₂) hμ q₁ q₂ k
  have hsc := integral_scattered_ge h₁ h₂ hμ q₁ q₂ hk0 hq
  rw [hJ] at hsc
  have conv : ∀ m : Direction, 2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) *
        Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
          β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      ∫ P, ‖twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (m : Space3))‖ ^ 2 ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := fun m hm => by
    simp only [e2, e3]
    rw [integral_beam h₁ h₂ hμ q₁ q₂ hk0 hq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsc (sq_nonneg _))
    rw [mul_left_comm, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) hN.le
    rw [← hy] at hm
    have e4 : β * (k / (2 * Real.pi) * |L.scatteringLength|) * (Real.pi * (1 - Real.exp (-(4 * y))) / y) =
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * y)))) / (2 * y) := by field_simp
    rw [e4, le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_, fun P => ?_, conv⟩
  · simp only [e3]
    exact lt_of_lt_of_le (by positivity) hsc
  · rw [e3]; simp only [e2]; rw [one_mul]

/-- With a narrow enough spread of momenta the beam's share is as small as one likes, in any two directions other than its own. -/
lemma exists_narrow_share {L : LongTail} (ha : L.scatteringLength ≠ 0) {s₁ s₂ μ₁ μ₂ k β : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (hμ : μ₁ + μ₂ = 1) (hk0 : 0 < k) {n₀ n n' : Direction} (hn : n ≠ n₀) (hn' : n' ≠ n₀) (hβ : 0 < β) :
    ∃ l₀ > (0 : ℝ), ∀ l : ℝ, l₀ < l →
      2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) *
          Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 * ‖(n : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2))))) ∧
      2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) *
          Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 * ‖(n' : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2))))) := by
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  have eσ : ∀ l : ℝ, l ≠ 0 → relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ = l ^ 2 * relativeWidthSq s₁ s₂ μ₁ μ₂ := fun l hl => by
    have := (totalWidth_pos h₁ h₂ hμ).ne'
    rw [relativeWidthSq, relativeWidthSq]
    have e : (l * s₁) ^ 2 * μ₁ ^ 2 + (l * s₂) ^ 2 * μ₂ ^ 2 = l ^ 2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) := by ring
    rw [e]
    field_simp
  -- the beam's share falls faster than any power
  have share : ∀ m : Direction, m ≠ n₀ → ∀ᶠ l : ℝ in atTop,
      2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) *
          Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2))))) := fun m hm => by
    have hd : 0 < ‖(m : Space3) - n₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hm (Subtype.ext h))
    obtain ⟨u, hu⟩ : ∃ u, u = (s₁ ^ 2 + s₂ ^ 2) * k ^ 2 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2 := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; positivity
    have hw0 : 0 < w := by rw [hw]; positivity
    have t0 : Tendsto (fun l : ℝ => l ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have t1 : Tendsto (fun x : ℝ => 2 * (x * u) * Real.exp (-(x * w))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_mul_const hw0)
      have h2 := h1.const_mul (2 * u / w)
      rw [mul_zero] at h2
      refine h2.congr fun x => ?_
      simp only [Function.comp, id, pow_one]
      have := hw0.ne'
      field_simp
    have t2 : Tendsto (fun x : ℝ => β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * (x * u)))))) atTop
        (𝓝 (β * (k * |L.scatteringLength| * (1 - 0)))) := by
      refine ((tendsto_const_nhds.sub ?_).const_mul _).const_mul _
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_id.atTop_mul_const hu0).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have h3 := (t1.comp t0).eventually_lt (t2.comp t0) (by rw [sub_zero, mul_one]; positivity)
    filter_upwards [h3, eventually_gt_atTop (0 : ℝ)] with l h4 hl
    have a1 : ((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2 = l ^ 2 * u := by rw [hu]; ring
    have a2 : relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2 = l ^ 2 * w := by
      rw [eσ l hl.ne', hw]; ring
    rw [a1, a2]
    exact h4.le
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 ((share n hn).and (share n' hn'))
  exact ⟨max l₀ 1, lt_max_of_lt_right one_pos, fun l hlt => hl₀ l ((le_max_left _ _).trans hlt.le)⟩

/-! ## B. The Bell test -/

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- **The Bell test on two Gaussian atoms**, of any masses and any widths. The atoms have the momenta `p₁`, `p₂` with the
amplitude `e^{-s₁²|p₁ - q₁|²} e^{-s₂²|p₂ - q₂|²}`, and `kn₀ = μ₂q₁ - μ₁q₂` is the mean relative momentum, with
`μᵢ = mᵢ/(m₁ + m₂)`. With `s² = s₁² + s₂²` and the width of the relative momentum `1/σ² = μ₂²/s₁² + μ₁²/s₂²` the beam has at most the
share `2(sk)² e^{-(σk)²|n - n₀|²} / (k|a|(1 - e^{-4(sk)²}))` in the direction `n`. If this is at most `β < 1` in both directions, a
slow enough pair gives `S > 2√2 (1 - 2β²/(1 - β)²) - δ`. -/
theorem two_gaussian_chsh (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ {s₁ s₂ μ₁ μ₂ c : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hc : 0 < c)
      (q₁ q₂ : Space3) (n₀ n n' : Direction), μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖(n : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * k ^ 2 * ‖(n' : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ <
        pairCHSH (volume : Measure Space3) c t (fun P => LongTail.flight H.core_lt H.tail_le hc t
          (((isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂).memLp P).toLp (twoAtoms s₁ s₂ μ₁ μ₂ q₁ q₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, hk₀, hmain⟩ := H.pair_chsh_near_max h0 ha 1 hβ hβ1 hδ
  refine ⟨k₀, hk₀, fun k hk s₁ s₂ μ₁ μ₂ c h₁ h₂ hμ hc q₁ q₂ n₀ n n' hq hn hn' => ?_⟩
  obtain ⟨hpos, hA, share⟩ := two_atoms_share ha h₁ h₂ hμ q₁ q₂ hk.1 hq
  exact hmain (isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂) hc k hk hpos hA n n' (share n hn) (share n' hn')

/-- **`S > 2√2 - δ` for two Gaussian atoms**, however their total and relative momentum are correlated: for every `δ > 0`, any
slow enough pair with a narrow enough spread of momenta (both widths `1/s₁`, `1/s₂` reduced together, `l` large) breaks the Bell
inequality this strongly, in any two directions other than the beam's. -/
theorem two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ {s₁ s₂ μ₁ μ₂ c : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hc : 0 < c)
      (q₁ q₂ : Space3) (n₀ n n' : Direction), μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ →
      ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 - δ <
          pairCHSH (volume : Measure Space3) c t (fun P => LongTail.flight H.core_lt H.tail_le hc t
            (((isPairWave_twoAtoms (mul_pos hl h₁) (mul_pos hl h₂) hμ q₁ q₂).memLp P).toLp
              (twoAtoms (l * s₁) (l * s₂) μ₁ μ₂ q₁ q₂ P))) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
            (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨β, hβ, hβ1, hv⟩ := exists_small_share hδ
  obtain ⟨k₀, hk₀, hmain⟩ := H.two_gaussian_chsh h0 ha hβ.le hβ1 (half_pos hδ)
  refine ⟨k₀, hk₀, fun k hk s₁ s₂ μ₁ μ₂ c h₁ h₂ hμ hc q₁ q₂ n₀ n n' hq hn hn' => ?_⟩
  have hk0 := hk.1
  obtain ⟨l₀, hl₀, hshare⟩ := exists_narrow_share ha h₁ h₂ hμ hk0 hn hn' hβ
  refine ⟨l₀, hl₀, fun {l} hl hlt => ?_⟩
  obtain ⟨a, b⟩ := hshare l hlt
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk (mul_pos hl h₁) (mul_pos hl h₂) hμ hc q₁ q₂ n₀ n n' hq a b
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  exact ⟨α, hα.mono fun t ht => by linarith⟩

end SixTail

end PhyslibColdAtoms.Scattering
