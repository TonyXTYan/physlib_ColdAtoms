/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LaserBeams
import PhyslibColdAtoms.Scattering.TotalMoments

/-!
# The Bell test on two Gaussian atoms with Bragg pulses of any shape

## Overview

The Doppler shift of a pair comes from its total momentum, once the selections are small. It has the opposite sign for the two atoms. If the
two splitting pulses have the same shape and the area `π/2`, its first order drops out of `S` and the fourth order is left. A mirror pulse misses some
atoms, in the second order. A wrong area adds to the bias of a splitting pulse and to the amplitude that a mirror pulse misses. The bound of
`TwoGaussianBell` goes down by the squares of these numbers.

## Key results

* `exists_pairPrice_le` : the price of the pulses for small selections, from the motion of the centre of mass.
* `PulseErrors.exists_moments` : its mean over the pairs, from the size of the Doppler shift.
* `dopplerSpread` : the bound `X` on the mean square of the Doppler shift.
* `SixTail.pulsed_chsh_near_max` : slow pairs with any correlation of total and relative momentum.
* `SixTail.pulsed_two_gaussian_chsh` : **the bound on `S`** for two Gaussian atoms of any masses and widths, and pulses of any areas and shapes,
  `S > 2√2(1 - (1 + ω)2β²/(1 - β)²) - ((1 + β)/(1 - β))² cost(√X) - (3/2)(1 + 1/ω)G² - δ`.
* `SixTail.pulsed_two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs, narrow spreads of momenta and good enough pulses.

## Hypotheses

Those of `PulsedCollision` and `TwoGaussians`. The lasers are on resonance for the
mean total momentum, and the selections are small. The numbers in the cost are not the best ones.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## A. The price for small selections -/

section Price

variable (M : TwoMasses) (E : PulseErrors)

/-- The numbers for one atom, with the Doppler shift `v` of the centre and a small rest `e`. -/
lemma shift_bounds {η τ : ℝ} (hη : 0 ≤ η) (hτ : 0 ≤ τ) (v e : ℝ) : 33 / 2 * (η + |v + e| * τ) ^ 2 ≤ 17 * (η + |v| * τ) ^ 2 + 1000 * (e ^ 2 * τ ^ 2) ∧
    13 / 2 * (η + (v + e) ^ 2 * τ) ^ 2 ≤ 7 * (η + v ^ 2 * τ) ^ 2 + 2000000 * (e ^ 4 * τ ^ 2) := by
  constructor
  · have h1 : η + |v + e| * τ ≤ (η + |v| * τ) + |e| * τ := by
      have := mul_le_mul_of_nonneg_right (abs_add_le v e) hτ
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : e ^ 2 * τ ^ 2 = (|e| * τ) ^ 2 := by rw [mul_pow, sq_abs]
    rw [h3]
    nlinarith [sq_nonneg (0.02 * (η + |v| * τ) - |e| * τ), sq_nonneg (η + |v| * τ), sq_nonneg (|e| * τ)]
  · have h0 : (v + e) ^ 2 ≤ 1.02 * v ^ 2 + 51 * e ^ 2 := by nlinarith [sq_nonneg (0.02 * v - e)]
    have h1 : η + (v + e) ^ 2 * τ ≤ 1.02 * (η + v ^ 2 * τ) + 51 * (e ^ 2 * τ) := by
      have := mul_le_mul_of_nonneg_right h0 hτ
      linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : e ^ 4 * τ ^ 2 = (e ^ 2 * τ) ^ 2 := by ring
    rw [h3]
    nlinarith [sq_nonneg (0.03 * (1.02 * (η + v ^ 2 * τ)) - 51 * (e ^ 2 * τ)), sq_nonneg (η + v ^ 2 * τ), sq_nonneg (e ^ 2 * τ)]

/-- **The price of the pulses for small selections**: only the motion of the centre of mass is left, and what is wrong with the pulses themselves. -/
theorem exists_pairPrice_le (P₀ q : Space3) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ P x : Space3, ‖x‖ < r → ∀ B : BraggLasers, E.Covers B → pairPrice M B κ P₀ q P x ≤ 3 / 2 * (1 + 1 / κ) * E.mismatch ^ 2 +
      17 * ((E.miss₁ + |M.centreShift P₀ q P| * E.time₁) ^ 2 + (E.miss₂ + |M.centreShift P₀ q P| * E.time₂) ^ 2) +
        7 * ((E.bias₁ + M.centreShift P₀ q P ^ 2 * E.tip₁) ^ 2 + (E.bias₂ + M.centreShift P₀ q P ^ 2 * E.tip₂) ^ 2) + ε := by
  have two : ∀ y z : ℝ, (y + z) ^ 2 ≤ 1.02 * z ^ 2 + 51 * y ^ 2 := fun y z => by nlinarith [sq_nonneg (0.02 * z - y)]
  obtain ⟨⟨⟨T0, G0⟩, ⟨η0, η0'⟩, m0, m0'⟩, ⟨s0, s0'⟩, J0, J0'⟩ := E.nonneg
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℝ, g = fun x => Real.sqrt 2 * (1 + 1 / κ) * (51 *
      (|M.ħ / M.m₁ * inner ℝ q x + M.ħ / M.m₂ * inner ℝ q x| * E.duration) ^ 2) +
        1000 * ((M.ħ / M.m₁ * inner ℝ q x) ^ 2 * E.time₁ ^ 2 + (M.ħ / M.m₂ * inner ℝ q x) ^ 2 * E.time₂ ^ 2) +
          2000000 * ((M.ħ / M.m₁ * inner ℝ q x) ^ 4 * E.tip₁ ^ 2 + (M.ħ / M.m₂ * inner ℝ q x) ^ 4 * E.tip₂ ^ 2) := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; fun_prop
  have g0 : g 0 = 0 := by rw [hg]; simp
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 cg.continuousAt ε hε
  refine ⟨r, hr, fun P x hx B hB => ?_⟩
  have h1 := hb (show dist x 0 < r by rwa [dist_zero_right])
  rw [g0, dist_zero_right, Real.norm_eq_abs] at h1
  refine le_trans ?_ (add_le_add_right ((le_abs_self _).trans h1.le) _)
  -- the errors of the pulses at hand are at most those of the list
  have big : pairPrice M B κ P₀ q P x ≤
      Real.sqrt 2 * (1 + 1 / κ) * (|M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * E.duration + E.mismatch) ^ 2 +
        33 / 2 * ((E.miss₁ + |M.doppler₁ P₀ q P x| * E.time₁) ^ 2 + (E.miss₂ + |M.doppler₂ P₀ q P x| * E.time₂) ^ 2) +
          13 / 2 * ((E.bias₁ + M.doppler₁ P₀ q P x ^ 2 * E.tip₁) ^ 2 + (E.bias₂ + M.doppler₂ P₀ q P x ^ 2 * E.tip₂) ^ 2) := by
    have a := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) (hB.parts (M.doppler₁ P₀ q P x)).1.1 2
    have a' := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) (hB.parts (M.doppler₂ P₀ q P x)).1.2 2
    have b := pow_le_pow_left₀ (splitBias_nonneg _ _) (hB.parts (M.doppler₁ P₀ q P x)).2.1 2
    have b' := pow_le_pow_left₀ (splitBias_nonneg _ _) (hB.parts (M.doppler₂ P₀ q P x)).2.2 2
    have f : |M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * B.split₁.duration + B.mismatch ≤
        |M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * E.duration + E.mismatch :=
      add_le_add (mul_le_mul_of_nonneg_left hB.duration (abs_nonneg _)) hB.mismatch
    have f' := pow_le_pow_left₀ (add_nonneg (mul_nonneg (abs_nonneg _) B.split₁.duration_nonneg) B.mismatch_nonneg) f 2
    rw [pairPrice, pulsePrice]
    gcongr
  refine big.trans ?_
  rw [M.doppler₁_eq, M.doppler₂_eq, hg]
  dsimp only
  generalize M.centreShift P₀ q P = v
  generalize M.ħ / M.m₁ * inner ℝ q x = e₁
  generalize M.ħ / M.m₂ * inner ℝ q x = e₂
  have n1 : |-v - e₁| = |v + e₁| := by rw [← abs_neg]; congr 1; ring
  have n2 : (-v - e₁) ^ 2 = (v + e₁) ^ 2 := by ring
  have n3 : |-v - e₁ + (v - e₂)| = |e₁ + e₂| := by rw [← abs_neg]; congr 1; ring
  rw [n1, n2, n3, sub_eq_add_neg v e₂]
  have a1 := (shift_bounds η0 m0 v e₁).1
  have a2 := (shift_bounds s0 J0 v e₁).2
  have b1 := (shift_bounds η0' m0' v (-e₂)).1
  have b2 := (shift_bounds s0' J0' v (-e₂)).2
  have c : Real.sqrt 2 * (1 + 1 / κ) * (|e₁ + e₂| * E.duration + E.mismatch) ^ 2 ≤
      3 / 2 * (1 + 1 / κ) * E.mismatch ^ 2 + Real.sqrt 2 * (1 + 1 / κ) * (51 * (|e₁ + e₂| * E.duration) ^ 2) := by
    have hr2 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
    have k0 : 0 ≤ 1 + 1 / κ := by positivity
    have h2 := two (|e₁ + e₂| * E.duration) E.mismatch
    calc _ ≤ Real.sqrt 2 * (1 + 1 / κ) * (1.02 * E.mismatch ^ 2 + 51 * (|e₁ + e₂| * E.duration) ^ 2) := by gcongr
      _ = Real.sqrt 2 * 1.02 * ((1 + 1 / κ) * E.mismatch ^ 2) + Real.sqrt 2 * (1 + 1 / κ) * (51 * (|e₁ + e₂| * E.duration) ^ 2) := by ring
      _ ≤ 3 / 2 * ((1 + 1 / κ) * E.mismatch ^ 2) + Real.sqrt 2 * (1 + 1 / κ) * (51 * (|e₁ + e₂| * E.duration) ^ 2) := by
          have : 0 ≤ (1 + 1 / κ) * E.mismatch ^ 2 := by positivity
          gcongr; linarith
      _ = _ := by ring
  have n4 : (-e₂) ^ 2 = e₂ ^ 2 := by ring
  have n5 : (-e₂) ^ 4 = e₂ ^ 4 := by ring
  rw [n4] at b1
  rw [n5] at b2
  linarith

/-- The linear part of a price goes into the second moment, for the size `d` of the Doppler shift. -/
lemma exists_even_split {K d ε : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ f : ℝ, 1 ≤ f → K * (r + f * d ^ 2 / r) ≤ f * (2 * K * d) + ε := by
  rcases hd.eq_or_lt with h | h
  · refine ⟨ε / (K + 1), by positivity, fun f _ => ?_⟩
    rw [← h]
    have : K * (ε / (K + 1)) ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    simpa using this
  · refine ⟨d, h, fun f hf => ?_⟩
    have e : f * d ^ 2 / d = f * d := by field_simp
    have := mul_le_mul_of_nonneg_right hf (mul_nonneg hK hd)
    rw [e]
    linarith

/-- **The price as a sum of moments**: for the size `d` of the Doppler shift, it is at most `a v² + a' v⁴ + c`, and the mean of that is at most the
cost of the pulses. -/
theorem _root_.PhyslibColdAtoms.Scattering.PulseErrors.exists_moments {d : ℝ} (hd : 0 ≤ d) (κ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ a a' c : ℝ, 0 ≤ a ∧ 0 ≤ a' ∧ 3 / 2 * (1 + 1 / κ) * E.mismatch ^ 2 ≤ c ∧
    (∀ v : ℝ, 3 / 2 * (1 + 1 / κ) * E.mismatch ^ 2 + 17 * ((E.miss₁ + |v| * E.time₁) ^ 2 + (E.miss₂ + |v| * E.time₂) ^ 2) +
      7 * ((E.bias₁ + v ^ 2 * E.tip₁) ^ 2 + (E.bias₂ + v ^ 2 * E.tip₂) ^ 2) ≤ a * v ^ 2 + a' * v ^ 4 + c) ∧
    ∀ F F' : ℝ, 1 ≤ F → F' ≤ 22 / 21 * F → F' * (a * d ^ 2 + a' * (3 * (d ^ 2) ^ 2)) + c ≤
      F * E.cost d + 3 / 2 * (1 + 1 / κ) * E.mismatch ^ 2 + ε := by
  obtain ⟨G, hG⟩ : ∃ G, G = 3 / 2 * (1 + 1 / κ) * E.mismatch ^ 2 := ⟨_, rfl⟩
  simp only [PulseErrors.cost, abs_of_nonneg hd, ← hG]
  obtain ⟨⟨-, ⟨η0, η0'⟩, m0, m0'⟩, ⟨s0, s0'⟩, J0, J0'⟩ := E.nonneg
  generalize E.time₁ = m at *
  generalize E.time₂ = m' at *
  generalize E.tip₁ = J at *
  generalize E.tip₂ = J' at *
  generalize E.miss₁ = η at *
  generalize E.miss₂ = η' at *
  generalize E.bias₁ = s at *
  generalize E.bias₂ = s' at *
  obtain ⟨K, hK⟩ : ∃ K, K = 17 * (η * m + η' * m') := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨r, hr, split⟩ := exists_even_split K0 hd hε
  refine ⟨17 * (m ^ 2 + m' ^ 2) + K / r + 14 * (s * J + s' * J'), 7 * (J ^ 2 + J' ^ 2),
    G + 17 * (η ^ 2 + η' ^ 2) + K * r + 7 * (s ^ 2 + s' ^ 2), by positivity, by positivity, ?_, fun v => ?_, fun F F' hF hF' => ?_⟩
  · have : 0 ≤ 17 * (η ^ 2 + η' ^ 2) + K * r + 7 * (s ^ 2 + s' ^ 2) := by positivity
    linarith
  · have h1 : 2 * |v| ≤ r + v ^ 2 / r := by
      rw [← sub_nonneg]
      have e : r + v ^ 2 / r - 2 * |v| = (r - |v|) ^ 2 / r := by rw [sub_sq, sq_abs]; field_simp; ring
      rw [e]; positivity
    have h2 := mul_le_mul_of_nonneg_left h1 K0
    have e : K * (r + v ^ 2 / r) = K * r + K / r * v ^ 2 := by ring
    rw [e, hK] at h2
    rw [hK]
    have h3 := sq_abs v
    have e2 : 17 * ((η + |v| * m) ^ 2 + (η' + |v| * m') ^ 2) =
        17 * (η ^ 2 + η' ^ 2) + 17 * (η * m + η' * m') * (2 * |v|) + 17 * (m ^ 2 + m' ^ 2) * v ^ 2 := by rw [← h3]; ring
    rw [e2]
    linarith
  · obtain ⟨f, hf⟩ : ∃ f, f = 22 / 21 * F := ⟨_, rfl⟩
    have f1 : 1 ≤ f := by rw [hf]; linarith
    have f0 : 0 ≤ f - 1 := by linarith
    have F0 : 0 ≤ F := by linarith
    have h1 := split f f1
    rw [← hf] at hF'
    have h2 : 0 ≤ (17 * (m ^ 2 + m' ^ 2) + K / r + 14 * (s * J + s' * J')) * d ^ 2 + 7 * (J ^ 2 + J' ^ 2) * (3 * (d ^ 2) ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right hF' h2
    have e : K * (r + f * d ^ 2 / r) = K * r + f * (K / r * d ^ 2) := by ring
    rw [e] at h1
    have p1 := mul_nonneg f0 (by positivity : 0 ≤ 17 * (η ^ 2 + η' ^ 2) + 7 * (s ^ 2 + s' ^ 2))
    have p2 : 0 ≤ F * ((η + d * m) ^ 2 + (η' + d * m') ^ 2) := by positivity
    have p3 : 0 ≤ f * (14 * (s ^ 2 + s' ^ 2) + 28 * (s * J + s' * J') * d ^ 2) := by positivity
    have e3 : 17 * f * ((η + d * m) ^ 2 + (η' + d * m') ^ 2) = f * (17 * (η ^ 2 + η' ^ 2)) + f * (2 * K * d) + f * (17 * (m ^ 2 + m' ^ 2) * d ^ 2) := by
      rw [hK]; ring
    have e4 : 21 * f * ((s + d ^ 2 * J) ^ 2 + (s' + d ^ 2 * J') ^ 2) = f * (7 * (s ^ 2 + s' ^ 2)) + f * (14 * (s * J + s' * J') * d ^ 2) +
        f * (7 * (J ^ 2 + J' ^ 2) * (3 * (d ^ 2) ^ 2)) + f * (14 * (s ^ 2 + s' ^ 2) + 28 * (s * J + s' * J') * d ^ 2) := by ring
    have e5 : 21 * f * ((s + d ^ 2 * J) ^ 2 + (s' + d ^ 2 * J') ^ 2) = F * (22 * ((s + d ^ 2 * J) ^ 2 + (s' + d ^ 2 * J') ^ 2)) := by rw [hf]; ring
    have e6 : 17 * f * ((η + d * m) ^ 2 + (η' + d * m') ^ 2) ≤ F * (18 * ((η + d * m) ^ 2 + (η' + d * m') ^ 2)) := by rw [hf]; linarith
    linarith

/-- The mean of the price over the pairs, from the second and the fourth moment. -/
lemma mean_price_le {ρ : Measure Space3} {v N b : Space3 → ℝ} {C W X Y F a a' : ℝ} (cv : Continuous v) (iN : Integrable N ρ)
    (N0 : ∀ P, 0 ≤ N P) (Nb : ∀ P, N P ≤ C * b P ^ 2) (i1 : Integrable (fun P => v P ^ 2 * b P ^ 2) ρ)
    (i2 : Integrable (fun P => v P ^ 4 * b P ^ 2) ρ) (eW : ∫ P, N P ∂ρ = W) (hw : 0 < W) (a0 : 0 ≤ a) (a0' : 0 ≤ a')
    (M1 : ∫ P, v P ^ 2 * N P ∂ρ ≤ X * F * W) (M2 : ∫ P, v P ^ 4 * N P ∂ρ ≤ Y * F * W) (ε : ℝ) :
    (∫ P, (a * v P ^ 2 + a' * v P ^ 4 + ε) * N P ∂ρ) / W ≤ F * (a * X + a' * Y) + ε := by
  have iv : ∀ j : ℕ, Even j → Integrable (fun P => v P ^ j * b P ^ 2) ρ → Integrable (fun P => v P ^ j * N P) ρ := fun j hj hi => by
    refine (hi.const_mul C).mono' ((cv.pow j).aestronglyMeasurable.mul iN.aestronglyMeasurable) (ae_of_all _ fun P => ?_)
    have p0 := hj.pow_nonneg (v P)
    rw [Real.norm_of_nonneg (mul_nonneg p0 (N0 P))]
    have := mul_le_mul_of_nonneg_left (Nb P) p0
    linarith
  have k1 := (iv 2 (by decide) i1).const_mul a
  have k2 := (iv 4 (by decide) i2).const_mul a'
  have k3 : Integrable (fun P => a * (v P ^ 2 * N P) + a' * (v P ^ 4 * N P)) ρ := k1.add k2
  have e4 : ∫ P, (a * v P ^ 2 + a' * v P ^ 4 + ε) * N P ∂ρ = a * (∫ P, v P ^ 2 * N P ∂ρ) + a' * (∫ P, v P ^ 4 * N P ∂ρ) + ε * W := by
    rw [← eW, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add k1 k2, ← integral_add k3 (iN.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun P => by dsimp only; ring)
  rw [e4, div_le_iff₀ hw]
  have := mul_le_mul_of_nonneg_left M1 a0
  have := mul_le_mul_of_nonneg_left M2 a0'
  linarith

end Price

/-! ## B. Slow pairs -/

/-- **A bound `Y` on the mean of `v²`**, for a factor `v P` that depends on the total momentum: in the beam's atoms in the two directions
`n`, `n'` and in the scattered atoms. The wave `φ P` is below `b P`. -/
structure MeanSquareBound (ρ : Measure Space3) (φ : Space3 → Space3 → ℂ) (b : Space3 → ℝ) (k : ℝ) (n n' : Direction) (v : Space3 → ℝ)
    (Y : ℝ) : Prop where
  bound : Integrable (fun P => v P ^ 2 * b P ^ 2) ρ
  total : Integrable (fun P => v P ^ 2 * ∫ K, ‖φ P K‖ ^ 2) ρ
  beam : ∀ m ∈ ({n, n'} : Set Direction), ∫ P, v P ^ 2 * ‖φ P (k • (m : Space3))‖ ^ 2 ∂ρ ≤ Y * ∫ P, ‖φ P (k • (m : Space3))‖ ^ 2 ∂ρ
  scattered : ∫ P, v P ^ 2 * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ ≤
    Y * ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ

/-- What a share `K` of the contrast costs, in numbers. -/
lemma contrast_numbers {V b e δ K : ℝ} (hK : 0 ≤ K) (hV : 1 - e ≤ V) (hv : 2 * Real.sqrt 2 * (1 - b) - δ / (1 + K) / 2 < 2 * Real.sqrt 2 * (1 - e)) :
    2 * Real.sqrt 2 * (1 - (1 + K) * b) - δ / 2 ≤ 2 * Real.sqrt 2 * ((1 + K) * V - K) := by
  have K1 : 0 < 1 + K := by linarith
  have h1 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * Real.sqrt 2)
  have h2 := mul_le_mul_of_nonneg_left (hv.le.trans h1) K1.le
  have h3 : (1 + K) * (δ / (1 + K) / 2) = δ / 2 := by field_simp
  linarith

/-- The last step of the bound in numbers. -/
lemma price_numbers {u p g δ v I J c : ℝ} (hδ : 0 < δ) (h1 : u - δ / 2 ≤ v) (h2 : I ≤ J + (c + δ / 8)) (h3 : J + c ≤ p + g + δ / 8) :
    u - p - g - δ ≤ v - I - δ / 8 := by linarith

/-- The factor of the price is at least one. -/
lemma one_le_factor {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1) : 1 ≤ ((1 + β) / (1 - β)) ^ 2 :=
  one_le_pow₀ ((one_le_div (sub_pos.2 hβ1)).2 (by linarith))

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- **Slow pairs and real pulses**, with any correlation of total and relative momentum. `d²` bounds the mean square of the Doppler
shift of the centre of mass, and `3d⁴` that of its fourth power, in the beam and in the scattered atoms. `ω` shares the mismatch of the two
splitting pulses between the contrast and a price of its own. -/
theorem pulsed_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ ω : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hω : 0 < ω) :
    ∃ k₀ > (0 : ℝ), ∀ {ρ : Measure Space3} {φ : Space3 → Space3 → ℂ} (h : IsPairWave ρ φ), ∀ k ∈ Ioo 0 k₀,
      0 < ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
      (∀ P, ∫ e : Direction, ‖φ P (k • (e : Space3))‖ ∂solidAngle ≤
        A * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖) →
      ∀ n n' : Direction,
        ∫ P, ‖φ P (k • (n : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
        ∫ P, ‖φ P (k • (n' : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
      ∀ (M : TwoMasses) (B : BraggLasers), ∀ (P₀ : Space3) {b : Space3 → ℝ} {d : ℝ}, 0 ≤ d →
        (∀ P K, ‖φ P K‖ ≤ b P) → Integrable (fun P => b P ^ 2) ρ →
        MeanSquareBound ρ φ b k n n' (M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3))) (d ^ 2) →
        MeanSquareBound ρ φ b k n n' (fun P => M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3)) P ^ 2) (3 * (d ^ 2) ^ 2) →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - (1 + ω) * (2 * β ^ 2 / (1 - β) ^ 2)) -
            ((1 + β) / (1 - β)) ^ 2 * B.cost d - 3 / 2 * (1 + 1 / ω) * B.mismatch ^ 2 - δ <
          pulsedCHSH M B ρ P₀ t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t ((h.memLp P).toLp (φ P))) (k • (n : Space3))
            (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, ε, hε0, hε1, hv, hF, hk₀, hall⟩ := H.exists_slow_pair h0 ha A hβ hβ1 (δ := δ / (1 + ω)) (by positivity)
  refine ⟨k₀, hk₀, fun {ρ φ} h k hk hb hA n n' hn hn' M B P₀ b d hd hφ hb2 h2 h4 => ?_⟩
  obtain ⟨hw, hV, -, hmom⟩ := hall h k hk hb (ae_of_all _ hA) n n' hn hn'
  obtain ⟨v, hv'⟩ : ∃ v : Space3 → ℝ, v = M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3)) := ⟨_, rfl⟩
  have cv : Continuous v := by rw [hv']; unfold TwoMasses.centreShift; fun_prop
  rw [← hv'] at h2
  simp only [← hv'] at h4
  have M1 := hmom cv h2.bound hφ (sq_nonneg d) h2.beam h2.scattered
  have M2 := hmom (ω := fun P => v P ^ 2) (cv.pow 2) h4.bound hφ (by positivity) h4.beam h4.scattered
  have p4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  have i2 := h4.bound
  have j2 := h4.total
  simp only [p4] at i2 j2 M2
  clear hmom hall hn hn' hb hA
  obtain ⟨r, hr, hprice⟩ := exists_pairPrice_le M B.errors P₀ (k • (n' : Space3) - k • (n : Space3)) hω (ε := δ / 8) (by positivity)
  obtain ⟨a, a', c, a0, a0', hc, hpoly, hsum⟩ := B.errors.exists_moments hd ω (ε := δ / 8) (by positivity)
  have c0 : 0 ≤ c := le_trans (by positivity) hc
  rw [← hv'] at hprice
  have qi : ∀ {f : Space3 → ℝ}, Integrable (fun P => v P ^ 2 * f P) ρ → Integrable (fun P => v P ^ 4 * f P) ρ → Integrable f ρ →
      Integrable (fun P => (a * v P ^ 2 + a' * v P ^ 4 + (c + δ / 8)) * f P) ρ := fun h1 h2 h3 => by
    refine (((h1.const_mul a).add (h2.const_mul a')).add (h3.const_mul (c + δ / 8))).congr (ae_of_all _ fun P => ?_)
    simp only [Pi.add_apply]; ring
  obtain ⟨η₀, hη₀, hη⟩ := LongTail.pulsed_pair_chsh H.core_lt H.tail_le M B h hb2 hφ P₀ hk.1 hω
    (q := fun P => a * v P ^ 2 + a' * v P ^ 4 + (c + δ / 8)) (by fun_prop) (fun P => by positivity) (qi h2.total j2 h.sq)
    (qi h2.bound i2 hb2) hr (fun P x hx => (hprice P x hx B B.covers_errors).trans (by linarith [hpoly (v P)])) hw (δ := δ / 8) (by positivity)
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  refine ⟨α, hα.mono fun t ht => lt_of_le_of_lt ?_ ht⟩
  -- the mean price
  have mo := LongTail.memLp_out H.core_lt H.tail_le h hk.1
  obtain ⟨C, hC, hCb⟩ := LongTail.exists_out_bound (L := L) H.core_lt H.tail_le hk.1
  have Nb : ∀ P, ‖L.outMomenta (φ P) (k • (n : Space3))‖ ^ 2 + ‖L.outMomenta (φ P) (k • (n' : Space3))‖ ^ 2 ≤ 2 * C ^ 2 * b P ^ 2 := fun P => by
    have h4 : ∀ m : Direction, ‖L.outMomenta (φ P) (k • (m : Space3))‖ ^ 2 ≤ (C * b P) ^ 2 := fun m =>
      pow_le_pow_left₀ (norm_nonneg _) (hCb _ _ (hφ P) (k • (m : Space3)) (by
        rw [LongTail.norm_ray hk.1]; exact ⟨by linarith [hk.1], by linarith [hk.1]⟩)) 2
    linarith [h4 n, h4 n', mul_pow C (b P) 2]
  have e5 := mean_price_le cv (integrable_weight (mo n) (mo n')) (fun P => by positivity) Nb h2.bound i2 rfl hw a0 a0' M1 M2 (c + δ / 8)
  have e6 := hsum _ _ (one_le_factor hβ hβ1) hF
  rw [p4] at e6
  exact price_numbers hδ (contrast_numbers hω.le hV hv) e5 e6

/-- The bound on the mean square of the Doppler shift `ħq·(P - P₀)/(m₁ + m₂)` of two Gaussian atoms. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.dopplerSpread (M : TwoMasses) (s₁ s₂ k : ℝ) (q : Space3) : ℝ :=
  (M.ħ * ‖q‖ / M.total) ^ 2 * totalSpread s₁ s₂ M.μ₁ M.μ₂ k

/-- **The Bell test on two Gaussian atoms with real Bragg pulses**, for any masses and widths. The atoms have the mean momenta `q₁`, `q₂`
and the widths `1/s₁`, `1/s₂`. The beam's share in both directions is at most `β < 1`, as in `two_gaussian_chsh`. With the mean square `X` of the Doppler shift,
`X = (ħ|q|/(m₁ + m₂))² (1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²)`, `a = s₁²μ₁² + s₂²μ₂²`, `q = k(n' - n)`, a slow enough pair gives
`S > 2√2(1 - (1 + ω)2β²/(1 - β)²) - ((1 + β)/(1 - β))² cost(√X) - (3/2)(1 + 1/ω)G² - δ`, with the cost of the four pulses from `BraggLasers.cost` and
the mismatch `G` of the two splitting pulses. The areas of the pulses may have any value. -/
theorem pulsed_two_gaussian_chsh (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β δ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hω : 0 < ω) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) (B : BraggLasers) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (q₁ q₂ : Space3) (n₀ n n' : Direction), M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(n : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(n' : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - (1 + ω) * (2 * β ^ 2 / (1 - β) ^ 2)) -
          ((1 + β) / (1 - β)) ^ 2 * B.cost (Real.sqrt (dopplerSpread M s₁ s₂ k (k • (n' : Space3) - k • (n : Space3)))) -
            3 / 2 * (1 + 1 / ω) * B.mismatch ^ 2 - δ <
        pulsedCHSH M B volume (q₁ + q₂) t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
          (((isPairWave_twoAtoms h₁ h₂ M.μ_add q₁ q₂).memLp P).toLp (twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, hk₀, hmain⟩ := H.pulsed_chsh_near_max h0 ha 1 hβ hβ1 hδ hω
  refine ⟨k₀, hk₀, fun k hk M B s₁ s₂ h₁ h₂ q₁ q₂ n₀ n n' hq hn hn' => ?_⟩
  have hk0 := hk.1
  have hμ := M.μ_add
  obtain ⟨q, hqd⟩ : ∃ q, q = k • (n' : Space3) - k • (n : Space3) := ⟨_, rfl⟩
  have e2 : ∀ P K, ‖twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P K‖ = pairAmp s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P K := fun P K => by
    rw [twoAtoms_eq hμ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; rfl
  have e3 := norm_integral_twoAtoms (s₁ := s₁) (s₂ := s₂) hμ q₁ q₂ k
  obtain ⟨hpos, hA, share⟩ := two_atoms_share (L := L) (β := β) ha h₁ h₂ hμ q₁ q₂ hk0 hq
  have hX : 0 ≤ dopplerSpread M s₁ s₂ k q := by
    have := (totalSpread_pos h₁ h₂ hμ k).le
    unfold dopplerSpread; positivity
  obtain ⟨c0, hc0⟩ := integral_twoAtoms_le h₁ h₂ hμ q₁ q₂
  have cn : Continuous fun P => ∫ K, ‖twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P K‖ ^ 2 := by
    have c1 : Continuous fun P => ‖((isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂).memLp P).toLp (twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P)‖ ^ 2 :=
      (isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂).cont_toLp.norm.pow 2
    simpa only [norm_toLp_sq] using c1
  -- one power of the Doppler shift
  have power : ∀ {v : Space3 → ℝ} {j : ℕ} {u Y : ℝ}, 0 ≤ u → (∀ P, v P ^ 2 = u * inner ℝ q (P - (q₁ + q₂)) ^ j) → Continuous v →
      (∀ m : Direction, ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ j * pairAmp s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P (k • (m : Space3)) ^ 2 ≤
        Y * ∫ P, pairAmp s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P (k • (m : Space3)) ^ 2) →
      ∫ P, inner ℝ q (P - (q₁ + q₂)) ^ j * (∫ e : Direction, pairAmp s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 ≤
        Y * ∫ P, (∫ e : Direction, pairAmp s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P (k • (e : Space3)) ∂solidAngle) ^ 2 →
      MeanSquareBound volume (twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂)
        (fun P => Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2))) k n n' v (u * Y) := by
    intro v j u Y hu ev cv r1 r2
    have ib : Integrable (fun P => v P ^ 2 * Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) ^ 2) := by
      refine ((integrable_pow_mul_sq h₁ h₂ q₁ q₂ q j).const_mul u).congr (ae_of_all _ fun P => ?_)
      dsimp only; rw [ev]; ring
    refine ⟨ib, ?_, fun m _ => ?_, ?_⟩
    · refine (ib.const_mul c0).mono' ((cv.pow 2).mul cn).aestronglyMeasurable (ae_of_all _ fun P => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun K => sq_nonneg _))]
      have := mul_le_mul_of_nonneg_left (hc0 P) (sq_nonneg (v P))
      linarith
    · simp only [ev, e2, mul_assoc u]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (r1 m) hu
    · simp only [ev, e3, mul_assoc u]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left r2 hu
  have cs : Continuous (M.centreShift (q₁ + q₂) q) := by unfold TwoMasses.centreShift; fun_prop
  have b1 := power (v := M.centreShift (q₁ + q₂) q) (j := 2) (u := (M.ħ / M.total) ^ 2) (by positivity)
    (fun P => by rw [TwoMasses.centreShift, mul_pow]) cs (fun m => (integral_moment_beam h₁ h₂ hμ q₁ q₂ hk0 hq q m).1)
    (integral_moment_scattered h₁ h₂ hμ q₁ q₂ hk0 hq q).1
  have b2 := power (v := fun P => M.centreShift (q₁ + q₂) q P ^ 2) (j := 4) (u := (M.ħ / M.total) ^ 4) (by positivity)
    (fun P => by rw [TwoMasses.centreShift]; ring) (cs.pow 2) (fun m => (integral_moment_beam h₁ h₂ hμ q₁ q₂ hk0 hq q m).2)
    (integral_moment_scattered h₁ h₂ hμ q₁ q₂ hk0 hq q).2
  have y1 : (M.ħ / M.total) ^ 2 * (‖q‖ ^ 2 * totalSpread s₁ s₂ M.μ₁ M.μ₂ k) = dopplerSpread M s₁ s₂ k q := by rw [dopplerSpread]; ring
  have y2 : (M.ħ / M.total) ^ 4 * (3 * (‖q‖ ^ 2 * totalSpread s₁ s₂ M.μ₁ M.μ₂ k) ^ 2) = 3 * dopplerSpread M s₁ s₂ k q ^ 2 := by
    rw [dopplerSpread]; ring
  rw [y1] at b1
  rw [y2] at b2
  rw [← hqd]
  exact hmain (isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂) k hk hpos hA n n' (share n hn) (share n' hn') M B (q₁ + q₂) (Real.sqrt_nonneg _)
    (fun P K => by rw [e2]; exact pairAmp_le h₁ h₂ hμ q₁ q₂ P K)
    (by simpa only [pow_zero, one_mul] using integrable_pow_mul_sq h₁ h₂ q₁ q₂ 0 0) (by rw [← hqd, Real.sq_sqrt hX]; exact b1) (by rw [← hqd, Real.sq_sqrt hX]; exact b2)

/-- **`S > 2√2 - δ` for two Gaussian atoms with real Bragg pulses**: for every `δ > 0`, any slow enough pair with a narrow enough
spread of momenta (both widths `1/s₁`, `1/s₂` reduced together, `l` large) and good enough pulses breaks the Bell inequality this
strongly. Good enough means short, with areas close to `π/2` and `π`, and with nearly equal splitting pulses. This holds in any two directions other than the beam's. -/
theorem pulsed_two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ : Space3) (n₀ n n' : Direction),
      M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ →
      ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ V₀ > (0 : ℝ), ∀ B : BraggLasers, B.Within V₀ →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 - δ <
          pulsedCHSH M B volume (q₁ + q₂) t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
            (((isPairWave_twoAtoms (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂).memLp P).toLp
              (twoAtoms (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ P))) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
            (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨β, hβ, hβ1, hv⟩ := exists_small_share (half_pos hδ)
  obtain ⟨k₀, hk₀, hmain⟩ := H.pulsed_two_gaussian_chsh h0 ha hβ.le hβ1 (δ := δ / 8) (ω := 1) (by positivity) one_pos
  refine ⟨k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ n₀ n n' hq hn hn' => ?_⟩
  obtain ⟨l₀, hl₀, hshare⟩ := exists_narrow_share ha h₁ h₂ M.μ_add hk.1 hn hn' hβ
  refine ⟨l₀, hl₀, fun {l} hl hlt => ?_⟩
  obtain ⟨a, b⟩ := hshare l hlt
  obtain ⟨X, hX⟩ : ∃ X, X = dopplerSpread M (l * s₁) (l * s₂) k (k • (n' : Space3) - k • (n : Space3)) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by
    have := (totalSpread_pos (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add k).le
    rw [hX]; unfold dopplerSpread; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = ((1 + β) / (1 - β)) ^ 2 := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨V₀, hV₀, cheap⟩ := BraggLasers.exists_cheap (ε := δ / 32) (by positivity) F0 (Real.sqrt_nonneg X)
  refine ⟨V₀, hV₀, fun B hB => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk M B (mul_pos hl h₁) (mul_pos hl h₂) q₁ q₂ n₀ n n' hq a b
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  refine ⟨α, hα.mono fun t ht => lt_of_le_of_lt ?_ ht⟩
  rw [← hX, ← hF]
  obtain ⟨p, p'⟩ := cheap B hB
  linarith

end SixTail

end PhyslibColdAtoms.Scattering
