/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulsedCollision
import PhyslibColdAtoms.Scattering.TotalMoments

/-!
# The Bell test on two Gaussian atoms with real Bragg pulses

## Overview

The Doppler shift of a pair comes from its total momentum, once the selections are small. It has the opposite sign for the two atoms. If the
two splitting pulses have the same Rabi frequency `Ω`, its first order drops out of `S` and the fourth order is left. A mirror pulse with
the Rabi frequency `Ω'` misses some atoms, in the second order. The bound of `TwoGaussianBell` goes down by these two terms.

## Key results

* `exists_pairPrice_le` : the price of the pulses for small selections, from the motion of the centre of mass.
* `dopplerSpread` : the bound `X` on the mean square of the Doppler shift.
* `SixTail.pulsed_chsh_near_max` : slow pairs with any correlation of total and relative momentum.
* `SixTail.pulsed_two_gaussian_chsh` : **the bound on `S`** for two Gaussian atoms of any masses and widths,
  `S > 2√2(1 - 2β²/(1 - β)²) - ((1 + β)/(1 - β))² (18X(1/Ω₁'² + 1/Ω₂'²) + 44X²/Ω⁴) - δ`.
* `SixTail.pulsed_two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs, narrow spreads of momenta and strong enough pulses.

## Hypotheses

Those of `PulsedCollision` and `TwoGaussians`. The two splitting pulses have the same Rabi frequency, the lasers are on resonance for the
mean total momentum, and the selections are small. The numbers `18` and `44` are not the best ones.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-! ## A. The price for small selections -/

section Price

variable (M : TwoMasses) (B : BraggLasers)

/-- The numbers for one atom, with the Doppler shift `v` of the centre and a small rest `e`. -/
lemma shift_bounds (v e : ℝ) : 33 / 2 * (v + e) ^ 2 ≤ 17 * v ^ 2 + 1000 * e ^ 2 ∧
    13 / 2 * (v + e) ^ 4 ≤ 7 * v ^ 4 + 2000000 * e ^ 4 := by
  have h1 : (v + e) ^ 2 ≤ 1.02 * v ^ 2 + 51 * e ^ 2 := by nlinarith [sq_nonneg (0.02 * v - e)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  constructor
  · nlinarith [sq_nonneg e, sq_nonneg v]
  · have h3 : (v + e) ^ 4 = ((v + e) ^ 2) ^ 2 := by ring
    rw [h3]
    nlinarith [sq_nonneg (v ^ 2 - 3500 * e ^ 2), sq_nonneg (v ^ 2), sq_nonneg (e ^ 2)]

/-- **The price of the pulses for small selections**, for two splitting pulses with the same Rabi frequency: only the motion of
the centre of mass is left. -/
theorem exists_pairPrice_le (hB : B.split₁ = B.split₂) (P₀ q : Space3) {κ ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ P x : Space3, ‖x‖ < r → pairPrice M B κ P₀ q P x ≤
      17 * (1 / B.mirror₁ ^ 2 + 1 / B.mirror₂ ^ 2) * M.centreShift P₀ q P ^ 2 + 14 / B.split₁ ^ 4 * M.centreShift P₀ q P ^ 4 + ε := by
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℝ, g = fun x => Real.sqrt 2 * (1 + 1 / κ) *
      ((M.ħ / M.m₁ * inner ℝ q x + M.ħ / M.m₂ * inner ℝ q x) / B.split₁) ^ 2 +
        1000 * ((M.ħ / M.m₁ * inner ℝ q x) ^ 2 / B.mirror₁ ^ 2 + (M.ħ / M.m₂ * inner ℝ q x) ^ 2 / B.mirror₂ ^ 2) +
          2000000 * ((M.ħ / M.m₁ * inner ℝ q x) ^ 4 / B.split₁ ^ 4 + (M.ħ / M.m₂ * inner ℝ q x) ^ 4 / B.split₁ ^ 4) := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; fun_prop
  have g0 : g 0 = 0 := by rw [hg]; simp
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 cg.continuousAt ε hε
  refine ⟨r, hr, fun P x hx => ?_⟩
  have h1 := hb (show dist x 0 < r by rwa [dist_zero_right])
  rw [g0, dist_zero_right, Real.norm_eq_abs] at h1
  refine le_trans ?_ (add_le_add_right ((le_abs_self _).trans h1.le) _)
  have s0 := B.split₁_pos
  have s1 := B.mirror₁_pos
  have s2 := B.mirror₂_pos
  rw [pairPrice, pulsePrice, ← hB, M.doppler₁_eq, M.doppler₂_eq, hg]
  dsimp only
  generalize M.centreShift P₀ q P = v
  generalize M.ħ / M.m₁ * inner ℝ q x = e₁
  generalize M.ħ / M.m₂ * inner ℝ q x = e₂
  obtain ⟨a1, a2⟩ := shift_bounds v e₁
  obtain ⟨b1, b2⟩ := shift_bounds v (-e₂)
  have c1 : 33 / 2 * ((-v - e₁) / B.mirror₁) ^ 2 ≤ (17 * v ^ 2 + 1000 * e₁ ^ 2) / B.mirror₁ ^ 2 := by
    rw [div_pow, mul_div_assoc', show (-v - e₁) ^ 2 = (v + e₁) ^ 2 by ring]; gcongr
  have c2 : 33 / 2 * ((v - e₂) / B.mirror₂) ^ 2 ≤ (17 * v ^ 2 + 1000 * e₂ ^ 2) / B.mirror₂ ^ 2 := by
    rw [neg_sq] at b1
    rw [div_pow, mul_div_assoc', sub_eq_add_neg]; gcongr
  have c3 : 13 / 2 * ((-v - e₁) / B.split₁) ^ 4 ≤ (7 * v ^ 4 + 2000000 * e₁ ^ 4) / B.split₁ ^ 4 := by
    rw [div_pow, mul_div_assoc', show (-v - e₁) ^ 4 = (v + e₁) ^ 4 by ring]; gcongr
  have c4 : 13 / 2 * ((v - e₂) / B.split₁) ^ 4 ≤ (7 * v ^ 4 + 2000000 * e₂ ^ 4) / B.split₁ ^ 4 := by
    rw [show (-e₂) ^ 4 = e₂ ^ 4 by ring] at b2
    rw [div_pow, mul_div_assoc', sub_eq_add_neg]; gcongr
  have c5 : (-v - e₁) / B.split₁ + (v - e₂) / B.split₁ = -((e₁ + e₂) / B.split₁) := by rw [← add_div, ← neg_div]; congr 1; ring
  rw [c5, neg_sq]
  have e3 : 17 * (1 / B.mirror₁ ^ 2 + 1 / B.mirror₂ ^ 2) * v ^ 2 + 14 / B.split₁ ^ 4 * v ^ 4 +
      (Real.sqrt 2 * (1 + 1 / κ) * ((e₁ + e₂) / B.split₁) ^ 2 + 1000 * (e₁ ^ 2 / B.mirror₁ ^ 2 + e₂ ^ 2 / B.mirror₂ ^ 2) +
        2000000 * (e₁ ^ 4 / B.split₁ ^ 4 + e₂ ^ 4 / B.split₁ ^ 4)) =
      Real.sqrt 2 * (1 + 1 / κ) * ((e₁ + e₂) / B.split₁) ^ 2 + (17 * v ^ 2 + 1000 * e₁ ^ 2) / B.mirror₁ ^ 2 +
        (17 * v ^ 2 + 1000 * e₂ ^ 2) / B.mirror₂ ^ 2 + (7 * v ^ 4 + 2000000 * e₁ ^ 4) / B.split₁ ^ 4 +
          (7 * v ^ 4 + 2000000 * e₂ ^ 4) / B.split₁ ^ 4 := by ring
  rw [e3]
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

/-- The numbers `18` and `44`. -/
lemma price_numbers {F F' X y z : ℝ} (hX : 0 ≤ X) (hF0 : 0 ≤ F) (hF : F' ≤ 22 / 21 * F) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    F' * (17 * y * X + 14 * z * (3 * X ^ 2)) ≤ F * (18 * X * y + 44 * X ^ 2 * z) := by
  have q1 : 0 ≤ F * (X * y) := by positivity
  have q2 : 0 ≤ F * (X ^ 2 * z) := by positivity
  calc _ ≤ 22 / 21 * F * (17 * y * X + 14 * z * (3 * X ^ 2)) := by gcongr
    _ ≤ _ := by linarith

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

/-- The last step of the bound in numbers. -/
lemma final_numbers {V β ε δ κ' F F' X y z I a a' : ℝ} (hδ : 0 < δ) (hκ' : κ' = δ / 32) (hV : 1 - 2 * ε ^ 2 / (1 - ε) ^ 2 ≤ V)
    (hV0 : 0 ≤ V) (hV1 : V ≤ 1)
    (hv : 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - δ / 2 < 2 * Real.sqrt 2 * (1 - 2 * ε ^ 2 / (1 - ε) ^ 2))
    (hX : 0 ≤ X) (hF0 : 0 ≤ F) (hF : F' ≤ 22 / 21 * F) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : a = 17 * y) (ha' : a' = 14 * z)
    (hI : I ≤ F' * (a * X + a' * (3 * X ^ 2)) + δ / 8) :
    2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) - F * (18 * X * y + 44 * X ^ 2 * z) - δ ≤
      2 * Real.sqrt 2 * ((1 + κ') * V - κ') - I - δ / 8 := by
  have e6 := price_numbers hX hF0 hF hy hz
  rw [ha, ha'] at hI
  have hr2 : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.2 (by norm_num)
  have e7 : 2 * Real.sqrt 2 * V - δ / 8 ≤ 2 * Real.sqrt 2 * ((1 + κ') * V - κ') := by
    have hκ0 : 0 ≤ κ' := by rw [hκ']; positivity
    have p1 : 2 * Real.sqrt 2 * (κ' * (1 - V)) ≤ 2 * 1.5 * (κ' * 1) := by gcongr; linarith
    have p2 : 2 * 1.5 * (κ' * 1) ≤ δ / 8 := by rw [hκ']; linarith
    linarith
  have e8 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * Real.sqrt 2)
  linarith

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- **Slow pairs and real pulses**, with any correlation of total and relative momentum. `X` bounds the mean square of the Doppler
shift of the centre of mass, and `3X²` that of its fourth power, in the beam and in the scattered atoms. -/
theorem pulsed_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ {ρ : Measure Space3} {φ : Space3 → Space3 → ℂ} (h : IsPairWave ρ φ), ∀ k ∈ Ioo 0 k₀,
      0 < ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
      (∀ P, ∫ e : Direction, ‖φ P (k • (e : Space3))‖ ∂solidAngle ≤
        A * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖) →
      ∀ n n' : Direction,
        ∫ P, ‖φ P (k • (n : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
        ∫ P, ‖φ P (k • (n' : Space3))‖ ^ 2 ∂ρ ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 ∂ρ →
      ∀ (M : TwoMasses) (B : BraggLasers), B.split₁ = B.split₂ → ∀ (P₀ : Space3) {b : Space3 → ℝ} {X : ℝ}, 0 ≤ X →
        (∀ P K, ‖φ P K‖ ≤ b P) → Integrable (fun P => b P ^ 2) ρ →
        MeanSquareBound ρ φ b k n n' (M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3))) X →
        MeanSquareBound ρ φ b k n n' (fun P => M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3)) P ^ 2) (3 * X ^ 2) →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
            ((1 + β) / (1 - β)) ^ 2 * (18 * X * (1 / B.mirror₁ ^ 2 + 1 / B.mirror₂ ^ 2) + 44 * X ^ 2 * (1 / B.split₁ ^ 4)) - δ <
          pulsedCHSH M B ρ P₀ t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t ((h.memLp P).toLp (φ P))) (k • (n : Space3))
            (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, ε, hε0, hε1, hv, hF, hk₀, hall⟩ := H.exists_slow_pair h0 ha A hβ hβ1 hδ
  refine ⟨k₀, hk₀, fun {ρ φ} h k hk hb hA n n' hn hn' M B hB P₀ b X hX hφ hb2 h2 h4 => ?_⟩
  obtain ⟨hw, hV, -, hmom⟩ := hall h k hk hb (ae_of_all _ hA) n n' hn hn'
  obtain ⟨v, hv'⟩ : ∃ v : Space3 → ℝ, v = M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3)) := ⟨_, rfl⟩
  have cv : Continuous v := by rw [hv']; unfold TwoMasses.centreShift; fun_prop
  rw [← hv'] at h2
  simp only [← hv'] at h4
  have M1 := hmom cv h2.bound hφ hX h2.beam h2.scattered
  have M2 := hmom (ω := fun P => v P ^ 2) (cv.pow 2) h4.bound hφ (by positivity) h4.beam h4.scattered
  have p4 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  have i2 := h4.bound
  have j2 := h4.total
  simp only [p4] at i2 j2 M2
  clear hmom hall hn hn' hb hA
  -- the last bit of the contrast and of the offsets
  obtain ⟨κ', hκ'⟩ : ∃ κ' : ℝ, κ' = δ / 32 := ⟨_, rfl⟩
  have hκ0 : 0 < κ' := by rw [hκ']; positivity
  obtain ⟨r, hr, hprice⟩ := exists_pairPrice_le M B hB P₀ (k • (n' : Space3) - k • (n : Space3)) (κ := κ') (ε := δ / 8) (by positivity)
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / B.mirror₁ ^ 2 + 1 / B.mirror₂ ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / B.split₁ ^ 4 := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; have := B.mirror₁_pos; have := B.mirror₂_pos; positivity
  have z0 : 0 ≤ z := by rw [hz]; have := B.split₁_pos; positivity
  have hz' : 14 / B.split₁ ^ 4 = 14 * z := by rw [hz]; ring
  obtain ⟨a, ha'⟩ : ∃ a, a = 17 * y := ⟨_, rfl⟩
  obtain ⟨a', ha''⟩ : ∃ a, a = 14 * z := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha']; positivity
  have a0' : 0 ≤ a' := by rw [ha'']; positivity
  rw [← hy, hz', ← ha', ← ha'', ← hv'] at hprice
  have qi : ∀ {f : Space3 → ℝ}, Integrable (fun P => v P ^ 2 * f P) ρ → Integrable (fun P => v P ^ 4 * f P) ρ → Integrable f ρ →
      Integrable (fun P => (a * v P ^ 2 + a' * v P ^ 4 + δ / 8) * f P) ρ := fun h1 h2 h3 => by
    refine (((h1.const_mul a).add (h2.const_mul a')).add (h3.const_mul (δ / 8))).congr (ae_of_all _ fun P => ?_)
    simp only [Pi.add_apply]; ring
  obtain ⟨η₀, hη₀, hη⟩ := LongTail.pulsed_pair_chsh H.core_lt H.tail_le M B h hb2 hφ P₀ hk.1 hκ0
    (q := fun P => a * v P ^ 2 + a' * v P ^ 4 + δ / 8) (by fun_prop) (fun P => by positivity) (qi h2.total j2 h.sq)
    (qi h2.bound i2 hb2) hr hprice hw (δ := δ / 8) (by positivity)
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
  have e5 := mean_price_le cv (integrable_weight (mo n) (mo n')) (fun P => by positivity) Nb h2.bound i2 rfl hw a0 a0' M1 M2 (δ / 8)
  rw [← hy, ← hz]
  exact final_numbers hδ hκ' hV (visibility_nonneg _ _ _) (visibility_le_one (mo n) (mo n')) hv hX (by positivity) hF y0 z0 ha' ha'' e5

/-- The bound on the mean square of the Doppler shift `ħq·(P - P₀)/(m₁ + m₂)` of two Gaussian atoms. -/
noncomputable def _root_.PhyslibColdAtoms.Scattering.dopplerSpread (M : TwoMasses) (s₁ s₂ k : ℝ) (q : Space3) : ℝ :=
  (M.ħ * ‖q‖ / M.total) ^ 2 * totalSpread s₁ s₂ M.μ₁ M.μ₂ k

/-- **The Bell test on two Gaussian atoms with real Bragg pulses**, for any masses and widths. The atoms have the mean momenta `q₁`, `q₂`
and the widths `1/s₁`, `1/s₂`. The beam's share in both directions is at most `β < 1`, as in `two_gaussian_chsh`. The two
splitting pulses have the Rabi frequency `Ω`, the two mirror pulses `Ω₁'` and `Ω₂'`. With the mean square `X` of the Doppler shift,
`X = (ħ|q|/(m₁ + m₂))² (1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²)`, `a = s₁²μ₁² + s₂²μ₂²`, `q = k(n' - n)`, a slow enough pair gives
`S > 2√2(1 - 2β²/(1 - β)²) - ((1 + β)/(1 - β))² (18X(1/Ω₁'² + 1/Ω₂'²) + 44X²/Ω⁴) - δ`. -/
theorem pulsed_two_gaussian_chsh (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) (B : BraggLasers) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (q₁ q₂ : Space3) (n₀ n n' : Direction), B.split₁ = B.split₂ → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(n : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(n' : Space3) - n₀‖ ^ 2)) ≤
        β * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2))))) →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
          ((1 + β) / (1 - β)) ^ 2 * (18 * dopplerSpread M s₁ s₂ k (k • (n' : Space3) - k • (n : Space3)) * (1 / B.mirror₁ ^ 2 + 1 / B.mirror₂ ^ 2) +
            44 * dopplerSpread M s₁ s₂ k (k • (n' : Space3) - k • (n : Space3)) ^ 2 * (1 / B.split₁ ^ 4)) - δ <
        pulsedCHSH M B volume (q₁ + q₂) t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
          (((isPairWave_twoAtoms h₁ h₂ M.μ_add q₁ q₂).memLp P).toLp (twoAtoms s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, hk₀, hmain⟩ := H.pulsed_chsh_near_max h0 ha 1 hβ hβ1 hδ
  refine ⟨k₀, hk₀, fun k hk M B s₁ s₂ h₁ h₂ q₁ q₂ n₀ n n' hB hq hn hn' => ?_⟩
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
  exact hmain (isPairWave_twoAtoms h₁ h₂ hμ q₁ q₂) k hk hpos hA n n' (share n hn) (share n' hn') M B hB (q₁ + q₂) (by exact hX)
    (fun P K => by rw [e2]; exact pairAmp_le h₁ h₂ hμ q₁ q₂ P K)
    (by simpa only [pow_zero, one_mul] using integrable_pow_mul_sq h₁ h₂ q₁ q₂ 0 0) (by rw [← hqd]; exact b1) (by rw [← hqd]; exact b2)

/-- **`S > 2√2 - δ` for two Gaussian atoms with real Bragg pulses**: for every `δ > 0`, any slow enough pair with a narrow enough
spread of momenta (both widths `1/s₁`, `1/s₂` reduced together, `l` large) and strong enough pulses breaks the Bell inequality this
strongly, in any two directions other than the beam's. -/
theorem pulsed_two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ : Space3) (n₀ n n' : Direction),
      M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ →
      ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ Ω₀ > (0 : ℝ), ∀ B : BraggLasers, B.split₁ = B.split₂ → Ω₀ < B.split₁ →
        Ω₀ < B.mirror₁ → Ω₀ < B.mirror₂ → ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, ∃ α : ℝ, ∀ᶠ t in atTop, 2 * Real.sqrt 2 - δ <
          pulsedCHSH M B volume (q₁ + q₂) t (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
            (((isPairWave_twoAtoms (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂).memLp P).toLp
              (twoAtoms (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ P))) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
            (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨β, hβ, hβ1, hv⟩ := exists_small_share hδ
  obtain ⟨k₀, hk₀, hmain⟩ := H.pulsed_two_gaussian_chsh h0 ha hβ.le hβ1 (δ := δ / 4) (by positivity)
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
  obtain ⟨C, hC⟩ : ∃ C, C = F * (36 * X + 44 * X ^ 2) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨max 1 (4 * C / δ), lt_max_of_lt_left one_pos, fun B hB g1 g2 g3 => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk M B (mul_pos hl h₁) (mul_pos hl h₂) q₁ q₂ n₀ n n' hB hq a b
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨α, hα⟩ := hη η hηm
  refine ⟨α, hα.mono fun t ht => lt_of_le_of_lt ?_ ht⟩
  rw [← hX, ← hF]
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = max 1 (4 * C / δ) := ⟨_, rfl⟩
  rw [← hΩ] at g1 g2 g3
  have o1 : 1 ≤ Ω := by rw [hΩ]; exact le_max_left _ _
  have o2 : 4 * C / δ ≤ Ω := by rw [hΩ]; exact le_max_right _ _
  have o0 : 0 < Ω := one_pos.trans_le o1
  have inv : ∀ {x : ℝ}, Ω < x → 1 / x ^ 2 ≤ 1 / Ω ∧ 1 / x ^ 4 ≤ 1 / Ω := fun hx => by
    have h1 := o1.trans hx.le
    exact ⟨one_div_le_one_div_of_le o0 (hx.le.trans (le_self_pow₀ h1 (by norm_num))),
      one_div_le_one_div_of_le o0 (hx.le.trans (le_self_pow₀ h1 (by norm_num)))⟩
  have p1 : F * (18 * X * (1 / B.mirror₁ ^ 2 + 1 / B.mirror₂ ^ 2) + 44 * X ^ 2 * (1 / B.split₁ ^ 4)) ≤
      F * (18 * X * (1 / Ω + 1 / Ω) + 44 * X ^ 2 * (1 / Ω)) := by
    have := (inv g2).1; have := (inv g3).1; have := (inv g1).2
    gcongr
  have p2 : F * (18 * X * (1 / Ω + 1 / Ω) + 44 * X ^ 2 * (1 / Ω)) = C / Ω := by rw [hC]; ring
  have p3 : C / Ω ≤ δ / 4 := by
    rw [div_le_iff₀ hδ] at o2
    rw [div_le_iff₀ o0]; linarith
  linarith

end SixTail

end PhyslibColdAtoms.Scattering
