/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulsedGaussianBell
import PhyslibColdAtoms.Scattering.CrossedShare
import PhyslibColdAtoms.Scattering.MissedCollision

/-!
# The Bell test on two Gaussian atoms with every pair that the detectors see

## Overview

Two Gaussian atoms collide, fly apart, and meet Bragg pulses of any shape, from laser
beams with a profile, which may have another strength on each path of an atom. The first atom is found near `kn` or `kn'`, the second near `-kn` or
`-kn'`, and all four combinations count. The total momentum lies in a window `|P - P₀| < w`. A crossed pair has a relative momentum
inside the sphere `|K| = k`, so energy conservation makes it rare. The atoms may start about any two places, so that they pass each other
at a distance or come at different times. That makes the scattered atoms rarer, and the two directions still get the same amplitude.

## Key results

* `flight_numbers`, `exists_turnPrice_le` : what two delays of the splitting pulses cost, for small selections.
* `SixTail.window_chsh_near_max` : slow pairs with any correlation of total and relative momentum.
* `SixTail.window_two_gaussian_chsh` : **the bound on `S`**, with selections that hold some Bell pairs, for two Gaussian atoms of any masses and widths. The splitting pulses come `T₁`
  and `T₂` later than at equal times of flight, and only `(T₁ - T₂)²` has a price. The distance between the places of the two atoms
  only enters the conditions for `β` and `γ`, by a factor `1 - ν`.
* `SixTail.window_two_gaussian_chsh_common` : **a common delay costs nothing**.
* `SixTail.window_two_gaussian_chsh_equal` : for two equal splitting pulses,
  `S > 2√2(1 - 2β²/(1 - β)²) - (1 + τ)((1 + β)/(1 - β))² cost(d) - (9 + 20/τ)(γ/(1 - β))² - δ`, with the largest Doppler shift `d` in the window and
  the cost of the pulses from `PulseErrors.cost`. **The areas of the pulses may be wrong, and by another amount for each atom.**
* `SixTail.window_two_gaussian_chsh_durations` : the same bound from the errors of the areas and the mean square durations of the pulses, for every shape.
* `SixTail.window_two_gaussian_chsh_near_max` : **`S > 2√2 - δ`** for slow pairs, narrow spreads of momenta, good enough pulses and
  nearly equal delays, for any window, and for any two places if the window is narrower than `k`.
* `SixTail.window_two_gaussian_chsh_drift` : the same when the beams change from trial to trial.

## Hypotheses

Those of `CrossedCollision` and `TwoGaussians`. The lasers are on resonance for the
mean total momentum, and the selections are small. Each bound holds for all beams with the same laser phase whose errors stay below one list
`PulseErrors`, from one time `t` on, so the beams may also change with `t`. The delays stay the same while the time `t` of the mirror pulses grows. The numbers
are not the best ones.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- What the crossed pairs cost, in numbers. -/
lemma cross_numbers {τ β γ u I w Z : ℝ} (hτ : 0 < τ) (hβ1 : β < 1) (hu : 0 < u) (hI : 0 < I)
    (hw : 2 * (20 / 21 * (1 - β) * u) ^ 2 * I ≤ w) (hZ : Z = 2 * (22 / 21 * γ * u) ^ 2 * I) :
    (4 + 16 / τ + 2 * Real.sqrt 2) * (Z / w) ≤ (9 + 20 / τ) * (γ / (1 - β)) ^ 2 := by
  have hβ : 0 < 1 - β := sub_pos.2 hβ1
  have hr2 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
  have h1 : Z / w ≤ 1.21 * (γ / (1 - β)) ^ 2 := by
    have h2 : 0 < 2 * (20 / 21 * (1 - β) * u) ^ 2 * I := by positivity
    calc Z / w ≤ Z / (2 * (20 / 21 * (1 - β) * u) ^ 2 * I) := div_le_div_of_nonneg_left (by rw [hZ]; positivity) h2 hw
      _ = 1.21 * (γ / (1 - β)) ^ 2 := by rw [hZ]; field_simp; ring
  have h3 : 0 ≤ (γ / (1 - β)) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ 16 / τ := by positivity
  have h5 : 0 ≤ Z / w := by
    have : 0 < 2 * (20 / 21 * (1 - β) * u) ^ 2 * I := by positivity
    exact div_nonneg (by rw [hZ]; positivity) (this.le.trans hw)
  calc _ ≤ (4 + 16 / τ + 2 * 1.415) * (1.21 * (γ / (1 - β)) ^ 2) := by gcongr
    _ = (8.2643 + 19.36 * (1 / τ)) * (γ / (1 - β)) ^ 2 := by ring
    _ ≤ (9 + 20 * (1 / τ)) * (γ / (1 - β)) ^ 2 := by
        have : 0 ≤ 1 / τ := by positivity
        gcongr <;> norm_num
    _ = _ := by ring

/-- **The price of the delays for small selections**: only the motion of the centre of mass is left, with the difference of the delays. -/
lemma exists_turnPrice_le (M : TwoMasses) (T₁ T₂ : ℝ) (P₀ q : Space3) {κ σ ε : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ P x : Space3, ‖x‖ < r → turnPrice κ σ (M.flightTurn T₁ T₂ P₀ q P x) ≤
      Real.sqrt 2 * 1.005 * (1 + κ) * (1 + 1 / σ) * (T₁ - T₂) ^ 2 * M.centreShift P₀ q P ^ 2 + ε := by
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℝ, g = fun x => Real.sqrt 2 * (1 + κ) * (1 + 1 / σ) *
    (201 * ((T₁ * (M.ħ / M.m₁) + T₂ * (M.ħ / M.m₂)) * inner ℝ q x) ^ 2) := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; fun_prop
  have g0 : g 0 = 0 := by rw [hg]; simp
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 cg.continuousAt ε hε
  refine ⟨r, hr, fun P x hx => ?_⟩
  have h1 := hb (show dist x 0 < r by rwa [dist_zero_right])
  rw [g0, dist_zero_right, Real.norm_eq_abs] at h1
  refine le_trans ?_ (add_le_add_right ((le_abs_self _).trans h1.le) _)
  rw [turnPrice, M.flightTurn_eq, hg]
  dsimp only
  generalize M.centreShift P₀ q P = v
  generalize (T₁ * (M.ħ / M.m₁) + T₂ * (M.ħ / M.m₂)) * inner ℝ q x = e
  generalize T₁ - T₂ = d
  have h2 : (d * v + e) ^ 2 ≤ 1.005 * (d * v) ^ 2 + 201 * e ^ 2 := by nlinarith [sq_nonneg (d * v - 200 * e)]
  calc _ ≤ Real.sqrt 2 * (1 + κ) * (1 + 1 / σ) * (1.005 * (d * v) ^ 2 + 201 * e ^ 2) := by gcongr
    _ = _ := by ring

/-- The last step of the bound in numbers, with the two delays: `x` is the price of the pulses in the moments, and `y` that of the delays. -/
lemma flight_numbers {u p g δ v I x y c d X F F' ω σ τ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hω : 0 < ω) (hτ : 0 < τ) (hX : 0 ≤ X) (hF0 : 0 ≤ F)
    (hF : F' ≤ 22 / 21 * F) (h1 : u - δ / 2 ≤ v) (hy : y = Real.sqrt 2 * 1.005 * (1 + ω) * (1 + 1 / σ) * d ^ 2)
    (h2 : I ≤ F' * ((1 + τ) * x + y * X) + ((1 + τ) * c + δ / 8)) (h3 : F' * x + c ≤ p + g + δ / 16 / (1 + τ)) :
    u - (1 + τ) * (p + g) - 3 / 2 * (1 + ω) * (1 + 1 / σ) * (F * (d ^ 2 * X)) - δ ≤ v - I - δ / 8 := by
  have hr2 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
  have e7 : F' * (y * X) ≤ 3 / 2 * (1 + ω) * (1 + 1 / σ) * (F * (d ^ 2 * X)) := by
    rw [hy]
    calc _ ≤ 22 / 21 * F * (1.415 * 1.005 * (1 + ω) * (1 + 1 / σ) * d ^ 2 * X) := by gcongr
      _ = 22 / 21 * 1.415 * 1.005 * ((1 + ω) * (1 + 1 / σ) * (F * (d ^ 2 * X))) := by ring
      _ ≤ 3 / 2 * ((1 + ω) * (1 + 1 / σ) * (F * (d ^ 2 * X))) := by gcongr; norm_num
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 + τ)
  have h5 : (1 + τ) * (δ / 16 / (1 + τ)) = δ / 16 := by field_simp
  linarith

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- At low energy the scattering amplitude is hardly above `|a|` in any direction. -/
lemma exists_amplitude_le (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ e n : Direction, ‖L.fullAmplitude k e n‖ ≤ 22 / 21 * |L.scatteringLength| := by
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  obtain ⟨k₀, hk₀, hiso⟩ := H.exists_isotropic h0 ha (ρ := 1 / 100) (by norm_num)
  have low : ∀ᶠ k in 𝓝[>] (0 : ℝ), ‖L.amplitude k‖ < 103 / 100 * |L.scatteringLength| := by
    have h1 := ((L.tendsto_amplitude h0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).norm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at h1
    exact h1.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k₁, hk₁, hlow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 low
  refine ⟨min k₀ k₁, lt_min hk₀ hk₁, fun k hk e n => ?_⟩
  have h1 := (hiso k ⟨hk.1, hk.2.trans_le (min_le_left _ _)⟩).2 e n
  have h2 : ‖L.amplitude k‖ < 103 / 100 * |L.scatteringLength| := hlow ⟨hk.1, hk.2.trans_le (min_le_right _ _)⟩
  have h3 := norm_add_le (L.fullAmplitude k e n - L.amplitude k) (L.amplitude k)
  rw [sub_add_cancel] at h3
  linarith

/-- **Slow pairs, real pulses and every pair that the detectors see**, with any correlation of total and relative momentum. The crossed
pairs number at most `γ²` for each scattered pair in the two directions, and `τ` shares the interference between the price of the pulses
and that of the crossed pairs. The splitting pulses come `T₁` and `T₂` too late, and `σ` shares the turn of the phase between the
contrast and a price of its own. `ω` does the same for the mismatch of the two splitting pulses. -/
theorem window_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (A : ℝ) {β γ δ σ τ ω : ℝ} (hβ : 0 ≤ β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hω : 0 < ω) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∀ {φ : Space3 → Space3 → ℂ} (h : IsPairWave (volume : Measure Space3) φ) {W : Set Space3}, MeasurableSet W → ∀ k ∈ Ioo 0 k₀,
      0 < ∫ P in W, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 →
      (∀ᵐ P ∂(volume.restrict W), ∫ e : Direction, ‖φ P (k • (e : Space3))‖ ∂solidAngle ≤
        A * ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖) →
      ∀ n n' : Direction,
        ∫ P in W, ‖φ P (k • (n : Space3))‖ ^ 2 ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P in W, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 →
        ∫ P in W, ‖φ P (k • (n' : Space3))‖ ^ 2 ≤ (β * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
          ∫ P in W, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 →
      ∀ (M : TwoMasses) (E : PulseErrors) (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ (T₁ T₂ : ℝ) (P₀ : Space3) {b : Space3 → ℝ} {d : ℝ}, 0 ≤ d →
        (∀ P K, ‖φ P K‖ ≤ b P) → Integrable (fun P => b P ^ 2) →
        MeanSquareBound (volume.restrict W) φ b k n n' (M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3))) (d ^ 2) →
        MeanSquareBound (volume.restrict W) φ b k n n' (fun P => M.centreShift P₀ (k • (n' : Space3) - k • (n : Space3)) P ^ 2) (3 * (d ^ 2) ^ 2) →
        (∀ ζ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x : Space3, ‖x‖ < r →
          ∫ P in W, (‖L.outMomenta (φ (P - (k • (n' : Space3) - k • (n : Space3)))) (crossPoint M (k • (n : Space3)) (k • (n' : Space3)) + x)‖ ^ 2 +
            ‖L.outMomenta (φ (P + (k • (n' : Space3) - k • (n : Space3)))) (crossPoint M (k • (n' : Space3)) (k • (n : Space3)) + x)‖ ^ 2) ≤
          2 * (22 / 21 * γ * (k / (2 * Real.pi) * |L.scatteringLength|)) ^ 2 *
            (∫ P in W, ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2) + ζ) →
        ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in W, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (φ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits E χ P₀ (k • (n : Space3)) (k • (n' : Space3)) W r₀ → 2 * Real.sqrt 2 * (1 - (1 + (ω + σ + ω * σ)) * (2 * β ^ 2 / (1 - β) ^ 2)) -
            (1 + τ) * (((1 + β) / (1 - β)) ^ 2 * E.cost d + 3 / 2 * (1 + 1 / ω) * E.mismatch ^ 2) -
            3 / 2 * (1 + ω) * (1 + 1 / σ) * (((1 + β) / (1 - β)) ^ 2 * ((T₁ - T₂) ^ 2 * d ^ 2)) -
            (9 + 20 / τ) * (γ / (1 - β)) ^ 2 - δ <
          windowCHSH M B W P₀ t T₁ T₂ (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t ((h.memLp P).toLp (φ P))) (k • (n : Space3))
            (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, ε, hε0, hε1, hv, hF, hk₀, hall⟩ := H.exists_slow_pair h0 ha A hβ hβ1 (δ := δ / (1 + (ω + σ + ω * σ))) (by positivity)
  refine ⟨k₀, hk₀, fun {φ} h W mW k hk hb hA n n' hn hn' M E χ r₀ hr₀ T₁ T₂ P₀ b d hd hφ hb2 h2 h4 hZ => ?_⟩
  obtain ⟨hw, hV, hW, hmom⟩ := hall (h.restrict W) k hk hb hA n n' hn hn'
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
  clear hmom hall hn hn' hA
  have τ1 : 0 < 1 + τ := by linarith
  obtain ⟨r, hr, hprice⟩ := exists_pairPrice_le M E P₀ (k • (n' : Space3) - k • (n : Space3)) hω (ε := δ / 16 / (1 + τ)) (by positivity)
  obtain ⟨r', hr', hturn⟩ := exists_turnPrice_le M T₁ T₂ P₀ (k • (n' : Space3) - k • (n : Space3)) hω hσ (ε := δ / 16) (by positivity)
  obtain ⟨m, m', c, m0, m0', hc, hpoly, hsum⟩ := E.exists_moments hd ω (ε := δ / 16 / (1 + τ)) (by positivity)
  have c0 : 0 ≤ c := le_trans (by positivity) hc
  rw [← hv'] at hprice hturn
  obtain ⟨y, hy⟩ : ∃ y, y = Real.sqrt 2 * 1.005 * (1 + ω) * (1 + 1 / σ) * (T₁ - T₂) ^ 2 := ⟨_, rfl⟩
  rw [← hy] at hturn
  have y0 : 0 ≤ y := by rw [hy]; positivity
  obtain ⟨a, ha'⟩ : ∃ a, a = (1 + τ) * m + y := ⟨_, rfl⟩
  obtain ⟨a', ha''⟩ : ∃ a, a = (1 + τ) * m' := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha']; positivity
  have a0' : 0 ≤ a' := by rw [ha'']; positivity
  have qi : ∀ {f : Space3 → ℝ}, IntegrableOn (fun P => v P ^ 2 * f P) W → IntegrableOn (fun P => v P ^ 4 * f P) W → IntegrableOn f W →
      IntegrableOn (fun P => (a * v P ^ 2 + a' * v P ^ 4 + ((1 + τ) * c + δ / 8)) * f P) W := fun h1 h2 h3 => by
    refine (((h1.const_mul a).add (h2.const_mul a')).add (h3.const_mul ((1 + τ) * c + δ / 8))).congr (ae_of_all _ fun P => ?_)
    simp only [Pi.add_apply]; ring
  obtain ⟨η₀, hη₀, hη⟩ := LongTail.window_pair_chsh H.core_lt H.tail_le M h hb2 hφ P₀ mW hk.1 hω hσ hτ
    (q := fun P => a * v P ^ 2 + a' * v P ^ 4 + ((1 + τ) * c + δ / 8)) (by fun_prop) (fun P => by positivity) (qi h2.total j2 h.sq.integrableOn)
    (qi h2.bound i2 hb2.integrableOn) (lt_min (lt_min hr hr') hr₀) (T₁ := T₁) (T₂ := T₂) χ hw hZ (δ := δ / 8) (by positivity)
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨held, α, hα⟩ := hη η hηm
  refine ⟨held, α, hα.mono fun t ht B hB => lt_of_le_of_lt ?_ (ht B hB.phase fun P hP x hx => ⟨_, hB.price P hP x (hx.trans_le (min_le_right _ _)) ω hω, by
    have h5 := mul_le_mul_of_nonneg_left ((hprice P x (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).trans (add_le_add_left (hpoly (v P)) _)) τ1.le
    have h6 := hturn P x (hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine (add_le_add h5 h6).trans (le_of_eq ?_)
    rw [ha', ha'']; field_simp; ring⟩)⟩
  -- the mean price
  have mo := LongTail.memLp_out H.core_lt H.tail_le (h.restrict W) hk.1
  obtain ⟨C, hC, hCb⟩ := LongTail.exists_out_bound (L := L) H.core_lt H.tail_le hk.1
  have Nb : ∀ P, ‖L.outMomenta (φ P) (k • (n : Space3))‖ ^ 2 + ‖L.outMomenta (φ P) (k • (n' : Space3))‖ ^ 2 ≤ 2 * C ^ 2 * b P ^ 2 := fun P => by
    have h4 : ∀ m : Direction, ‖L.outMomenta (φ P) (k • (m : Space3))‖ ^ 2 ≤ (C * b P) ^ 2 := fun m =>
      pow_le_pow_left₀ (norm_nonneg _) (hCb _ _ (hφ P) (k • (m : Space3)) (by
        rw [LongTail.norm_ray hk.1]; exact ⟨by linarith [hk.1], by linarith [hk.1]⟩)) 2
    linarith [h4 n, h4 n', mul_pow C (b P) 2]
  have e5 := mean_price_le cv (integrable_weight (mo n) (mo n')) (fun P => by positivity) Nb h2.bound i2 rfl hw a0 a0' M1 M2 ((1 + τ) * c + δ / 8)
  have e9 := hsum _ _ (one_le_factor hβ hβ1) hF
  rw [p4] at e9
  have e6 := flight_numbers (u := 2 * Real.sqrt 2 * (1 - (1 + (ω + σ + ω * σ)) * (2 * β ^ 2 / (1 - β) ^ 2))) hδ hσ hω hτ (sq_nonneg d) (sq_nonneg _)
    hF (contrast_numbers (by positivity) hV hv) hy (x := m * d ^ 2 + m' * (3 * d ^ 4)) (c := c)
    (e5.trans (le_of_eq (by rw [ha', ha'']; ring))) e9
  have hu : 0 < k / (2 * Real.pi) * |L.scatteringLength| := by
    have := hk.1; have := Real.pi_pos; have := abs_pos.2 ha; positivity
  have e7 := cross_numbers (γ := γ) hτ hβ1 hu hb hW rfl
  have comb : ∀ a f h d v i g c x : ℝ, a - f - h - d ≤ v - i - g → c ≤ x → a - f - h - x - d ≤ v - i - c - g := fun a f h d v i g c x h1 h2 => by
    linarith
  exact comb _ _ _ _ _ _ _ _ _ e6 e7

end SixTail

/-! ## B. Two Gaussian atoms -/

/-- A factor that is bounded in the window has a bounded mean there. -/
lemma meanSquareBound_of_le {W : Set Space3} (hW : MeasurableSet W) {φ : Space3 → Space3 → ℂ} (h : IsPairWave (volume : Measure Space3) φ)
    {b : Space3 → ℝ} (hb2 : Integrable fun P => b P ^ 2) (hφ : ∀ P K, ‖φ P K‖ ≤ b P) {k : ℝ} (n n' : Direction) {v : Space3 → ℝ}
    (cv : Continuous v) {Y : ℝ} (hv : ∀ P ∈ W, v P ^ 2 ≤ Y)
    (hI : Integrable fun P => ‖∫ e : Direction, φ P (k • (e : Space3)) ∂solidAngle‖ ^ 2) : MeanSquareBound (volume.restrict W) φ b k n n' v Y := by
  have key : ∀ {f : Space3 → ℝ}, (∀ P, 0 ≤ f P) → Integrable f → Integrable (fun P => v P ^ 2 * f P) (volume.restrict W) ∧
      ∫ P in W, v P ^ 2 * f P ≤ Y * ∫ P in W, f P := fun {f} f0 hf => by
    have a1 : ∀ᵐ P ∂(volume.restrict W), v P ^ 2 * f P ≤ Y * f P := by
      filter_upwards [ae_restrict_mem hW] with P hP
      exact mul_le_mul_of_nonneg_right (hv P hP) (f0 P)
    have i1 : Integrable (fun P => v P ^ 2 * f P) (volume.restrict W) := by
      refine (hf.integrableOn.const_mul Y).mono' ((cv.pow 2).aestronglyMeasurable.mul hf.integrableOn.aestronglyMeasurable) ?_
      filter_upwards [a1] with P hP
      rwa [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (f0 P))]
    exact ⟨i1, by rw [← integral_const_mul]; exact integral_mono_ae i1 (hf.integrableOn.const_mul Y) a1⟩
  refine ⟨(key (fun P => sq_nonneg _) hb2).1, (key (fun P => integral_nonneg fun K => sq_nonneg _) h.sq).1, fun m _ => ?_,
    (key (fun P => sq_nonneg _) hI).2⟩
  have c1 : Continuous fun P => φ P (k • (m : Space3)) := h.cont.comp (continuous_id.prodMk continuous_const)
  refine (key (fun P => sq_nonneg _) (hb2.mono' (c1.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun P => ?_))).2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hφ P _) 2

/-- The width of the relative momentum when both beams are narrowed by the same factor. -/
lemma relativeWidthSq_scale {s₁ s₂ μ₁ μ₂ l : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hl : l ≠ 0) :
    relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ = l ^ 2 * relativeWidthSq s₁ s₂ μ₁ μ₂ := by
  have := (totalWidth_pos h₁ h₂ hμ).ne'
  rw [relativeWidthSq, relativeWidthSq]
  have e : (l * s₁) ^ 2 * μ₁ ^ 2 + (l * s₂) ^ 2 * μ₂ ^ 2 = l ^ 2 * (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) := by ring
  rw [e]
  field_simp

/-- Narrow beams make the crossed pairs rare. -/
lemma eventually_narrow {a : ℝ} (ha : 0 < a) {s₁ s₂ μ₁ μ₂ k γ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hk0 : 0 < k) (hγ : 0 < γ)
    {K₀ c : Space3} (hc : ‖c‖ < k) (hK : ‖K₀‖ = k) : ∀ᶠ l : ℝ in atTop,
      2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * ‖c - K₀‖ ^ 2)) +
        ((l * s₁) ^ 2 + (l * s₂) ^ 2) / relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ *
          Real.exp (-(relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * (k - ‖c‖) ^ 2)) * (k * a) ≤
        γ * (k * a * (1 - Real.exp (-(4 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2))))) := by
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  have hd : 0 < ‖c - K₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by rw [h, hK] at hc; exact lt_irrefl _ hc)
  have hd' : 0 < k - ‖c‖ := sub_pos.2 hc
  obtain ⟨u, hu⟩ : ∃ u, u = (s₁ ^ 2 + s₂ ^ 2) * k ^ 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖c - K₀‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖c‖) ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ μ₁ μ₂ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have hv0 : 0 < v := by rw [hv]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  have t0 : Tendsto (fun l : ℝ => l ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have t1 : Tendsto (fun x : ℝ => 2 * (x * u) * Real.exp (-(x * v))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_mul_const hv0)
    have h2 := h1.const_mul (2 * u / v)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id, pow_one]
    have := hv0.ne'
    field_simp
  have t2 : Tendsto (fun x : ℝ => r * Real.exp (-(x * w)) * (k * a)) atTop (𝓝 (r * 0 * (k * a))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hw0)).const_mul r).mul_const _
  have t3 : Tendsto (fun x : ℝ => γ * (k * a * (1 - Real.exp (-(4 * (x * u)))))) atTop (𝓝 (γ * (k * a * (1 - 0)))) := by
    refine ((tendsto_const_nhds.sub ?_).const_mul _).const_mul _
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id.atTop_mul_const hu0).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have h3 := ((t1.add t2).comp t0).eventually_lt (t3.comp t0) (by rw [mul_zero, zero_mul, add_zero, sub_zero, mul_one]; positivity)
  filter_upwards [h3, eventually_gt_atTop (0 : ℝ)] with l h4 hl
  have eσ := relativeWidthSq_scale h₁ h₂ hμ hl.ne'
  have a1 : ((l * s₁) ^ 2 + (l * s₂) ^ 2) * k ^ 2 = l ^ 2 * u := by rw [hu]; ring
  have a2 : relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * ‖c - K₀‖ ^ 2 = l ^ 2 * v := by rw [eσ, hv]; ring
  have a3 : relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ * (k - ‖c‖) ^ 2 = l ^ 2 * w := by rw [eσ, hw]; ring
  have a4 : ((l * s₁) ^ 2 + (l * s₂) ^ 2) / relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ = r := by rw [eσ, hr]; field_simp
  rw [a1, a2, a3, a4]
  exact h4.le

/-- Narrow beams leave the scattered atoms in any window of the total momentum. -/
lemma eventually_window {s₁ s₂ μ₁ μ₂ w θ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (hw : 0 < w) (hθ : 0 < θ) :
    ∀ᶠ l : ℝ in atTop, 2 * (((l * s₁) ^ 2 + (l * s₂) ^ 2) / relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂) *
      Real.exp (-(((l * s₁) ^ 2 * μ₁ ^ 2 + (l * s₂) ^ 2 * μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ := by
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  obtain ⟨r, hr⟩ : ∃ r, r = (s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ μ₁ μ₂ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (s₁ ^ 2 * μ₁ ^ 2 + s₂ ^ 2 * μ₂ ^ 2) * w ^ 2 / 2 := ⟨_, rfl⟩
  have hv0 : 0 < v := by have := totalWidth_pos h₁ h₂ hμ; rw [hv]; positivity
  have t0 : Tendsto (fun l : ℝ => l ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have t1 : Tendsto (fun x : ℝ => 2 * r * Real.exp (-(x * v))) atTop (𝓝 (2 * r * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hv0)).const_mul _
  filter_upwards [(t1.comp t0).eventually_lt_const (show 2 * r * 0 < θ by rw [mul_zero]; exact hθ), eventually_gt_atTop (0 : ℝ)] with l h4 hl
  have a1 : ((l * s₁) ^ 2 * μ₁ ^ 2 + (l * s₂) ^ 2 * μ₂ ^ 2) * w ^ 2 / 2 = l ^ 2 * v := by rw [hv]; ring
  have a4 : ((l * s₁) ^ 2 + (l * s₂) ^ 2) / relativeWidthSq (l * s₁) (l * s₂) μ₁ μ₂ = r := by
    rw [relativeWidthSq_scale h₁ h₂ hμ hl.ne', hr]; field_simp
  rw [a1, a4]
  exact h4.le

namespace SixTail

variable {L : LongTail} {D R κ : ℝ} (H : SixTail L D R κ)
include H

/-- The number of crossed pairs of two Gaussian atoms near one point `c`, for small offsets `x`. -/
lemma exists_cross_near {k₀ A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ k ∈ Ioo 0 k₀, ∀ e n : Direction, ‖L.fullAmplitude k e n‖ ≤ A)
    {s₁ s₂ μ₁ μ₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hμ : μ₁ + μ₂ = 1) (q₁ q₂ x₁ x₂ : Space3) {k : ℝ} (hk : 0 < k) {n₀ : Direction}
    (hq : μ₂ • q₁ - μ₁ • q₂ = k • (n₀ : Space3)) (W : Set Space3) {c : Space3} (hc : ‖c‖ < k₀) (s : Space3) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ r > (0 : ℝ), ∀ x : Space3, ‖x‖ < r →
      IntegrableOn (fun P => ‖L.outMomenta (twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ (P + s)) (c + x)‖ ^ 2) W ∧
      ∫ P in W, ‖L.outMomenta (twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ (P + s)) (c + x)‖ ^ 2 ≤ pairNumber s₁ s₂ μ₁ μ₂ *
        (Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
          A / (2 * relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖c‖) ^ 2))) ^ 2 + ζ := by
  obtain ⟨g, hg⟩ : ∃ g : Space3 → ℝ, g = fun x => pairNumber s₁ s₂ μ₁ μ₂ *
    (Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖c + x - k • (n₀ : Space3)‖ ^ 2)) +
      A / (2 * relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖c + x‖) ^ 2))) ^ 2 := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; fun_prop
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 cg.continuousAt ζ hζ
  refine ⟨min r (k₀ - ‖c‖), lt_min hr (sub_pos.2 hc), fun x hx => ?_⟩
  have h1 := hb (show dist x 0 < r by rw [dist_zero_right]; exact hx.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.1 h1).2
  have hK : ‖c + x‖ < k₀ := (norm_add_le c x).trans_lt (by linarith [hx.trans_le (min_le_right r (k₀ - ‖c‖))])
  obtain ⟨i1, h3⟩ := integral_out_le h₁ h₂ hμ q₁ q₂ hk hq (L := L) (norm_twoAtomsAt hμ q₁ q₂ x₁ x₂) (K := c + x) hA0
    (fun h0 => hA _ ⟨norm_pos_iff.2 h0, hK⟩) (LongTail.continuous_out_point H.core_lt H.tail_le (isPairWave_twoAtomsAt h₁ h₂ hμ q₁ q₂ x₁ x₂) _)
  have i2 : Integrable fun P => ‖L.outMomenta (twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ (P + s)) (c + x)‖ ^ 2 := i1.comp_add_right s
  refine ⟨i2.integrableOn, (setIntegral_le_integral i2 (ae_of_all _ fun P => sq_nonneg _)).trans ?_⟩
  rw [integral_add_right_eq_self (fun P => ‖L.outMomenta (twoAtomsAt s₁ s₂ μ₁ μ₂ q₁ q₂ x₁ x₂ P) (c + x)‖ ^ 2) s]
  have e0 : g 0 = pairNumber s₁ s₂ μ₁ μ₂ * (Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
      A / (2 * relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖c‖) ^ 2))) ^ 2 := by
    rw [hg]; simp only [add_zero]
  have e1 : g x = pairNumber s₁ s₂ μ₁ μ₂ * (Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * ‖c + x - k • (n₀ : Space3)‖ ^ 2)) +
      A / (2 * relativeWidthSq s₁ s₂ μ₁ μ₂ * k) * Real.exp (-(relativeWidthSq s₁ s₂ μ₁ μ₂ * (k - ‖c + x‖) ^ 2))) ^ 2 := by rw [hg]
  rw [← e0]
  rw [← e1] at h3
  linarith

/-- **The Bell test on two Gaussian atoms with every pair that the detectors see**, for any masses and widths. With `s² = s₁² + s₂²`,
`a = s₁²μ₁² + s₂²μ₂²` and the width of the relative momentum `1/σ² = μ₂²/s₁² + μ₁²/s₂²`:
* the window `|P - P₀| < w` holds the scattered atoms up to the part `θ ≥ 2(s²/σ²) e^{-aw²/2}` of their amplitude;
* the atoms start about any places `x₁`, `x₂`, and the scattered amplitude loses at most the part `ν` to the distance between them, with
  `|x₁ - x₂|² ≤ 2νs²(1 - w/k)` unless `x₁ = x₂`;
* the beam's share in both directions is at most `β`, as in `two_gaussian_chsh`;
* the crossed pairs, at the relative momenta `c = μ₂p + μ₁p'` and `μ₂p' + μ₁p`, have at most the part `γ` of the scattered amplitude. Their
  own part is the one of the beam at `c`, and `(s²/σ²) e^{-σ²(k - |c|)²}` from the collision, with `|c|² = k² - μ₁μ₂|p' - p|²`.

The mirror pulses come a time `t` after the collision, and the splitting pulses `t + T₁` and `t + T₂` after them. A slow enough pair then
gives `S > 2√2(1 - (1 + ω)(1 + σ)2β²/(1 - β)²) - (1 + τ)(((1 + β)/(1 - β))² cost(d) + (3/2)(1 + 1/ω)G²) -
(3/2)(1 + ω)(1 + 1/σ)((1 + β)/(1 - β))²(T₁ - T₂)²d² - (9 + 20/τ)(γ/(1 - β))² - δ`, with the largest Doppler shift `d = ħ|p' - p|w/(m₁ + m₂)` in
the window, the cost of the four pulses from `PulseErrors.cost`, and the mismatch `G = ∫|Ω - Ω'|dt` of the two splitting pulses. **The areas of the pulses may
have any value, and may differ from atom to atom and from path to path.** `E` lists the largest errors of the pulses that the pairs in the window see: a wrong area adds `|cos(A/2)|` to the amplitude that a mirror pulse misses, and `|cos A|` to the bias of a splitting pulse. -/
theorem window_two_gaussian_chsh (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β γ θ δ ν σ τ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hθ1 : θ < 1) (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < δ) (hω : 0 < ω) (hσ : 0 < σ) (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) (E : PulseErrors) (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ}, 0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) * Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ →
      (∀ m ∈ ({n, n'} : Set Direction),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
          β * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      (∀ c ∈ ({crossPoint M (k • (n : Space3)) (k • (n' : Space3)), crossPoint M (k • (n' : Space3)) (k • (n : Space3))} : Set Space3),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
          (s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * (k - ‖c‖) ^ 2)) *
            (k * |L.scatteringLength|) ≤
          γ * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      ∀ T₁ T₂ : ℝ, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ →
        2 * Real.sqrt 2 * (1 - (1 + (ω + σ + ω * σ)) * (2 * β ^ 2 / (1 - β) ^ 2)) -
          (1 + τ) * (((1 + β) / (1 - β)) ^ 2 * E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) + 3 / 2 * (1 + 1 / ω) * E.mismatch ^ 2) -
          3 / 2 * (1 + ω) * (1 + 1 / σ) * (((1 + β) / (1 - β)) ^ 2 * ((T₁ - T₂) ^ 2 *
            (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ^ 2)) - (9 + 20 / τ) * (γ / (1 - β)) ^ 2 - δ <
        windowCHSH M B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T₁ T₂ (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
          (((isPairWave_twoAtomsAt h₁ h₂ M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  have hπ := Real.pi_pos
  obtain ⟨k₁, hk₁, hmain⟩ := H.window_chsh_near_max h0 ha (1 / (1 - ν)) (γ := γ) hβ hβ1 hδ hω hσ hτ
  obtain ⟨k₂, hk₂, hamp⟩ := H.exists_amplitude_le h0 ha
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun k hk' M E₀ χ r₀ hr₀ s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hx₀ hθ hbeam hcross T₁ T₂ => ?_⟩
  have hk : k ∈ Ioo 0 k₁ := ⟨hk'.1, hk'.2.trans_le (min_le_left _ _)⟩
  have hkA : k < k₂ := hk'.2.trans_le (min_le_right _ _)
  have hk0 := hk.1
  have hμ := M.μ_add
  have hN := pairNumber_pos h₁ h₂ hμ
  have hσ := relativeWidthSq_pos h₁ h₂ hμ
  have pw := isPairWave_twoAtomsAt h₁ h₂ hμ q₁ q₂ x₁ x₂
  have e2 := norm_twoAtomsAt (s₁ := s₁) (s₂ := s₂) hμ q₁ q₂ x₁ x₂
  have hμ₁ : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have hμ₂ : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  have hν' : 0 < 1 - ν := sub_pos.2 hν1
  obtain ⟨hA, win⟩ := twoAtomsAt_window h₁ h₂ hμ q₁ q₂ x₁ x₂ hk0 hq hμ₁.le hμ₂.le hν hν1 hx₀ hw.le hθ1.le hθ
  have hS := integrable_twoAtomsAt_sum h₁ h₂ hμ q₁ q₂ x₁ x₂ k
  -- the scattered atoms in the window
  obtain ⟨y, hy⟩ : ∃ y, y = (s₁ ^ 2 + s₂ ^ 2) * k ^ 2 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  obtain ⟨E, hE⟩ : ∃ E, E = 1 - Real.exp (-(4 * y)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE, sub_pos, Real.exp_lt_one_iff]; linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = (1 - ν) * (1 - θ) * (Real.pi * E / y) := ⟨_, rfl⟩
  have hθ' : 0 < 1 - θ := sub_pos.2 hθ1
  have hJ0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = k / (2 * Real.pi) * |L.scatteringLength| := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ P in Metric.ball (q₁ + q₂) w,
    ‖∫ e : Direction, twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P (k • (e : Space3)) ∂solidAngle‖ ^ 2 := ⟨_, rfl⟩
  have hNI : pairNumber s₁ s₂ M.μ₁ M.μ₂ * J ^ 2 ≤ I := by
    rw [hI, hJ, hE, hy]; exact win
  have hI0 : 0 < I := lt_of_lt_of_le (by positivity) hNI
  have uJ : 2 * y * (u * J) = (1 - ν) * (1 - θ) * (k * |L.scatteringLength| * E) := by rw [hu, hJ]; field_simp
  rw [← hy, ← hE] at hbeam hcross
  -- an amplitude below `v u J` gives atoms below `(v u)² I`
  have conv : ∀ {F v : ℝ}, 0 ≤ F → F ≤ v * (u * J) → pairNumber s₁ s₂ M.μ₁ M.μ₂ * F ^ 2 ≤ (v * u) ^ 2 * I := fun {F v} hF h => by
    calc _ ≤ pairNumber s₁ s₂ M.μ₁ M.μ₂ * (v * (u * J)) ^ 2 := by gcongr
      _ = (v * u) ^ 2 * (pairNumber s₁ s₂ M.μ₁ M.μ₂ * J ^ 2) := by ring
      _ ≤ _ := by gcongr
  have share : ∀ m ∈ ({n, n'} : Set Direction), ∫ P in Metric.ball (q₁ + q₂) w, ‖twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P (k • (m : Space3))‖ ^ 2 ≤
      (β * u) ^ 2 * I := fun m hm => by
    simp only [e2]
    refine (setIntegral_le_integral (integrable_pairAmp_sq h₁ h₂ hμ q₁ q₂ _) (ae_of_all _ fun P => sq_nonneg _)).trans ?_
    rw [integral_beam h₁ h₂ hμ q₁ q₂ hk0 hq]
    refine conv (Real.exp_pos _).le ?_
    have h3 := hbeam m hm
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * y)
    refine h3.trans (le_of_eq ?_)
    linear_combination (-β) * uJ
  -- the crossed pairs
  have np : ∀ m : Direction, ‖k • (m : Space3)‖ = k := fun m => LongTail.norm_ray hk0 m
  have cr : ∀ m m' : Direction, ‖crossPoint M (k • (m : Space3)) (k • (m' : Space3))‖ < k₂ := fun m m' => by
    refine lt_of_le_of_lt ?_ hkA
    refine (sq_le_sq₀ (norm_nonneg _) hk0.le).1 ?_
    rw [norm_crossPoint_sq M (np m) (np m')]
    have h3 : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
    have h4 : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
    have : 0 ≤ M.μ₁ * M.μ₂ * ‖k • (m' : Space3) - k • (m : Space3)‖ ^ 2 := by positivity
    linarith
  have crossed : ∀ c ∈ ({crossPoint M (k • (n : Space3)) (k • (n' : Space3)), crossPoint M (k • (n' : Space3)) (k • (n : Space3))} : Set Space3),
      pairNumber s₁ s₂ M.μ₁ M.μ₂ * (Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
        22 / 21 * |L.scatteringLength| / (2 * relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k) *
          Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * (k - ‖c‖) ^ 2))) ^ 2 ≤ (22 / 21 * γ * u) ^ 2 * I := fun c hc => by
    refine conv (by positivity) ?_
    have h3 := hcross c hc
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * y)
    obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) := ⟨_, rfl⟩
    obtain ⟨E₂, hE₂⟩ : ∃ E₂, E₂ = Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * (k - ‖c‖) ^ 2)) := ⟨_, rfl⟩
    have E10 : 0 ≤ E₁ := by rw [hE₁]; positivity
    rw [← hE₁, ← hE₂] at h3 ⊢
    have e4 : 2 * y * (22 / 21 * |L.scatteringLength| / (2 * relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k) * E₂) =
        22 / 21 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * E₂ * (k * |L.scatteringLength|)) := by
      rw [hy]; field_simp
    have e5 : 2 * y * (22 / 21 * γ * (u * J)) = 22 / 21 * (γ * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * E)) := by
      linear_combination (22 / 21 * γ) * uJ
    rw [mul_add, e4, e5]
    have : 0 ≤ y * E₁ := by positivity
    linarith
  have hV : ∀ P ∈ Metric.ball (q₁ + q₂) w, M.centreShift (q₁ + q₂) (k • (n' : Space3) - k • (n : Space3)) P ^ 2 ≤
      (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ^ 2 := fun P hP => by
    have h3 : ‖P - (q₁ + q₂)‖ ≤ w := by rw [Metric.mem_ball, dist_eq_norm] at hP; exact hP.le
    have h4 := (abs_real_inner_le_norm (k • (n' : Space3) - k • (n : Space3)) (P - (q₁ + q₂))).trans
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    have h5 := M.ħ_pos
    have h6 := M.total_pos
    rw [← sq_abs, TwoMasses.centreShift, abs_mul, abs_of_pos (div_pos h5 h6)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    calc _ ≤ M.ħ / M.total * (‖k • (n' : Space3) - k • (n : Space3)‖ * w) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have cs : Continuous (M.centreShift (q₁ + q₂) (k • (n' : Space3) - k • (n : Space3))) := by unfold TwoMasses.centreShift; fun_prop
  have hb2 := integrable_env h₁ h₂ q₁ q₂
  have hφ : ∀ P K, ‖twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P K‖ ≤
      Real.exp (-(s₁ ^ 2 * s₂ ^ 2 / (s₁ ^ 2 + s₂ ^ 2) * ‖P - (q₁ + q₂)‖ ^ 2)) := fun P K => by rw [e2]; exact pairAmp_le h₁ h₂ hμ q₁ q₂ P K
  refine hmain pw Metric.isOpen_ball.measurableSet k hk (by rw [← hI]; exact hI0) hA n n' (by rw [← hu, ← hI]; exact share n (by simp))
    (by rw [← hu, ← hI]; exact share n' (by simp)) M E₀ χ hr₀ T₁ T₂ (q₁ + q₂) (by have := M.ħ_pos; have := M.total_pos; positivity) hφ hb2
    (meanSquareBound_of_le Metric.isOpen_ball.measurableSet pw hb2 hφ n n' cs hV hS)
    (meanSquareBound_of_le Metric.isOpen_ball.measurableSet pw hb2 hφ n n' (cs.pow 2) (fun P hP => by
      have h3 := pow_le_pow_left₀ (sq_nonneg _) (hV P hP) 2
      have h4 := sq_nonneg ((M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ^ 2)
      exact h3.trans (by linarith)) hS) fun ζ hζ => ?_
  rw [← hu, ← hI]
  obtain ⟨r, hr, h3⟩ := H.exists_cross_near (by positivity) hamp h₁ h₂ hμ q₁ q₂ x₁ x₂ hk0 hq (Metric.ball (q₁ + q₂) w) (cr n n')
    (-(k • (n' : Space3) - k • (n : Space3))) (half_pos hζ)
  obtain ⟨r', hr', h4⟩ := H.exists_cross_near (by positivity) hamp h₁ h₂ hμ q₁ q₂ x₁ x₂ hk0 hq (Metric.ball (q₁ + q₂) w) (cr n' n)
    (k • (n' : Space3) - k • (n : Space3)) (half_pos hζ)
  refine ⟨min r r', lt_min hr hr', fun x hx => ?_⟩
  obtain ⟨i1, g1⟩ := h3 x (hx.trans_le (min_le_left _ _))
  obtain ⟨i2, g2⟩ := h4 x (hx.trans_le (min_le_right _ _))
  have g3 := crossed _ (Set.mem_insert _ _)
  have g4 := crossed _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  simp only [sub_eq_add_neg (_ : Space3) (k • (n' : Space3) - k • (n : Space3))]
  rw [integral_add i1 i2]
  linarith

/-- **A common delay of both splitting pulses costs nothing**, however long it is: with `T₁ = T₂` the bound is
`S > 2√2(1 - (1 + ω)2β²/(1 - β)²) - (1 + τ)(((1 + β)/(1 - β))² cost(d) + (3/2)(1 + 1/ω)G²) - (9 + 20/τ)(γ/(1 - β))² - δ`. For `T = 0` the two
flights are equally long. -/
theorem window_two_gaussian_chsh_common (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β γ θ δ ν τ ω : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hθ1 : θ < 1) (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < δ) (hω : 0 < ω) (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) (E : PulseErrors) (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ}, 0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) * Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ →
      (∀ m ∈ ({n, n'} : Set Direction),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
          β * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      (∀ c ∈ ({crossPoint M (k • (n : Space3)) (k • (n' : Space3)), crossPoint M (k • (n' : Space3)) (k • (n : Space3))} : Set Space3),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
          (s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * (k - ‖c‖) ^ 2)) *
            (k * |L.scatteringLength|) ≤
          γ * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      ∀ T : ℝ, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ → 2 * Real.sqrt 2 * (1 - (1 + ω) * (2 * β ^ 2 / (1 - β) ^ 2)) -
          (1 + τ) * (((1 + β) / (1 - β)) ^ 2 * E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) + 3 / 2 * (1 + 1 / ω) * E.mismatch ^ 2) - (9 + 20 / τ) * (γ / (1 - β)) ^ 2 - δ <
        windowCHSH M B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T T (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
          (((isPairWave_twoAtomsAt h₁ h₂ M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * β ^ 2 / (1 - β) ^ 2 := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have hσ : 0 < δ / (2 * (3 * ((1 + ω) * b) + 1)) := by positivity
  obtain ⟨k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh h0 ha (γ := γ) (θ := θ) (ν := ν) hβ hβ1 hθ1 hν hν1 (half_pos hδ) hω hσ hτ
  refine ⟨k₀, hk₀, fun k hk M E χ r₀ hr₀ s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hx₀ hθ hbeam hcross T => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk M E χ hr₀ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hx₀ hθ hbeam hcross T T
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨held, α, hα⟩ := hη η hηm
  refine ⟨held, α, hα.mono fun t ht B hB => lt_of_le_of_lt ?_ (ht B hB)⟩
  rw [← hb, sub_self]
  have hr2 : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.2 (by norm_num)
  obtain ⟨b', hb'⟩ : ∃ b', b' = (1 + ω) * b := ⟨_, rfl⟩
  have b0' : 0 ≤ b' := by rw [hb']; positivity
  have e1 : 2 * Real.sqrt 2 * (δ / (2 * (3 * b' + 1)) * b') ≤ δ / 2 := by
    calc _ ≤ 2 * 1.5 * (δ / (2 * (3 * b' + 1)) * b') := by gcongr
      _ = δ / 2 * (3 * b' / (3 * b' + 1)) := by field_simp; ring
      _ ≤ δ / 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  have e2 : ∀ s : ℝ, 2 * Real.sqrt 2 * (1 - (1 + (ω + s + ω * s)) * b) = 2 * Real.sqrt 2 * (1 - (1 + ω) * b) - 2 * Real.sqrt 2 * (s * ((1 + ω) * b)) :=
    fun s => by ring
  rw [e2, ← hb']
  linarith

/-- **Two equal splitting pulses**: only the areas of the pulses and the Doppler shift cost something,
`S > 2√2(1 - 2β²/(1 - β)²) - (1 + τ)((1 + β)/(1 - β))² cost(d) - (9 + 20/τ)(γ/(1 - β))² - δ`. For exact areas the cost is
`18d²(τ₁² + τ₂²) + 44d⁴J²` (`BraggLasers.cost_of_exact`, `BraggLasers.cost_errors`), with the `missTime` `τ₁`, `τ₂` of the mirror pulses and the `tipArea` `J` of the splitting pulses. -/
theorem window_two_gaussian_chsh_equal (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β γ θ δ ν τ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hθ1 : θ < 1) (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) (E : PulseErrors), E.mismatch = 0 → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ}, 0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) * Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ →
      (∀ m ∈ ({n, n'} : Set Direction),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
          β * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      (∀ c ∈ ({crossPoint M (k • (n : Space3)) (k • (n' : Space3)), crossPoint M (k • (n' : Space3)) (k • (n : Space3))} : Set Space3),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
          (s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * (k - ‖c‖) ^ 2)) *
            (k * |L.scatteringLength|) ≤
          γ * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      ∀ T : ℝ, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ → 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
          (1 + τ) * (((1 + β) / (1 - β)) ^ 2 * E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total)) - (9 + 20 / τ) * (γ / (1 - β)) ^ 2 - δ <
        windowCHSH M B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T T (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
          (((isPairWave_twoAtomsAt h₁ h₂ M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * β ^ 2 / (1 - β) ^ 2 := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have hω : 0 < δ / (2 * (3 * b + 1)) := by positivity
  obtain ⟨k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh_common h0 ha (γ := γ) (θ := θ) (ν := ν) hβ hβ1 hθ1 hν hν1 (half_pos hδ) hω hτ
  refine ⟨k₀, hk₀, fun k hk M E hE χ r₀ hr₀ s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hx₀ hθ hbeam hcross T => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk M E χ hr₀ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hx₀ hθ hbeam hcross T
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨held, α, hα⟩ := hη η hηm
  refine ⟨held, α, hα.mono fun t ht B hB => lt_of_le_of_lt ?_ (ht B hB)⟩
  rw [← hb, hE]
  have hr2 : Real.sqrt 2 ≤ 1.5 := Real.sqrt_le_iff.2 (by norm_num)
  have e1 : 2 * Real.sqrt 2 * (δ / (2 * (3 * b + 1)) * b) ≤ δ / 2 := by
    calc _ ≤ 2 * 1.5 * (δ / (2 * (3 * b + 1)) * b) := by gcongr
      _ = δ / 2 * (3 * b / (3 * b + 1)) := by field_simp; ring
      _ ≤ δ / 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  linarith

/-- **For pulses of any shape only the errors of their areas and their mean square durations count**: with the errors `a₁`, `a₂` and the mean square durations
`V₁`, `V₂` of the two mirror pulses, and `a`, `V` for the two equal splitting pulses, the cost is at most
`18((a₁/2 + (5/4)d√V₁)² + (a₂/2 + (5/4)d√V₂)²) + 44(a + (3/2)d²V)²`, if each area is right within a tenth. For Gaussian pulses,
cut off at any time, `V₁`, `V₂` and `V` are at most the squares of their widths (`BraggLasers.gaussian_durations`). `BraggLasers.Regular.covers` gives the condition
on the pulses for lasers with the same strength everywhere, and `BraggBeams.fits` for beams with a profile. -/
theorem window_two_gaussian_chsh_durations (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {β γ θ δ ν τ : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hθ1 : θ < 1) (hν : 0 ≤ ν) (hν1 : ν < 1) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {a a₁ a₂ V V₁ V₂ u : ℝ}
      (hn : (0 ≤ u ∧ (0 : ℝ) ≤ 0) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a) (hV : 0 ≤ V ∧ 0 ≤ V) (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
      (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ}, 0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) →
      (x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * ν * (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) →
      2 * ((s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂) * Real.exp (-((s₁ ^ 2 * M.μ₁ ^ 2 + s₂ ^ 2 * M.μ₂ ^ 2) * w ^ 2 / 2)) ≤ θ →
      (∀ m ∈ ({n, n'} : Set Direction),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * k ^ 2 * ‖(m : Space3) - n₀‖ ^ 2)) ≤
          β * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      (∀ c ∈ ({crossPoint M (k • (n : Space3)) (k • (n' : Space3)), crossPoint M (k • (n' : Space3)) (k • (n : Space3))} : Set Space3),
        2 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2) * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * ‖c - k • (n₀ : Space3)‖ ^ 2)) +
          (s₁ ^ 2 + s₂ ^ 2) / relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * Real.exp (-(relativeWidthSq s₁ s₂ M.μ₁ M.μ₂ * (k - ‖c‖) ^ 2)) *
            (k * |L.scatteringLength|) ≤
          γ * ((1 - ν) * (1 - θ)) * (k * |L.scatteringLength| * (1 - Real.exp (-(4 * ((s₁ ^ 2 + s₂ ^ 2) * k ^ 2)))))) →
      ∀ T : ℝ, ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits (.ofDurations (V₁ := V₁) (V₂ := V₂) hn hV) χ
            (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ → 2 * Real.sqrt 2 * (1 - 2 * β ^ 2 / (1 - β) ^ 2) -
          (1 + τ) * (((1 + β) / (1 - β)) ^ 2 * (18 *
            ((a₁ / 2 + 5 / 4 * (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) * Real.sqrt V₁) ^ 2 +
              (a₂ / 2 + 5 / 4 * (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) * Real.sqrt V₂) ^ 2) +
            44 * (a + 3 / 2 * (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ^ 2 * V) ^ 2)) - (9 + 20 / τ) * (γ / (1 - β)) ^ 2 - δ <
        windowCHSH M B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T T (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
          (((isPairWave_twoAtomsAt h₁ h₂ M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp (twoAtomsAt s₁ s₂ M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3))
          (k • (n' : Space3)) (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh_equal h0 ha (γ := γ) (θ := θ) (ν := ν) hβ hβ1 hθ1 hν hν1 hδ hτ
  refine ⟨k₀, hk₀, fun k hk M a a₁ a₂ V V₁ V₂ u hn hV χ r₀ hr₀ s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hx₀ hθ hbeam hcross T => ?_⟩
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk M (PulseErrors.ofDurations (V₁ := V₁) (V₂ := V₂) hn hV) rfl χ hr₀ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hx₀ hθ hbeam
    hcross T
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨held, α, hα⟩ := hη η hηm
  refine ⟨held, α, hα.mono fun t ht B hB => lt_of_le_of_lt (le_of_eq ?_) (ht B hB)⟩
  have d0 : 0 ≤ M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total := by have := M.ħ_pos; have := M.total_pos; positivity
  simp only [PulseErrors.cost, PulseErrors.ofDurations, abs_of_nonneg d0]
  ring

omit H in
/-- Wide enough packets meet in spite of the distance between them. -/
lemma exists_wide_enough {s₁ s₂ k w : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hk : 0 < k) (x₁ x₂ : Space3) (hw : x₁ ≠ x₂ → w < k) :
    ∃ l₃ : ℝ, ∀ l ≥ l₃, x₁ ≠ x₂ → ‖x₁ - x₂‖ ^ 2 ≤ 2 * (1 / 2) * ((l * s₁) ^ 2 + (l * s₂) ^ 2) * (1 - w / k) := by
  rcases eq_or_ne x₁ x₂ with h | h
  · exact ⟨0, fun l _ h' => absurd h h'⟩
  have h3 : 0 < 1 - w / k := by rw [sub_pos, div_lt_one hk]; exact hw h
  have h4 : 0 < (s₁ ^ 2 + s₂ ^ 2) * (1 - w / k) := by positivity
  refine ⟨max 1 (‖x₁ - x₂‖ ^ 2 / ((s₁ ^ 2 + s₂ ^ 2) * (1 - w / k))), fun l hl _ => ?_⟩
  have h5 : 1 ≤ l := (le_max_left _ _).trans hl
  have h6 := (div_le_iff₀ h4).1 ((le_max_right _ _).trans hl)
  have h7 : l * ((s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) ≤ l ^ 2 * ((s₁ ^ 2 + s₂ ^ 2) * (1 - w / k)) := by
    refine mul_le_mul_of_nonneg_right ?_ h4.le
    calc l = l * 1 := (mul_one l).symm
      _ ≤ l * l := by gcongr
      _ = l ^ 2 := (sq l).symm
  calc _ ≤ _ := h6.trans h7
    _ = _ := by ring

/-- **Two Gaussian atoms with pulses that cost little reach `2√2`**: the same as `window_two_gaussian_chsh_near_max` for any list `E` of errors. The bound `ε₀` for the cost depends only on `δ`, not on
the atoms, their momenta or the window. -/
theorem window_two_gaussian_chsh_cheap (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > (0 : ℝ), ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' →
      (x₁ ≠ x₂ → w < k) → ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∀ E : PulseErrors,
      E.cost (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) ≤ ε₀ → E.mismatch ^ 2 ≤ ε₀ → ∀ (χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ → ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits E χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ → 2 * Real.sqrt 2 - δ <
          windowCHSH M B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T₁ T₂ (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp
              (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
            (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨β, hβ, hβ1, hv⟩ := exists_small_share (half_pos (half_pos hδ))
  have hβ' : 0 < 1 - β := sub_pos.2 hβ1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (1 - β) * Real.sqrt (δ / 232) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have eγ : (9 + 20 / 1) * (γ / (1 - β)) ^ 2 = δ / 8 := by
    rw [hγ, mul_div_cancel_left₀ _ hβ'.ne', Real.sq_sqrt (by positivity)]; ring
  obtain ⟨k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh h0 ha (γ := γ) (θ := 1 / 2) (ν := 1 / 2) (σ := 1) (τ := 1) (ω := 1) hβ.le hβ1 (by norm_num)
    (by norm_num) (by norm_num)
    (δ := δ / 8) (by positivity) one_pos one_pos one_pos
  obtain ⟨F, hF⟩ : ∃ F, F = ((1 + β) / (1 - β)) ^ 2 := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by rw [hF]; positivity
  refine ⟨δ / (64 * (F + 1)), by positivity, k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hnn hwk => ?_⟩
  have hk0 := hk.1
  have ha' : 0 < |L.scatteringLength| := abs_pos.2 ha
  have np : ∀ m : Direction, ‖k • (m : Space3)‖ = k := fun m => LongTail.norm_ray hk0 m
  have cr : ∀ m m' : Direction, m ≠ m' → ‖crossPoint M (k • (m : Space3)) (k • (m' : Space3))‖ < k := fun m m' hm => by
    refine (sq_lt_sq₀ (norm_nonneg _) hk0.le).1 ?_
    rw [norm_crossPoint_sq M (np m) (np m')]
    have h3 : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
    have h4 : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
    have h5 : 0 < ‖k • (m' : Space3) - k • (m : Space3)‖ := by
      rw [norm_pos_iff, ← smul_sub]
      exact smul_ne_zero hk0.ne' (sub_ne_zero.2 fun h => hm (Subtype.ext h.symm))
    have : 0 < M.μ₁ * M.μ₂ * ‖k • (m' : Space3) - k • (m : Space3)‖ ^ 2 := by positivity
    linarith
  have hγ2 : 0 < γ * ((1 - 1 / 2) * (1 - 1 / 2)) := by linarith
  obtain ⟨l₁, hl₁, hshare⟩ := exists_narrow_share ha h₁ h₂ M.μ_add hk0 hn hn' (show 0 < β * ((1 - 1 / 2) * (1 - 1 / 2)) by linarith)
  obtain ⟨l₂, hl₂⟩ := eventually_atTop.1 ((eventually_window h₁ h₂ M.μ_add hw one_half_pos).and
    ((eventually_narrow ha' h₁ h₂ M.μ_add hk0 hγ2 (cr n n' hnn) (np n₀)).and
      (eventually_narrow ha' h₁ h₂ M.μ_add hk0 hγ2 (cr n' n hnn.symm) (np n₀))))
  obtain ⟨l₃, hl₃⟩ := exists_wide_enough h₁ h₂ hk0 x₁ x₂ hwk
  obtain ⟨d', hd'⟩ : ∃ d, d = (M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total) := ⟨_, rfl⟩
  have d0 : 0 ≤ d' := by have := M.ħ_pos; have := M.total_pos; rw [hd']; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = d' ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact sq_nonneg _
  have FX : 0 ≤ F * X := mul_nonneg F0 X0
  refine ⟨min 1 (δ / (48 * (F * X + 1))), by positivity, max l₁ (max l₂ l₃), lt_max_of_lt_left hl₁, fun {l} hl hlt E hE hE' χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨a, b⟩ := hshare l ((le_max_left _ _).trans_lt hlt)
  obtain ⟨c, d, e⟩ := hl₂ l (((le_max_left _ _).trans (le_max_right _ _)).trans hlt.le)
  have p : F * E.cost d' ≤ δ / 64 := by
    rw [hd']
    calc _ ≤ F * (δ / (64 * (F + 1))) := mul_le_mul_of_nonneg_left hE F0
      _ = δ / 64 * (F / (F + 1)) := by field_simp
      _ ≤ δ / 64 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  have p'' : E.mismatch ^ 2 ≤ δ / 64 := hE'.trans (div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith))
  obtain ⟨η₀, hη₀, hη⟩ := hmain k hk M E χ hr₀ (mul_pos hl h₁) (mul_pos hl h₂) q₁ q₂ x₁ x₂ n₀ n n' hw hq
    (hl₃ l (((le_max_right _ _).trans (le_max_right _ _)).trans hlt.le)) c
    (fun m hm => by rcases hm with rfl | hm; exacts [a, (Set.mem_singleton_iff.1 hm) ▸ b])
    (fun m hm => by rcases hm with rfl | hm; exacts [d, (Set.mem_singleton_iff.1 hm) ▸ e]) T₁ T₂
  refine ⟨η₀, hη₀, fun η hηm => ?_⟩
  obtain ⟨held, α, hα⟩ := hη η hηm
  refine ⟨held, α, hα.mono fun t ht B hB => lt_of_le_of_lt ?_ (ht B hB)⟩
  rw [← hd', ← hX, ← hF, eγ]
  have p' : 3 / 2 * (1 + 1) * (1 + 1 / 1) * (F * ((T₁ - T₂) ^ 2 * X)) ≤ δ / 8 := by
    have h1 : |T₁ - T₂| ≤ 1 := hT.le.trans (min_le_left _ _)
    have h2 : |T₁ - T₂| ≤ δ / (48 * (F * X + 1)) := hT.le.trans (min_le_right _ _)
    have h3 : (T₁ - T₂) ^ 2 ≤ δ / (48 * (F * X + 1)) := by
      rw [← sq_abs, sq]
      calc _ ≤ 1 * (δ / (48 * (F * X + 1))) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    calc _ = 6 * ((F * X) * (T₁ - T₂) ^ 2) := by ring
      _ ≤ 6 * ((F * X) * (δ / (48 * (F * X + 1)))) := by gcongr
      _ = δ / 8 * (F * X / (F * X + 1)) := by field_simp; ring
      _ ≤ δ / 8 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := mul_one _
  linarith

/-- **Two Gaussian atoms with real Bragg pulses reach `2√2` with every pair that the detectors see.** For any `δ > 0`, any masses, any
beam direction away from two different selected directions, and total momenta in a window of any radius `w > 0`: a slow enough pair with
narrow enough beams and good enough pulses gives `S > 2√2 - δ`, the crossed pairs included. Good enough pulses have any shapes, are short, and
have areas close to `π/2` and `π`, and the two splitting pulses are nearly equal, for each pair in the window (`PulseErrors.small`). **The strengths may vary
from atom to atom and between the two paths of an atom**, as in Gaussian beams that are much wider than the distance between the paths and the spread of the atoms
(`BraggBeams.exists_wide_enough`). The splitting
pulses may come late by any `T₁`, `T₂` whose difference is below some `D₀`. The atoms may start about any places `x₁`, `x₂`. If these
differ, the window must be narrower than `k`. -/
theorem window_two_gaussian_chsh_near_max (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' →
      (x₁ ≠ x₂ → w < k) → ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ V₀ ∈ Ioo (0 : ℝ) (3 / 20), ∀ (u χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ → ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ B : PulseSequence M, B.Fits (.small u V₀) χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀ → 2 * Real.sqrt 2 - δ <
          windowCHSH M B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T₁ T₂ (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp
              (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
            (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨ε₀, hε₀, k₀, hk₀, hmain⟩ := H.window_two_gaussian_chsh_cheap h0 ha hδ
  refine ⟨k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h3⟩ := hmain k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  have d0 : 0 ≤ M.ħ * ‖k • (n' : Space3) - k • (n : Space3)‖ * w / M.total := by have := M.ħ_pos; have := M.total_pos; positivity
  obtain ⟨V₀, hV₀, cheap⟩ := BraggLasers.exists_cheap_errors (F := 1) hε₀ zero_le_one d0
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt => ⟨V₀, hV₀, fun u χ r₀ hr₀ T₁ T₂ hT => ?_⟩⟩
  obtain ⟨c, c'⟩ := cheap u
  exact h3 hl hlt (.small u V₀) (by rwa [one_mul] at c) c' χ hr₀ T₁ T₂ hT

/-- **The same with lasers that drift from trial to trial.** The trials have beams `B i` of finitely many kinds, `c i` trials of each kind, and `S` comes from
all their counts together. Every kind is good enough, with the same laser phase. The strengths may differ from trial to trial, and in each
trial from atom to atom and from path to path. -/
theorem window_two_gaussian_chsh_drift (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ > (0 : ℝ), ∀ k ∈ Ioo 0 k₀, ∀ (M : TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (q₁ q₂ x₁ x₂ : Space3) (n₀ n n' : Direction) {w : ℝ},
      0 < w → M.μ₂ • q₁ - M.μ₁ • q₂ = k • (n₀ : Space3) → n ≠ n₀ → n' ≠ n₀ → n ≠ n' →
      (x₁ ≠ x₂ → w < k) → ∃ D₀ > (0 : ℝ), ∃ l₀ > (0 : ℝ), ∀ {l : ℝ} (hl : 0 < l), l₀ < l → ∃ V₀ ∈ Ioo (0 : ℝ) (3 / 20), ∀ (u χ : ℝ) {r₀ : ℝ}, 0 < r₀ → ∀ T₁ T₂ : ℝ, |T₁ - T₂| < D₀ → ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioo 0 η₀, 0 < (∫ P in Metric.ball (q₁ + q₂) w, selWeight (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η)
          (L.outMomenta (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) ∧ ∃ α : ℝ, ∀ᶠ t in atTop, ∀ {ι : Type} (I : Finset ι) (c : ι → ℝ) (B : ι → PulseSequence M), (∀ i ∈ I, 0 ≤ c i) →
          0 < ∑ i ∈ I, c i → (∀ i ∈ I, (B i).Fits (.small u V₀) χ (q₁ + q₂) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball (q₁ + q₂) w) r₀) → 2 * Real.sqrt 2 - δ <
          driftCHSH M I c B (Metric.ball (q₁ + q₂) w) (q₁ + q₂) t T₁ T₂ (fun P => LongTail.flight H.core_lt H.tail_le M.c_pos t
            (((isPairWave_twoAtomsAt (mul_pos hl h₁) (mul_pos hl h₂) M.μ_add q₁ q₂ x₁ x₂).memLp P).toLp
              (twoAtomsAt (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂ x₁ x₂ P))) (k • (n : Space3)) (k • (n' : Space3)) (Metric.ball 0 η) α
            (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4) := by
  obtain ⟨k₀, hk₀, h1⟩ := H.window_two_gaussian_chsh_near_max h0 ha hδ
  refine ⟨k₀, hk₀, fun k hk M s₁ s₂ h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' w hw hq hn hn' hnn hwk => ?_⟩
  obtain ⟨D₀, hD₀, l₀, hl₀, h2⟩ := h1 k hk M h₁ h₂ q₁ q₂ x₁ x₂ n₀ n n' hw hq hn hn' hnn hwk
  refine ⟨D₀, hD₀, l₀, hl₀, fun {l} hl hlt => ?_⟩
  obtain ⟨V₀, hV₀, h3⟩ := h2 hl hlt
  refine ⟨V₀, hV₀, fun u χ r₀ hr₀ T₁ T₂ hT => ?_⟩
  obtain ⟨η₀, hη₀, h4⟩ := h3 u χ hr₀ T₁ T₂ hT
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨held, α, hα⟩ := h4 η hη
  exact ⟨held, α, hα.mono fun t ht ι I c B c0 hc hB => driftCHSH_gt M c0 hc fun i hi => ht (B i) (hB i hi)⟩

end SixTail

end PhyslibColdAtoms.Scattering
