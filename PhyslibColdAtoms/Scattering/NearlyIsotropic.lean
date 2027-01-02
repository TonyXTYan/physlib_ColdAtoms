/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PacketBell
import PhyslibColdAtoms.Scattering.PWave

/-!
# Amplitudes that are nearly the same in every direction

## Overview

At low energy the amplitude of two atoms is nearly a constant `f₀`. This file says what that gives,
whatever the potential: the contrast and the CHSH value of two directions on the collision halo from
`|f(n) - f₀| ≤ ε`, and the low-energy cross-sections from a third-order error beyond the s-wave and
the p-wave. `HigherWaves` and `TailAllWaves` supply these errors.

## Key results

* `visibility_ge_of_close`, `chsh_ge_of_close` : `𝒱 ≥ 1 - 2ε²/(|f₀| - ε)²` and `S = 2√2 𝒱`.
* `tendsto_chsh` : if the amplitude tends to the same number `≠ 0` in both directions, `S → 2√2`.
* `tendsto_crossSections_of_close` : `4πa²`, `8πa²` and `24πV²k⁴` for different atoms, identical
  bosons and identical fermions.

## Hypotheses

The finite-energy CHSH bound requires `ε < |f₀|` so the selected amplitudes are nonzero.
The formula compares any two directions. A Bell test uses two distinct momentum modes, ideal
local splitters and correlations conditioned on the selected coincidences.

-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology Nat

lemma abs_inner_direction_le {e : Space3} (he : ‖e‖ = 1) (n : Direction) :
    |inner ℝ (n : Space3) e| ≤ 1 := by
  have h := abs_real_inner_le_norm (n : Space3) e
  have hn : ‖(n : Space3)‖ = 1 := by simp
  rwa [hn, he, one_mul] at h

lemma norm_pScattering_le {e : Space3} (he : ‖e‖ = 1) (f : ℂ) (n : Direction) :
    ‖pScattering e f n‖ ≤ 3 * ‖f‖ := by
  rw [pScattering, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (abs_inner_direction_le he n)

/-! ## A. Two directions on the halo -/

/-- The CHSH value of the pairs in the directions `n` and `n'` (and their opposites) for the
amplitude `F`, for the laser phases that suit it. -/
noncomputable def directionCHSH (F : Direction → ℂ) (n n' : Direction) : ℝ :=
  bellS (fun φA φB => packetCorr (Measure.dirac ()) (fun _ => splitter φA) (fun _ => splitter φB)
      (fun _ => F n) fun _ => F n')
    (branchPhase (Measure.dirac ()) (fun _ => F n) fun _ => F n')
    (branchPhase (Measure.dirac ()) (fun _ => F n) (fun _ => F n') + Real.pi / 2)
    (3 * Real.pi / 4) (5 * Real.pi / 4)

section Close

variable {F : Direction → ℂ} {f₀ : ℂ} {ε : ℝ} (hF : ∀ n, ‖F n - f₀‖ ≤ ε) (hf : ε < ‖f₀‖)
include hF hf

lemma norm_pos_of_close (n : Direction) : ‖f₀‖ - ε ≤ ‖F n‖ ∧ 0 < ‖F n‖ := by
  have h1 := norm_sub_norm_le f₀ (F n)
  rw [norm_sub_rev] at h1
  have h2 := hF n
  constructor <;> linarith

lemma branchWeight_pos_of_close (n n' : Direction) :
    0 < branchWeight (Measure.dirac ()) (fun _ => F n) (fun _ => F n') := by
  have := (norm_pos_of_close hF hf n).2
  simp only [branchWeight, integral_dirac]
  positivity

/-- **The contrast of two directions on the halo**: at least `1 - 2ε²/(|f₀| - ε)²`. -/
theorem visibility_ge_of_close (n n' : Direction) :
    1 - 2 * ε ^ 2 / (‖f₀‖ - ε) ^ 2 ≤
      visibility (Measure.dirac ()) (fun _ => F n) fun _ => F n' := by
  have hu := hF n
  have hw := hF n'
  set u := F n
  set w := F n'
  set g := ‖f₀‖ - ε with hg
  have hg0 : 0 < g := sub_pos.2 hf
  have gu : g ≤ ‖u‖ := (norm_pos_of_close hF hf n).1
  have gw : g ≤ ‖w‖ := (norm_pos_of_close hF hf n').1
  have hd : ‖u - w‖ ≤ 2 * ε := by
    have := norm_sub_le (u - f₀) (w - f₀)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have e1 : branchWeight (Measure.dirac ()) (fun _ => u) (fun _ => w) = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    simp [branchWeight]
  have h1 := one_sub_le_visibility (ν := Measure.dirac ()) (memLp_const u) (memLp_const w)
    (branchWeight_pos_of_close hF hf n n') 0
  refine le_trans ?_ h1
  rw [e1]
  simp only [ph_zero, one_mul, integral_dirac]
  have h2 : ‖u - w‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have h3 : 2 * g ^ 2 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    have := pow_le_pow_left₀ hg0.le gu 2
    have := pow_le_pow_left₀ hg0.le gw 2
    linarith
  have h4 : ‖u - w‖ ^ 2 / (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤ (2 * ε) ^ 2 / (2 * g ^ 2) := by gcongr
  have h5 : (2 * ε) ^ 2 / (2 * g ^ 2) = 2 * ε ^ 2 / g ^ 2 := by field_simp
  linarith

/-- **The Bell test on the halo**: `S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions. -/
theorem chsh_ge_of_close (n n' : Direction) :
    2 * Real.sqrt 2 * (1 - 2 * ε ^ 2 / (‖f₀‖ - ε) ^ 2) ≤ directionCHSH F n n' := by
  rw [directionCHSH, packet_chsh (memLp_const _) (memLp_const _)
    (branchWeight_pos_of_close hF hf n n')]
  exact mul_le_mul_of_nonneg_left (visibility_ge_of_close hF hf n n') (by positivity)

end Close

/-- If the amplitude tends to the same number `z ≠ 0` in both directions, `S → 2√2`. -/
theorem tendsto_chsh {ι : Type*} {lf : Filter ι} {F : ι → Direction → ℂ} {z : ℂ} (hz : z ≠ 0)
    {n n' : Direction} (h : Tendsto (fun k => F k n) lf (𝓝 z))
    (h' : Tendsto (fun k => F k n') lf (𝓝 z)) :
    Tendsto (fun k => directionCHSH (F k) n n') lf (𝓝 (2 * Real.sqrt 2)) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hv : Tendsto (fun k => 2 * Real.sqrt 2 * (2 * (‖F k n‖ * ‖F k n'‖) /
      (‖F k n‖ ^ 2 + ‖F k n'‖ ^ 2))) lf (𝓝 (2 * Real.sqrt 2)) := by
    have h1 := (((h.norm.mul h'.norm).const_mul 2).div ((h.norm.pow 2).add (h'.norm.pow 2))
      (by positivity)).const_mul (2 * Real.sqrt 2)
    have e1 : 2 * (‖z‖ * ‖z‖) / (‖z‖ ^ 2 + ‖z‖ ^ 2) = 1 := by field_simp; norm_num
    rwa [e1, mul_one] at h1
  refine hv.congr' ?_
  filter_upwards [h.norm.eventually (lt_mem_nhds hz')] with k hk
  have h0 : 0 < branchWeight (Measure.dirac ()) (fun _ => F k n) (fun _ => F k n') := by
    simp only [branchWeight, integral_dirac]
    positivity
  rw [directionCHSH, packet_chsh (memLp_const _) (memLp_const _) h0, visibility, branchWeight,
    branchOverlap]
  simp

/-! ## B. Cross-sections -/

/-- How far two amplitudes that are close give different cross-sections. -/
lemma abs_integral_normSq_sub_le {f g : Direction → ℂ} (cf : Continuous f) (cg : Continuous g)
    {M δ : ℝ} (hM : ∀ n, ‖g n‖ ≤ M) (hδ : ∀ n, ‖f n - g n‖ ≤ δ) :
    |(∫ n, ‖f n‖ ^ 2 ∂solidAngle) - ∫ n, ‖g n‖ ^ 2 ∂solidAngle| ≤
      4 * Real.pi * (δ * (2 * M + δ)) := by
  have i1 : Integrable (fun n => ‖f n‖ ^ 2) solidAngle := integrable_direction (cf.norm.pow 2)
  have i2 : Integrable (fun n => ‖g n‖ ^ 2) solidAngle := integrable_direction (cg.norm.pow 2)
  rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := δ * (2 * M + δ))
    (ae_of_all _ fun n => ?_)).trans (le_of_eq ?_)
  · have h1 := abs_norm_sub_norm_le (f n) (g n)
    have h2 := hδ n
    have h3 := hM n
    have h4 : ‖f n‖ + ‖g n‖ ≤ 2 * M + δ := by
      have := norm_le_norm_add_norm_sub' (f n) (g n)
      linarith
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f n‖ + ‖g n‖),
      mul_comm]
    exact mul_le_mul (h1.trans h2) h4 (by positivity) ((abs_nonneg _).trans (h1.trans h2))
  · rw [solidAngle_univ]; ring

/-- `σ ≤ 8πε²` for identical fermions, from the distance to any isotropic amplitude. -/
theorem crossSection_fermions_le_of_close {F : Direction → ℂ} (cF : Continuous F) {f₀ : ℂ} {ε : ℝ}
    (hF : ∀ n, ‖F n - f₀‖ ≤ ε) :
    identicalCrossSection (-1) F ≤ 8 * Real.pi * ε ^ 2 := by
  have hb : ∀ n, ‖exchanged (-1) F n‖ ^ 2 ≤ (2 * ε) ^ 2 := fun n => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := hF n
    have h2 := hF (-n)
    have e1 : exchanged (-1) F n = (F n - f₀) - (F (-n) - f₀) := by
      rw [exchanged]; push_cast; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have i1 : Integrable (fun n => ‖exchanged (-1) F n‖ ^ 2) solidAngle :=
    integrable_direction ((cF.add (continuous_const.mul (cF.comp continuous_neg))).norm.pow 2)
  have h1 := integral_mono i1 (integrable_const _) hb
  rw [integral_const, solidAngle_univ, smul_eq_mul] at h1
  rw [identicalCrossSection]
  calc _ ≤ 1 / 2 * (4 * Real.pi * (2 * ε) ^ 2) := by linarith
    _ = _ := by ring

/-- `kⁿ → 0` for `k → 0⁺`. -/
lemma tendsto_pow_nhdsGT {n : ℕ} (hn : n ≠ 0) : Tendsto (fun k : ℝ => k ^ n) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun k : ℝ => k ^ n) (𝓝 0) (𝓝 (0 ^ n)) := (continuous_pow n).tendsto 0
  rw [zero_pow hn] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- From `f/k² → z` to `|f| → 0`. -/
lemma tendsto_norm_of_div_sq {f : ℝ → ℂ} {z : ℂ}
    (h : Tendsto (fun k : ℝ => f k / (k : ℂ) ^ 2) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun k => ‖f k‖) (𝓝[>] 0) (𝓝 0) := by
  have h3 := h.norm.mul (tendsto_pow_nhdsGT two_ne_zero)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : 0 < k := hk
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
  field_simp

/-- Such an amplitude tends to `-a` in every direction. -/
lemma tendsto_of_close {e : Space3} (he : ‖e‖ = 1) {F : ℝ → Direction → ℂ} {f₀ f₁ : ℝ → ℂ}
    {z w : ℂ} {C : ℝ} (h₀ : Tendsto f₀ (𝓝[>] 0) (𝓝 z))
    (h₁ : Tendsto (fun k => f₁ k / (k : ℂ) ^ 2) (𝓝[>] 0) (𝓝 w))
    (close : ∀ᶠ k in 𝓝[>] (0 : ℝ), Continuous (F k) ∧
      ∀ n, ‖F k n - (f₀ k + pScattering e (f₁ k) n)‖ ≤ C * k ^ 3) (n : Direction) :
    Tendsto (fun k => F k n) (𝓝[>] 0) (𝓝 z) := by
  have h1 : Tendsto (fun k => F k n - f₀ k) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((tendsto_pow_nhdsGT three_ne_zero).const_mul C).add
      ((tendsto_norm_of_div_sq h₁).const_mul 3)
    simp only [mul_zero, add_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [close] with k hk
    have e1 : F k n - f₀ k = (F k n - (f₀ k + pScattering e (f₁ k) n)) + pScattering e (f₁ k) n := by
      ring
    rw [e1]
    exact (norm_add_le _ _).trans (add_le_add (hk.2 n) (norm_pScattering_le he (f₁ k) n))
  simpa using h1.add h₀

/-- **Low-energy cross-sections** of an amplitude that is an s-wave and a p-wave up to an error of
third order in `k`: `4πa²` for different atoms, `8πa²` for identical bosons, and `24πV² k⁴` for
identical fermions. -/
theorem tendsto_crossSections_of_close {e : Space3} (he : ‖e‖ = 1) {F : ℝ → Direction → ℂ}
    {f₀ f₁ : ℝ → ℂ} {a V C : ℝ} (h₀ : Tendsto f₀ (𝓝[>] 0) (𝓝 (-a : ℝ)))
    (h₁ : Tendsto (fun k => f₁ k / (k : ℂ) ^ 2) (𝓝[>] 0) (𝓝 (-V : ℝ)))
    (close : ∀ᶠ k in 𝓝[>] (0 : ℝ), Continuous (F k) ∧
      ∀ n, ‖F k n - (f₀ k + pScattering e (f₁ k) n)‖ ≤ C * k ^ 3) :
    Tendsto (fun k => totalCrossSection (F k)) (𝓝[>] 0) (𝓝 (4 * Real.pi * a ^ 2)) ∧
      Tendsto (fun k => identicalCrossSection 1 (F k)) (𝓝[>] 0) (𝓝 (8 * Real.pi * a ^ 2)) ∧
      Tendsto (fun k => identicalCrossSection (-1) (F k) / k ^ 4) (𝓝[>] 0)
        (𝓝 (24 * Real.pi * V ^ 2)) := by
  have g0 := h₀.norm
  have g1 := tendsto_norm_of_div_sq h₁
  set δ : ℝ → ℝ := fun k => C * k ^ 3 with hδ
  have d0 : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_pow_nhdsGT three_ne_zero).const_mul C
  set G : ℝ → Direction → ℂ := fun k n => f₀ k + pScattering e (f₁ k) n with hG
  have cG : ∀ k, Continuous (G k) := fun k => continuous_const.add (continuous_pScattering _ _)
  -- identical atoms
  have ident : ∀ s : ℝ, |s| = 1 → ∀ M : ℝ → ℝ, (∀ k n, ‖exchanged s (G k) n‖ ≤ M k) →
      ∀ᶠ k in 𝓝[>] (0 : ℝ), |identicalCrossSection s (F k) - identicalCrossSection s (G k)| ≤
        2 * Real.pi * (2 * δ k * (2 * M k + 2 * δ k)) := by
    intro s hs M hM
    filter_upwards [close] with k hk
    have cx : ∀ {f : Direction → ℂ}, Continuous f → Continuous (exchanged s f) := fun hf =>
      hf.add (continuous_const.mul (hf.comp continuous_neg))
    have h1 := abs_integral_normSq_sub_le (cx hk.1) (cx (cG k)) (hM k) (δ := 2 * δ k) fun n => by
      have e1 : exchanged s (F k) n - exchanged s (G k) n =
          (F k n - G k n) + s * (F k (-n) - G k (-n)) := by
        simp only [exchanged]; ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hs, one_mul]
      linarith [hk.2 n, hk.2 (-n)]
    rw [identicalCrossSection, identicalCrossSection, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Tendsto (fun k => totalCrossSection (G k)) (𝓝[>] 0)
        (𝓝 (4 * Real.pi * a ^ 2)) := by
      have h2 := ((g0.pow 2).const_mul (4 * Real.pi)).add ((g1.pow 2).const_mul (12 * Real.pi))
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
      exact h2.congr fun k => (crossSection_s_add_p he _ _).1.symm
    have h2 : Tendsto (fun k => 4 * Real.pi * (δ k * (2 * (‖f₀ k‖ + 3 * ‖f₁ k‖) + δ k))) (𝓝[>] 0)
        (𝓝 0) := by
      have := ((d0.mul (((g0.add (g1.const_mul 3)).const_mul 2).add d0)).const_mul (4 * Real.pi))
      simpa using this
    have h3 : Tendsto (fun k => totalCrossSection (F k) - totalCrossSection (G k))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [close] with k hk
      exact abs_integral_normSq_sub_le hk.1 (cG k) (fun n => (norm_add_le _ _).trans
        (by linarith [norm_pScattering_le he (f₁ k) n])) hk.2
    simpa using h3.add h1
  · have h1 : Tendsto (fun k => identicalCrossSection 1 (G k)) (𝓝[>] 0)
        (𝓝 (8 * Real.pi * a ^ 2)) := by
      have h2 := (g0.pow 2).const_mul (8 * Real.pi)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq] at h2
      exact h2.congr fun k => (crossSection_s_add_p he _ _).2.1.symm
    have h2 : Tendsto (fun k => 2 * Real.pi * (2 * δ k * (2 * (2 * ‖f₀ k‖) + 2 * δ k)))
        (𝓝[>] 0) (𝓝 0) := by
      have := (((d0.const_mul 2).mul (((g0.const_mul 2).const_mul 2).add
        (d0.const_mul 2))).const_mul (2 * Real.pi))
      simpa using this
    have h3 : Tendsto (fun k => identicalCrossSection 1 (F k) - identicalCrossSection 1 (G k))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (ident 1 (by simp) (fun k => 2 * ‖f₀ k‖)
        fun k n => le_of_eq ?_) h2
      have : exchanged 1 (G k) n = 2 * f₀ k := by
        simp only [exchanged, hG, pScattering_neg]; push_cast; ring
      rw [this, norm_mul, Complex.norm_ofNat]
    simpa using h3.add h1
  · have h1 : Tendsto (fun k => identicalCrossSection (-1) (G k) / k ^ 4) (𝓝[>] 0)
        (𝓝 (24 * Real.pi * V ^ 2)) := by
      have h := (h₁.norm.pow 2).const_mul (24 * Real.pi)
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq] at h
      refine h.congr fun k => ?_
      rw [(crossSection_s_add_p he _ _).2.2, norm_div, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, div_pow, ← pow_mul, show 2 * 2 = 4 by norm_num,
        Even.pow_abs (by decide), mul_div_assoc]
    have h2 : Tendsto (fun k => 2 * Real.pi * (2 * C * (2 * (6 * (‖f₁ k / (k : ℂ) ^ 2‖ * k)) +
        2 * (C * k ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
      have k1 : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_pow_nhdsGT one_ne_zero
      have := ((((((h₁.norm.mul k1).const_mul 6).const_mul 2).add
        (((tendsto_pow_nhdsGT two_ne_zero).const_mul C).const_mul 2)).const_mul
        (2 * C))).const_mul (2 * Real.pi)
      simpa using this
    have h3 : Tendsto (fun k => identicalCrossSection (-1) (F k) / k ^ 4 -
        identicalCrossSection (-1) (G k) / k ^ 4) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [ident (-1) (by simp) (fun k => 6 * ‖f₁ k‖) (fun k n => by
        have h5 : exchanged (-1) (G k) n = 2 * pScattering e (f₁ k) n := by
          simp only [exchanged, hG, pScattering_neg]; push_cast; ring
        rw [h5, norm_mul, Complex.norm_ofNat]
        linarith [norm_pScattering_le he (f₁ k) n]), self_mem_nhdsWithin] with k h4 hk
      have hk : 0 < k := hk
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 4),
        div_le_iff₀ (by positivity)]
      refine h4.trans (le_of_eq ?_)
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
      simp only [hδ]
      field_simp
    simpa using h3.add h1

end PhyslibColdAtoms.Scattering
