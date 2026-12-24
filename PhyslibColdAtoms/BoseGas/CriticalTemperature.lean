/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Physlib.StatisticalMechanics.BoltzmannConstant
import PhyslibColdAtoms.BoseGas.TrapCondensation
import PhyslibColdAtoms.Trap.Levels

/-!
# Critical temperature and condensed fraction in a harmonic trap

## Overview

`N` bosons without interactions in a harmonic trap at temperature `Θ` (a real number, `Θ > 0`).
Each level holds its Bose occupation, and the chemical potential is fixed by the number of atoms.

## Key results

* `criticalTemp` : `k_B T_c = ħ (N ∏ ωᵢ / ζ(d))^{1/d}`.
* `tendsto_condensedFraction` : in a fixed trap with `Θ = τ T_c(N)`, the fraction of atoms in the
  lowest level tends to `max 0 (1 - τᵈ)` as `N → ∞`; in space this is `1 - (T/T_c)³`.
* `tendsto_saturated` : the excited levels hold at most `ζ(d) (k_BΘ)ᵈ / ∏ ħωᵢ` atoms for `k_BΘ`
  large compared with every `ħωᵢ`.
* `criticalTemp_two`, `criticalTemp_three_bounds` : `k_B T_c = (√6/π) ħ (N ω₁ω₂)^{1/2}` in the plane
  and `0.940 < k_B T_c / (ħ (N ω₁ω₂ω₃)^{1/3}) < 0.941` in space.

No density of states is assumed: see `PhyslibColdAtoms.tendsto_excited`.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset Constants

namespace HarmonicTrap

variable {d : ℕ} (T : HarmonicTrap d) (kB : BoltzmannConstant)

/-- Level spacings in units of `k_BΘ`: `xᵢ = ħωᵢ / k_BΘ`. -/
noncomputable def spacing (Θ : ℝ) (i : Fin d) : ℝ := T.quantum i / (kB.val * Θ)

theorem spacing_pos {Θ : ℝ} (hΘ : 0 < Θ) (i : Fin d) : 0 < T.spacing kB Θ i :=
  div_pos (T.quantum_pos i) (mul_pos kB.pos hΘ)

theorem excitation_spacing (Θ : ℝ) (n : Fin d → ℕ) :
    excitation (T.spacing kB Θ) n = (T.energy n - T.groundEnergy) / (kB.val * Θ) := by
  rw [energy_eq, add_sub_cancel_left, excitation, excitation, sum_div]
  exact sum_congr rfl fun i _ => by rw [spacing]; ring

/-- The occupations used here are the Bose occupations `1/(e^{(E - μ)/k_BΘ} - 1)`, with the fugacity
`z = e^{(μ - E₀)/k_BΘ}` measured from the lowest level. -/
theorem occupation_spacing (Θ μ : ℝ) (n : Fin d → ℕ) :
    occupation (T.spacing kB Θ) (Real.exp ((μ - T.groundEnergy) / (kB.val * Θ))) n =
      bose ((T.energy n - μ) / (kB.val * Θ)) := by
  rw [occupation_eq_bose _ (Real.exp_pos _), Real.log_exp, excitation_spacing]
  congr 1; ring

/-- Fraction of `N` atoms that sit in the lowest level at temperature `Θ`. -/
noncomputable def condensedFraction (N Θ : ℝ) : ℝ :=
  fugacity (T.spacing kB Θ) N / (1 - fugacity (T.spacing kB Θ) N) / N

/-- The critical temperature, `k_B T_c = ħ (N ∏ ωᵢ / ζ(d))^{1/d}`. -/
noncomputable def criticalTemp (N : ℝ) : ℝ :=
  ℏ / kB.val * (N * (∏ i, T.ω i) / zetaSum d) ^ ((d : ℝ)⁻¹)

theorem prod_ω_pos : 0 < ∏ i, T.ω i := prod_pos fun i _ => T.hω i

theorem criticalTemp_pos (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) : 0 < T.criticalTemp kB N := by
  have h1 := T.prod_ω_pos
  have h2 := zetaSum_pos hd
  exact mul_pos (div_pos ℏ_pos kB.pos) (Real.rpow_pos_of_pos (by positivity) _)

/-- At the critical temperature the excited levels are just full:
`ζ(d) (k_B T_c)ᵈ = N ∏ ħωᵢ`. -/
theorem criticalTemp_pow (hd : 2 ≤ d) {N : ℝ} (hN : 0 ≤ N) :
    zetaSum d * (kB.val * T.criticalTemp kB N) ^ d = N * ∏ i, T.quantum i := by
  have h1 := T.prod_ω_pos
  have h2 := zetaSum_pos hd
  have hk := kB.val_ne_zero
  have e : kB.val * T.criticalTemp kB N = ℏ * (N * (∏ i, T.ω i) / zetaSum d) ^ ((d : ℝ)⁻¹) := by
    rw [criticalTemp]; field_simp
  rw [e, mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  simp only [quantum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  field_simp

theorem tendsto_criticalTemp (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => T.criticalTemp kB N) atTop atTop := by
  have h1 := T.prod_ω_pos
  have h2 := zetaSum_pos hd
  have hd0 : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by omega))
  refine Tendsto.const_mul_atTop (div_pos ℏ_pos kB.pos) ((tendsto_rpow_atTop hd0).comp ?_)
  have h : Tendsto (fun N : ℕ => (N : ℝ) * ((∏ i, T.ω i) / zetaSum d)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  exact h.congr fun N => by ring

/-- **Condensed fraction.** Put `N` atoms in a fixed trap at `τ` times their critical temperature.
As `N → ∞` the fraction in the lowest level tends to `1 - τᵈ` for `τ ≤ 1` and to `0` for `τ ≥ 1`. -/
theorem tendsto_condensedFraction (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun N : ℕ => T.condensedFraction kB N (τ * T.criticalTemp kB N)) atTop
      (𝓝 (max 0 (1 - τ ^ d))) := by
  have hP := T.prod_ω_pos
  have hQ : 0 < ∏ i, T.quantum i := prod_pos fun i _ => T.quantum_pos i
  have hζ := zetaSum_pos hd
  let s : ℕ → ℝ := fun N => 1 / (kB.val * (τ * T.criticalTemp kB N))
  have hsp : ∀ N : ℕ, T.spacing kB (τ * T.criticalTemp kB N) = fun j => s N * T.quantum j := by
    intro N; ext j; simp only [spacing, s]; ring
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    have h1 : Tendsto (fun N : ℕ => kB.val * (τ * T.criticalTemp kB N)) atTop atTop :=
      ((T.tendsto_criticalTemp kB hd).const_mul_atTop hτ).const_mul_atTop kB.pos
    refine (tendsto_inv_atTop_nhdsGT_zero.comp h1).congr fun N => ?_
    simp only [Function.comp, s, one_div]
  have hspec : ∀ᶠ N : ℕ in atTop,
      (0 < fugacity (fun j => s N * T.quantum j) N ∧ fugacity (fun j => s N * T.quantum j) N < 1) ∧
        total (fun j => s N * T.quantum j) (fugacity (fun j => s N * T.quantum j) N) = N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h := fugacity_spec hd (T.spacing_pos kB (mul_pos hτ (T.criticalTemp_pos kB hd hN'))) hN'
    rwa [hsp] at h
  have hν : Tendsto (fun N : ℕ => (N : ℝ) * s N ^ d) atTop
      (𝓝 (zetaSum d / (τ ^ d * ∏ i, T.quantum i))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := T.criticalTemp_pow kB hd hN'.le
    have h2 : 0 < kB.val * T.criticalTemp kB N := mul_pos kB.pos (T.criticalTemp_pos kB hd hN')
    simp only [s]
    rw [show kB.val * (τ * T.criticalTemp kB N) = τ * (kB.val * T.criticalTemp kB N) by ring,
      div_pow, one_pow, mul_pow]
    have h3 : 0 < (kB.val * T.criticalTemp kB N) ^ d := pow_pos h2 d
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination τ ^ d * h1
  have h := tendsto_condensed_fraction hd T.quantum_pos (by positivity) hs
    (hspec.mono fun _ h => h.1) (hspec.mono fun _ h => h.2) hν
  have e : zetaSum d / (zetaSum d / (τ ^ d * ∏ i, T.quantum i) * ∏ i, T.quantum i) = τ ^ d := by
    field_simp
  rw [e] at h
  refine h.congr fun N => ?_
  rw [condensedFraction, hsp]

/-- **Saturation of the excited levels**: they hold at most `ζ(d) ∏ᵢ (k_BΘ/ħωᵢ)` atoms at high
temperature, whatever the total number. -/
theorem tendsto_saturated (hd : 2 ≤ d) :
    Tendsto (fun Θ : ℝ => excited (T.spacing kB Θ) 1 / (kB.val * Θ) ^ d) atTop
      (𝓝 (zetaSum d / ∏ i, T.quantum i)) := by
  have hs : Tendsto (fun Θ : ℝ => 1 / (kB.val * Θ)) atTop (𝓝[>] 0) := by
    have h1 : Tendsto (fun Θ : ℝ => kB.val * Θ) atTop atTop := tendsto_id.const_mul_atTop kB.pos
    refine (tendsto_inv_atTop_nhdsGT_zero.comp h1).congr fun Θ => ?_
    simp only [Function.comp, one_div]
  have h := tendsto_excited hd T.quantum_pos hs (z := fun _ => 1)
    (Eventually.of_forall fun _ => ⟨zero_le_one, le_rfl⟩) tendsto_const_nhds
  refine h.congr fun Θ => ?_
  have e : T.spacing kB Θ = fun j => 1 / (kB.val * Θ) * T.quantum j := by
    ext j; simp only [spacing]; ring
  rw [e, div_pow, one_pow]; ring

/-! ## Two and three dimensions -/

/-- **In the plane**: `k_B T_c = (√6/π) ħ √(N ω₁ ω₂)`. -/
theorem criticalTemp_two (T : HarmonicTrap 2) {N : ℝ} (hN : 0 ≤ N) :
    kB.val * T.criticalTemp kB N = √6 / Real.pi * (ℏ * √(N * (T.ω 0 * T.ω 1))) := by
  have hk := kB.val_ne_zero
  have h0 := T.hω 0
  have h1 := T.hω 1
  have hπ := Real.pi_pos
  rw [criticalTemp, zetaSum_two, Fin.prod_univ_two, Nat.cast_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
    show N * (T.ω 0 * T.ω 1) / (Real.pi ^ 2 / 6) = 6 * (N * (T.ω 0 * T.ω 1)) / Real.pi ^ 2 by
      field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hπ.le, Real.sqrt_mul (by norm_num)]
  field_simp

/-- **In space**: `k_B T_c ≈ 0.94 ħ (N ω₁ ω₂ ω₃)^{1/3}`. -/
theorem criticalTemp_three_bounds (T : HarmonicTrap 3) {N : ℝ} (hN : 0 < N) :
    0.94 * (ℏ * (N * (T.ω 0 * T.ω 1 * T.ω 2)) ^ ((3 : ℝ)⁻¹)) < kB.val * T.criticalTemp kB N ∧
      kB.val * T.criticalTemp kB N < 0.941 * (ℏ * (N * (T.ω 0 * T.ω 1 * T.ω 2)) ^ ((3 : ℝ)⁻¹)) := by
  have hk := kB.val_ne_zero
  have h0 := T.hω 0
  have h1 := T.hω 1
  have h2 := T.hω 2
  obtain ⟨z1, z2⟩ := zetaSum_three_bounds
  have hz : 0 < zetaSum 3 := by linarith
  set P := N * (T.ω 0 * T.ω 1 * T.ω 2) with hPdef
  have hP : 0 < P := by positivity
  have e : kB.val * T.criticalTemp kB N =
      (zetaSum 3)⁻¹ ^ ((3 : ℝ)⁻¹) * (ℏ * P ^ ((3 : ℝ)⁻¹)) := by
    rw [criticalTemp, Fin.prod_univ_three, Nat.cast_ofNat, ← hPdef, div_eq_mul_inv P,
      Real.mul_rpow hP.le (by positivity)]
    field_simp
  have hq : 0 < (ℏ : ℝ) * P ^ ((3 : ℝ)⁻¹) := mul_pos ℏ_pos (Real.rpow_pos_of_pos hP _)
  have cube : ∀ a : ℝ, 0 ≤ a → a = (a ^ 3) ^ ((3 : ℝ)⁻¹) := fun a ha => by
    have := Real.pow_rpow_inv_natCast ha (n := 3) (by norm_num)
    simpa using this.symm
  rw [e]
  constructor
  · refine mul_lt_mul_of_pos_right ?_ hq
    rw [cube 0.94 (by norm_num)]
    refine Real.rpow_lt_rpow (by norm_num) ?_ (by norm_num)
    rw [lt_inv_comm₀ (by norm_num) hz]
    exact z2.trans (by norm_num)
  · refine mul_lt_mul_of_pos_right ?_ hq
    rw [cube 0.941 (by norm_num)]
    refine Real.rpow_lt_rpow (by positivity) ?_ (by norm_num)
    rw [inv_lt_comm₀ hz (by norm_num)]
    exact lt_trans (by norm_num) z1

end HarmonicTrap

end PhyslibColdAtoms
