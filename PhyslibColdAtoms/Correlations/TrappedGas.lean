/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import PhyslibColdAtoms.TimeOfFlight.TrapRelease
import PhyslibQuantumMechanics.ManyParticles.Correlations
import PhyslibQuantumMechanics.ManyParticles.GaussianClusters

/-!
# Hanbury Brown and Twiss correlations of a gas released from a trap

## Overview

An ideal gas in thermal equilibrium in a harmonic trap is released and falls on a detector. The chance
to count two atoms at `x` and `y` at time `t`, compared with independent atoms, is
`g⁽²⁾(x, y) = 1 + |g⁽¹⁾(x, y)|²` for bosons and `1 - |g⁽¹⁾(x, y)|²` for fermions. Here `g⁽¹⁾` is found
exactly, at any temperature and any time: the sum over all levels of the trap is a sum of Gaussians.
For a dilute gas one Gaussian is left,

  `|g⁽¹⁾(x, y)|² = exp(-∑ᵢ (xᵢ - yᵢ)²/Lᵢ²)`,  `Lᵢ² = (1 + ωᵢ²t²) ξᵢ² sinh(ħωᵢ/k_BT)`,

with `ξᵢ² = ħ/mωᵢ`. This is `Lᵢ = (ħt/m sᵢ) √(1 + 1/ωᵢ²t²) cosh(ħωᵢ/2k_BT)` with `sᵢ` the size of the
cloud in the trap: the textbook length `ħt/ms` of a source of size `s`, times two factors that tend to
one after a long flight and for a warm gas.

## Key results

* `conj_released_mul` : during the flight the levels only stretch and pick up a common phase.
* `hasSum_occ_wave` : the sum over levels for the Bose and Fermi occupations is a sum of Gaussians.
* `norm_sq_g1_released` : `|g⁽¹⁾|²` of the released gas, exact.
* `tendsto_g2_released_bose`, `tendsto_g2_released_fermi` : `g⁽²⁾` of the released gas, from the thermal
  state on the Fock space; `coherence_self` : it is `2` or `0` at one point.
* `tendsto_coherence` : a dilute gas, `z → 0`; `norm_sq_g1_classical` : Boltzmann weights.
* `sourceDensity`, `hbtLength_sq`, `le_hbtLength` : the length in terms of the size of the source.

## Hypotheses

No interactions, before or after the release. The atoms are in thermal equilibrium in the trap with a
fugacity `0 < z < 1` (energies counted from the lowest level), so there is no condensate. Both atoms are
seen at the same time `t`, with perfect resolution. The field contains finitely many levels, and `g⁽²⁾`
is the limit in which all are included.
-/

namespace PhyslibColdAtoms.Correlations

open Filter Topology Constants Complex Finset
open PhyslibColdAtoms.TimeOfFlight PhyslibQuantumMechanics
open PhyslibQuantumMechanics.Oscillator PhyslibQuantumMechanics.ManyParticles
open QuantumMechanics.OneDimension (HarmonicOscillator)
open scoped ComplexConjugate

/-! ## A. From sums over levels to `g⁽¹⁾` -/

section general

variable {K X : Type*} {n : K → ℝ} {u : K → X → ℂ} {r r' : X}

/-- If the sums over the modes are known, up to a phase `c`, so is `|g⁽¹⁾|²`. -/
theorem norm_sq_modeG1Inf {c : ℂ} (hc : ‖c‖ = 1) {a ρ ρ' : ℝ}
    (h : HasSum (fun p => ((n p : ℝ) : ℂ) * (conj (u p r) * u p r')) (c * (a : ℂ)))
    (h1 : HasSum (fun p => n p * ‖u p r‖ ^ 2) ρ) (h2 : HasSum (fun p => n p * ‖u p r'‖ ^ 2) ρ')
    (hρ : 0 < ρ) (hρ' : 0 < ρ') : ‖modeG1Inf n u r r'‖ ^ 2 = a ^ 2 / (ρ * ρ') := by
  rw [modeG1Inf, modeCorrInf, h.tsum_eq, modeDensInf, h1.tsum_eq, modeDensInf, h2.tsum_eq, norm_div,
    norm_mul, hc, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    div_pow, sq_abs, sq_abs, Real.sq_sqrt (mul_pos hρ hρ').le]

end general

/-! ## B. The sum over levels -/

section clusters

variable {d : ℕ} {ξ τ : Fin d → ℝ} {ε z : ℝ}

/-- The sum of Gaussians `∑ₗ ε (εz)^{l+1} K_{τ^{l+1}}(x, y)`, with `ε = 1` for bosons and `-1` for
fermions. The term `l` belongs to clusters of `l + 1` atoms. -/
noncomputable def cloudSum (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ε * ∑' l : ℕ, (ε * z) ^ (l + 1) * mehlerD ξ (fun i => τ i ^ (l + 1)) x y

lemma cloudSum_comm (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) :
    cloudSum ξ τ ε z x y = cloudSum ξ τ ε z y x := by
  have h : ∀ τ' : Fin d → ℝ, mehlerD ξ τ' x y = mehlerD ξ τ' y x := fun τ' =>
    prod_congr rfl fun i _ => by
      rw [mehler, mehler, add_comm (x i), show (x i - y i) ^ 2 = (y i - x i) ^ 2 by ring]
  simp only [cloudSum, h]

private lemma abs_sign (hε : ε = 1 ∨ ε = -1) (hz : 0 ≤ z) : |ε * z| = z := by
  rcases hε with rfl | rfl <;> simp [abs_of_nonneg hz]

private lemma sign_mul (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num

/-- **The sum over all levels** with the occupations `n = zq/(1 - εzq)`, `q = ∏ τᵢ^{nᵢ}`: Bose-Einstein
for `ε = 1` and Fermi-Dirac for `ε = -1`. -/
theorem hasSum_occ_wave (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (hε : ε = 1 ∨ ε = -1) (hz : 0 ≤ z) (hz1 : z < 1) (x y : Fin d → ℝ) :
    HasSum (fun n => IsThermal.occ ε (fun n => z * boltzD τ n) n * (waveD ξ n x * waveD ξ n y))
      (cloudSum ξ τ ε z x y) := by
  have hs : Summable fun l : ℕ => |ε * z| ^ (l + 1) := by
    rw [abs_sign hε hz]
    exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hz hz1)
  have h := (hasSum_clusters (z := ε * z) (e := fun l => l + 1) hξ h0 h1 (fun l => by omega) hs
    x y).mul_left ε
  rw [cloudSum]
  convert h using 1
  funext n
  have h2 := boltzD_nonneg h0 n
  have h3 : |ε * z * boltzD τ n| < 1 := by
    rw [abs_mul, abs_sign hε hz, abs_of_nonneg h2]
    exact (mul_le_of_le_one_right hz (boltzD_le_one h0 h1 n)).trans_lt hz1
  have h4 : 1 - ε * z * boltzD τ n ≠ 0 := by linarith [(abs_lt.1 h3).2]
  have h5 : ∑' l : ℕ, (ε * z * boltzD τ n) ^ (l + 1) =
      ε * z * boltzD τ n * (1 - ε * z * boltzD τ n)⁻¹ := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one h3]
  rw [h5, IsThermal.occ, show ε * (z * boltzD τ n) = ε * z * boltzD τ n by ring, div_eq_mul_inv]
  linear_combination -(z * boltzD τ n * (1 - ε * z * boltzD τ n)⁻¹ * (waveD ξ n x * waveD ξ n y)) *
    sign_mul hε

/-- The lowest level has no zeros. -/
lemma waveD_zero_ne {ξ : Fin d → ℝ} (hξ : ∀ i, 0 < ξ i) (x : Fin d → ℝ) : waveD ξ 0 x ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  have := Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 Real.pi_pos) (hξ i))
  have h3 : (0 : ℝ) < 1 / √(2 ^ 0 * (Nat.factorial 0 : ℕ)) := by simp
  rw [hermiteWave, Pi.zero_apply, Polynomial.physHermite_zero]
  simp only [mul_one, map_one]
  exact (mul_pos (mul_pos h3 (one_div_pos.2 this)) (Real.exp_pos _)).ne'

/-- The density is positive everywhere: the lowest level has no zeros. -/
theorem cloudSum_pos (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x : Fin d → ℝ) : 0 < cloudSum ξ τ ε z x x := by
  have h := hasSum_occ_wave hξ h0 h1 hε hz.le hz1 x x
  have hd : ∀ n, 0 < 1 - ε * (z * boltzD τ n) := fun n => by
    have h2 := boltzD_nonneg h0 n
    have h3 := (mul_le_of_le_one_right hz.le (boltzD_le_one h0 h1 n)).trans_lt hz1
    rcases hε with rfl | rfl
    · linarith
    · nlinarith [mul_nonneg hz.le h2]
  rw [← h.tsum_eq]
  refine h.summable.tsum_pos (fun n => mul_nonneg (div_nonneg (mul_nonneg hz.le (boltzD_nonneg h0 n))
    (hd n).le) (mul_self_nonneg _)) 0 (mul_pos (div_pos (mul_pos hz ?_) (hd 0)) (mul_self_pos.2 ?_))
  · simp [boltzD]
  · exact waveD_zero_ne hξ x

/-- `|g⁽¹⁾|²` of the gas in the trap, `K(x, y)²/(K(x, x)K(y, y))` with the sums of Gaussians. -/
noncomputable def coherence (ξ τ : Fin d → ℝ) (ε z : ℝ) (x y : Fin d → ℝ) : ℝ :=
  cloudSum ξ τ ε z x y ^ 2 / (cloudSum ξ τ ε z x x * cloudSum ξ τ ε z y y)

/-- At one point the coherence is one, so `g⁽²⁾` is `2` for bosons and `0` for fermions. -/
theorem coherence_self (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1) (x : Fin d → ℝ) : coherence ξ τ ε z x x = 1 := by
  have h := cloudSum_pos hξ h0 h1 hε hz hz1 x
  rw [coherence, pow_two, div_self (mul_pos h h).ne']

/-- The square of `mehlerD_ratio`. -/
lemma mehlerD_sq_div (hξ : ∀ i, 0 < ξ i) (h : ∀ i, |τ i| < 1) (x y : Fin d → ℝ) :
    mehlerD ξ τ x y ^ 2 / (mehlerD ξ τ x x * mehlerD ξ τ y y) =
      Real.exp (-∑ i, 2 * τ i / (1 - τ i ^ 2) * (x i - y i) ^ 2 / ξ i ^ 2) := by
  have h1 := mul_pos (mehlerD_pos hξ h x x) (mehlerD_pos hξ h y y)
  have h2 := congrArg (fun a => a ^ 2) (mehlerD_ratio hξ h x y)
  simp only [div_pow, Real.sq_sqrt h1.le, ← Real.exp_nat_mul] at h2
  rw [h2, mul_neg, mul_sum]
  congr 2
  exact sum_congr rfl fun i _ => by push_cast; ring

/-- **A dilute gas**: for `z → 0` one Gaussian is left, for bosons and for fermions. -/
theorem tendsto_coherence (hξ : ∀ i, 0 < ξ i) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (hε : ε = 1 ∨ ε = -1) (x y : Fin d → ℝ) :
    Tendsto (fun z => coherence ξ τ ε z x y) (𝓝[>] 0)
      (𝓝 (Real.exp (-∑ i, 2 * τ i / (1 - τ i ^ 2) * (x i - y i) ^ 2 / ξ i ^ 2))) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h2 : Tendsto (fun z : ℝ => ε * z) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hε0 (ne_of_gt hz)
  have h3 : ∀ a b : Fin d → ℝ, Tendsto (fun z => cloudSum ξ τ ε z a b / z) (𝓝[>] 0)
      (𝓝 (mehlerD ξ τ a b)) := fun a b => by
    have h := (tendsto_clusters hξ h0 h1 le_rfl le_rfl a b).comp h2
    simp only [pow_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := ne_of_gt hz
    simp only [Function.comp_apply, one_mul, cloudSum]
    rw [div_eq_div_iff (mul_ne_zero hε0 hz0) hz0]
    linear_combination -(∑' l : ℕ, (ε * z) ^ (l + 1) * mehlerD ξ (fun i => τ i ^ (l + 1)) a b) * z *
      sign_mul hε
  have ht : ∀ i, |τ i| < 1 := fun i => by rw [abs_of_nonneg (h0 i)]; exact h1 i
  rw [← mehlerD_sq_div hξ ht]
  refine (((h3 x y).pow 2).div ((h3 x x).mul (h3 y y))
    (mul_pos (mehlerD_pos hξ ht x x) (mehlerD_pos hξ ht y y)).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := ne_of_gt hz
  simp only [Pi.div_apply]
  rw [coherence, div_pow, div_mul_div_comm, ← pow_two, div_div_div_cancel_right₀ (pow_ne_zero 2 hz0)]

end clusters

/-! ## C. The released gas -/

variable {d : ℕ} (T : HarmonicTrap d) (kT z t : ℝ)

/-- The length `ξᵢ = √(ħ/mωᵢ)` of the trap along axis `i`. -/
noncomputable def trapLength (i : Fin d) : ℝ := (T.axis i).ξ

/-- The factor `e^{-ħωᵢ/k_BT}` for one quantum along axis `i`. -/
noncomputable def quantumFactor (i : Fin d) : ℝ := Real.exp (-(T.quantum i / kT))

/-- The Boltzmann factor `z e^{-E/k_BT}` of a level, with `E` counted from the lowest level. -/
noncomputable def levelFactor (n : Fin d → ℕ) : ℝ :=
  z * Real.exp (-excitation (fun i => T.quantum i / kT) n)

/-- The place in the trap that is stretched to `x` after the time `t`. -/
noncomputable def shrink (x : Fin d → ℝ) (i : Fin d) : ℝ := x i / growth (T.ω i) t

/-- The phase that all levels have in common after the flight. -/
noncomputable def flightPhase (x y : Fin d → ℝ) : ℂ := ∏ i, cexp (I * (T.m * (T.ω i ^ 2 * t /
  growth (T.ω i) t) / (2 * ℏ * growth (T.ω i) t) * (y i ^ 2 - x i ^ 2) : ℝ))

lemma trapLength_pos (i : Fin d) : 0 < trapLength T i := (T.axis i).ξ_pos

lemma quantumFactor_pos (i : Fin d) : 0 < quantumFactor T kT i := Real.exp_pos _

lemma quantumFactor_lt_one (hT : 0 < kT) (i : Fin d) : quantumFactor T kT i < 1 :=
  Real.exp_lt_one_iff.2 (neg_neg_of_pos (div_pos (T.quantum_pos i) hT))

lemma levelFactor_eq (n : Fin d → ℕ) :
    levelFactor T kT z n = z * boltzD (quantumFactor T kT) n := by
  rw [levelFactor, boltzD, excitation, ← sum_neg_distrib, Real.exp_sum]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [quantumFactor, ← Real.exp_nat_mul]
  congr 1; ring

lemma norm_flightPhase (x y : Fin d → ℝ) : ‖flightPhase T t x y‖ = 1 := by
  rw [flightPhase, norm_prod]
  exact prod_eq_one fun i _ => by rw [mul_comm I, norm_exp_ofReal_mul_I]

/-- **During the flight the levels only stretch**: products of two waves of one level keep their form,
with a phase that is the same for all levels. -/
theorem conj_released_mul (n : Fin d → ℕ) (x y : Fin d → ℝ) :
    conj (released T n x t) * released T n y t = flightPhase T t x y *
      (((∏ i, growth (T.ω i) t)⁻¹ * (waveD (trapLength T) n (shrink T t x) *
        waveD (trapLength T) n (shrink T t y)) : ℝ) : ℂ) := by
  rw [released, released, map_prod, ← prod_mul_distrib, flightPhase, waveD, waveD,
    ← prod_mul_distrib, ← prod_inv_distrib, ← prod_mul_distrib, Complex.ofReal_prod,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hb := growth_pos (T.ω i) t
  have hs : (√(growth (T.ω i) t))⁻¹ * (√(growth (T.ω i) t))⁻¹ = (growth (T.ω i) t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hb.le]
  have hs' : (((√(growth (T.ω i) t))⁻¹ : ℝ) : ℂ) * (((√(growth (T.ω i) t))⁻¹ : ℝ) : ℂ) =
      (((growth (T.ω i) t)⁻¹ : ℝ) : ℂ) := by exact_mod_cast hs
  rw [scaled, scaled, eigenfunction_eq_hermiteWave, eigenfunction_eq_hermiteWave, map_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, conj_I, Complex.conj_ofReal]
  set A := T.m * (T.ω i ^ 2 * t / growth (T.ω i) t) / (2 * ℏ * growth (T.ω i) t) with hA
  set B := (T.axis i).eigenValue (n i) * (Real.arctan (T.ω i * t) / T.ω i) / ℏ with hB
  have e : cexp (-I * ((A * x i ^ 2 - B : ℝ) : ℂ)) * cexp (I * ((A * y i ^ 2 - B : ℝ) : ℂ)) =
      cexp (I * ((A * (y i ^ 2 - x i ^ 2) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e, Complex.ofReal_mul, Complex.ofReal_mul, ← hs']
  simp only [trapLength, shrink]
  ring

section gas

variable {K : Type*} (e : K ≃ (Fin d → ℕ)) {T kT z} {ε : ℝ}

/-- The waves of the released levels, with the levels counted by `K`. -/
noncomputable def flightWave (T : HarmonicTrap d) (t : ℝ) (e : K ≃ (Fin d → ℕ)) (k : K)
    (x : Fin d → ℝ) : ℂ := released T (e k) x t

/-- **`G⁽¹⁾` of the released gas** as a sum of Gaussians. -/
theorem hasSum_flight (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1)
    (x y : Fin d → ℝ) :
    HasSum (fun k => ((IsThermal.occ ε (fun k => levelFactor T kT z (e k)) k : ℝ) : ℂ) *
      (conj (flightWave T t e k x) * flightWave T t e k y))
      (flightPhase T t x y * (((∏ i, growth (T.ω i) t)⁻¹ * cloudSum (trapLength T)
        (quantumFactor T kT) ε z (shrink T t x) (shrink T t y) : ℝ) : ℂ)) := by
  have h := hasSum_occ_wave (trapLength_pos T) (fun i => (quantumFactor_pos T kT i).le)
    (quantumFactor_lt_one T kT hT) hε hz.le hz1 (shrink T t x) (shrink T t y)
  have h2 := (Complex.hasSum_ofReal.2 (h.mul_left (∏ i, growth (T.ω i) t)⁻¹)).mul_left
    (flightPhase T t x y)
  convert e.hasSum_iff.2 h2 using 1
  funext k
  rw [Function.comp_apply, flightWave, flightWave, conj_released_mul]
  simp only [IsThermal.occ, levelFactor_eq]
  push_cast; ring

/-- The density of the released gas. -/
theorem hasSum_flight_density (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1)
    (x : Fin d → ℝ) :
    HasSum (fun k => IsThermal.occ ε (fun k => levelFactor T kT z (e k)) k *
      ‖flightWave T t e k x‖ ^ 2) ((∏ i, growth (T.ω i) t)⁻¹ * cloudSum (trapLength T)
        (quantumFactor T kT) ε z (shrink T t x) (shrink T t x)) := by
  have h := hasSum_flight (T := T) t e hT hε hz hz1 x x
  have h1 : flightPhase T t x x = 1 := by simp [flightPhase]
  rw [h1, one_mul] at h
  refine Complex.hasSum_ofReal.1 ?_
  convert h using 1
  funext k
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

lemma flight_density_pos (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1)
    (x : Fin d → ℝ) : 0 < (∏ i, growth (T.ω i) t)⁻¹ * cloudSum (trapLength T)
      (quantumFactor T kT) ε z (shrink T t x) (shrink T t x) :=
  mul_pos (inv_pos.2 (prod_pos fun _ _ => growth_pos _ _)) (cloudSum_pos (trapLength_pos T)
    (fun i => (quantumFactor_pos T kT i).le) (quantumFactor_lt_one T kT hT) hε hz hz1 _)

/-- **`|g⁽¹⁾|²` of the released gas**, exact at any temperature and any time: that of the gas in the trap
at the places that are stretched to `x` and `y`. -/
theorem norm_sq_g1_released (hT : 0 < kT) (hε : ε = 1 ∨ ε = -1) (hz : 0 < z) (hz1 : z < 1)
    (x y : Fin d → ℝ) :
    ‖modeG1Inf (IsThermal.occ ε fun k => levelFactor T kT z (e k)) (flightWave T t e) x y‖ ^ 2 =
      coherence (trapLength T) (quantumFactor T kT) ε z (shrink T t x) (shrink T t y) := by
  rw [norm_sq_modeG1Inf (norm_flightPhase T t x y) (hasSum_flight t e hT hε hz hz1 x y)
    (hasSum_flight_density t e hT hε hz hz1 x) (hasSum_flight_density t e hT hε hz hz1 y)
    (flight_density_pos t hT hε hz hz1 x) (flight_density_pos t hT hε hz hz1 y), coherence]
  have h := inv_ne_zero (prod_pos fun i (_ : i ∈ univ) => growth_pos (T.ω i) t).ne'
  rw [mul_pow, mul_mul_mul_comm, ← pow_two, mul_div_mul_left _ _ (pow_ne_zero 2 h)]

/-- The Boltzmann factors of the levels define a thermal state. -/
theorem summable_levelFactor (hT : 0 < kT) : Summable fun k => levelFactor T kT z (e k) :=
  (e.summable_iff (f := levelFactor T kT z)).2
    ((hasSum_boltzmann fun i => div_pos (T.quantum_pos i) hT).summable.mul_left z)

lemma levelFactor_nonneg (hz : 0 < z) (n : Fin d → ℕ) : 0 ≤ levelFactor T kT z n :=
  (mul_pos hz (Real.exp_pos _)).le

lemma levelFactor_lt_one (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1) (n : Fin d → ℕ) :
    levelFactor T kT z n < 1 := by
  rw [levelFactor_eq]
  exact (mul_le_of_le_one_right hz.le (boltzD_le_one (fun i => (quantumFactor_pos T kT i).le)
    (quantumFactor_lt_one T kT hT) n)).trans_lt hz1

/-- **Bunching of a released Bose gas**: in the thermal state of the atoms in the trap, `g⁽²⁾(x, y)` at
time `t` tends to `1 + |g⁽¹⁾|²` as all levels are included in the field. -/
theorem tendsto_g2_released_bose [DecidableEq K] (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1)
    (x y : Fin d → ℝ) :
    Tendsto (fun S => Fock.thermalG2 (F := Empty) (fun k => levelFactor T kT z (e k)) (fun _ => 0)
      (fieldDag S (flightWave T t e) Fock.raise) (field S (flightWave T t e) Fock.lower) x y) atTop
      (𝓝 ((1 + coherence (trapLength T) (quantumFactor T kT) 1 z (shrink T t x) (shrink T t y) :
        ℝ) : ℂ)) := by
  have h : Fock.IsBoltzmann (F := Empty) (fun k => levelFactor T kT z (e k)) (fun _ => 0) :=
    ⟨fun k => levelFactor_nonneg hz _, fun k => levelFactor_lt_one hT hz hz1 _,
      summable_levelFactor e hT, fun k => le_rfl, summable_zero⟩
  have hx := hasSum_flight_density (T := T) t e hT (Or.inl rfl) hz hz1 x
  have hy := hasSum_flight_density (T := T) t e hT (Or.inl rfl) hz hz1 y
  rw [← norm_sq_g1_released t e hT (Or.inl rfl) hz hz1]
  refine Fock.tendsto_g2_bose h _ hx.summable hy.summable ?_ ?_
  · rw [modeDensInf, hx.tsum_eq]; exact flight_density_pos t hT (Or.inl rfl) hz hz1 x
  · rw [modeDensInf, hy.tsum_eq]; exact flight_density_pos t hT (Or.inl rfl) hz hz1 y

/-- **Antibunching of a released Fermi gas**: `g⁽²⁾(x, y)` tends to `1 - |g⁽¹⁾|²`. The levels may be
taken in any order. -/
theorem tendsto_g2_released_fermi [LinearOrder K] (hT : 0 < kT) (hz : 0 < z) (hz1 : z < 1)
    (x y : Fin d → ℝ) :
    Tendsto (fun S => Fock.thermalG2 (B := Empty) (fun _ => 0) (fun k => levelFactor T kT z (e k))
      (fieldDag S (flightWave T t e) Fock.fill) (field S (flightWave T t e) Fock.empty) x y) atTop
      (𝓝 ((1 - coherence (trapLength T) (quantumFactor T kT) (-1) z (shrink T t x) (shrink T t y) :
        ℝ) : ℂ)) := by
  have h : Fock.IsBoltzmann (B := Empty) (fun _ => 0) (fun k => levelFactor T kT z (e k)) :=
    ⟨fun k => le_rfl, fun k => one_pos, summable_zero, fun k => levelFactor_nonneg hz _,
      summable_levelFactor e hT⟩
  have hx := hasSum_flight_density (T := T) t e hT (Or.inr rfl) hz hz1 x
  have hy := hasSum_flight_density (T := T) t e hT (Or.inr rfl) hz hz1 y
  rw [← norm_sq_g1_released t e hT (Or.inr rfl) hz hz1]
  refine Fock.tendsto_g2_fermi h _ hx.summable hy.summable ?_ ?_
  · rw [modeDensInf, hx.tsum_eq]; exact flight_density_pos t hT (Or.inr rfl) hz hz1 x
  · rw [modeDensInf, hy.tsum_eq]; exact flight_density_pos t hT (Or.inr rfl) hz hz1 y

end gas

/-! ## D. The length of the correlations -/

/-- The length `Lᵢ = √(1 + ωᵢ²t²) ξᵢ √(sinh(ħωᵢ/k_BT))` over which two atoms are correlated. -/
noncomputable def hbtLength (i : Fin d) : ℝ :=
  growth (T.ω i) t * trapLength T i * √(Real.sinh (T.quantum i / kT))

/-- The root mean square size `sᵢ = ξᵢ √(coth(ħωᵢ/2k_BT)/2)` of a dilute cloud in the trap. -/
noncomputable def sourceSize (i : Fin d) : ℝ :=
  trapLength T i * √(Real.cosh (T.quantum i / kT / 2) / (2 * Real.sinh (T.quantum i / kT / 2)))

variable {T kT}

private lemma arg_pos (hT : 0 < kT) (i : Fin d) : 0 < T.quantum i / kT := div_pos (T.quantum_pos i) hT

lemma hbtLength_pos (hT : 0 < kT) (i : Fin d) : 0 < hbtLength T kT t i :=
  mul_pos (mul_pos (growth_pos _ _) (trapLength_pos T i))
    (Real.sqrt_pos.2 (Real.sinh_pos_iff.2 (arg_pos hT i)))

lemma sourceSize_pos (hT : 0 < kT) (i : Fin d) : 0 < sourceSize T kT i := by
  have := Real.sinh_pos_iff.2 (half_pos (arg_pos (T := T) hT i))
  exact mul_pos (trapLength_pos T i) (Real.sqrt_pos.2 (div_pos (Real.cosh_pos _) (by positivity)))

lemma abs_quantumFactor_lt_one (hT : 0 < kT) (i : Fin d) : |quantumFactor T kT i| < 1 := by
  rw [abs_of_pos (quantumFactor_pos T kT i)]; exact quantumFactor_lt_one T kT hT i

/-- `2q/(1 - q²) = 1/sinh a` for `q = e^{-a}`. -/
lemma two_mul_div_eq_sinh (a : ℝ) :
    2 * Real.exp (-a) / (1 - Real.exp (-a) ^ 2) = (Real.sinh a)⁻¹ := by
  rw [Real.sinh_eq, inv_div]
  have h : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have h1 : 1 - Real.exp (-a) ^ 2 = Real.exp (-a) * (Real.exp a - Real.exp (-a)) := by
    linear_combination -h
  rw [h1, mul_comm 2, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The sum over the axes in terms of the correlation lengths. -/
lemma sum_eq_hbtLength (hT : 0 < kT) (x y : Fin d → ℝ) :
    ∑ i, 2 * quantumFactor T kT i / (1 - quantumFactor T kT i ^ 2) *
      (shrink T t x i - shrink T t y i) ^ 2 / trapLength T i ^ 2 =
        ∑ i, (x i - y i) ^ 2 / hbtLength T kT t i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  have h1 := Real.sinh_pos_iff.2 (arg_pos (T := T) hT i)
  have h2 := (growth_pos (T.ω i) t).ne'
  have h3 := (trapLength_pos T i).ne'
  rw [quantumFactor, two_mul_div_eq_sinh, hbtLength, shrink, shrink, mul_pow, mul_pow,
    Real.sq_sqrt h1.le]
  field_simp

/-- **A dilute released gas**: `|g⁽¹⁾|² → exp(-∑ (xᵢ - yᵢ)²/Lᵢ²)` for `z → 0`, for bosons and fermions. -/
theorem tendsto_released_coherence (hT : 0 < kT) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x y : Fin d → ℝ) :
    Tendsto (fun z => coherence (trapLength T) (quantumFactor T kT) ε z (shrink T t x) (shrink T t y))
      (𝓝[>] 0) (𝓝 (Real.exp (-∑ i, (x i - y i) ^ 2 / hbtLength T kT t i ^ 2))) := by
  rw [← sum_eq_hbtLength t hT]
  exact tendsto_coherence (trapLength_pos T) (fun i => (quantumFactor_pos T kT i).le)
    (quantumFactor_lt_one T kT hT) hε _ _

private lemma cancel_factors {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (k p q : ℝ) :
    (b * (c * k)) ^ 2 / (b * (c * p) * (b * (c * q))) = k ^ 2 / (p * q) := by
  rw [show (b * (c * k)) ^ 2 = (b * c) ^ 2 * k ^ 2 by ring,
    show b * (c * p) * (b * (c * q)) = (b * c) ^ 2 * (p * q) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 (mul_ne_zero hb hc))]

/-- `G⁽¹⁾` of the released gas with Boltzmann weights is one Gaussian. -/
theorem hasSum_classical (hT : 0 < kT) (z : ℝ) (x y : Fin d → ℝ) :
    HasSum (fun n => ((levelFactor T kT z n : ℝ) : ℂ) * (conj (released T n x t) * released T n y t))
      (flightPhase T t x y * (((∏ i, growth (T.ω i) t)⁻¹ * (z * mehlerD (trapLength T)
        (quantumFactor T kT) (shrink T t x) (shrink T t y)) : ℝ) : ℂ)) := by
  have h1 := hasSum_waveD (trapLength_pos T) (abs_quantumFactor_lt_one (T := T) hT) (shrink T t x)
    (shrink T t y)
  have h2 := (Complex.hasSum_ofReal.2 ((h1.mul_left z).mul_left
    (∏ i, growth (T.ω i) t)⁻¹)).mul_left (flightPhase T t x y)
  convert h2 using 1
  funext n
  rw [conj_released_mul, levelFactor_eq]
  push_cast; ring

/-- The density with Boltzmann weights is the diagonal of the released kernel. -/
theorem hasSum_density_classical (hT : 0 < kT) (z : ℝ) (x : Fin d → ℝ) :
    HasSum (fun n => levelFactor T kT z n * ‖released T n x t‖ ^ 2)
      ((∏ i, growth (T.ω i) t)⁻¹ * (z * mehlerD (trapLength T) (quantumFactor T kT)
        (shrink T t x) (shrink T t x))) := by
  have h := hasSum_classical (T := T) t hT z x x
  rw [show flightPhase T t x x = 1 by simp [flightPhase], one_mul] at h
  refine Complex.hasSum_ofReal.1 ?_
  convert h using 1
  funext k
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

/-- **Boltzmann weights**: with `z e^{-E/k_BT}` atoms in each level, `|g⁽¹⁾|²` is this Gaussian exactly. -/
theorem norm_sq_g1_classical (hT : 0 < kT) {z : ℝ} (hz : 0 < z) (x y : Fin d → ℝ) :
    ‖modeG1Inf (levelFactor T kT z) (fun n x => released T n x t) x y‖ ^ 2 =
      Real.exp (-∑ i, (x i - y i) ^ 2 / hbtLength T kT t i ^ 2) := by
  have hq := abs_quantumFactor_lt_one (T := T) hT
  have hp := prod_pos fun i (_ : i ∈ univ) => growth_pos (T.ω i) t
  have h1 := hasSum_density_classical (T := T) t hT z
  have h3 : ∀ x : Fin d → ℝ, 0 < (∏ i, growth (T.ω i) t)⁻¹ * (z * mehlerD (trapLength T)
      (quantumFactor T kT) (shrink T t x) (shrink T t x)) := fun x =>
    mul_pos (inv_pos.2 hp) (mul_pos hz (mehlerD_pos (trapLength_pos T) hq _ _))
  have h4 := norm_sq_modeG1Inf (n := levelFactor T kT z) (u := fun n x => released T n x t)
    (norm_flightPhase T t x y) (hasSum_classical (T := T) t hT z x y) (h1 x) (h1 y) (h3 x) (h3 y)
  rw [h4, ← sum_eq_hbtLength t hT, ← mehlerD_sq_div (trapLength_pos T) hq]
  exact cancel_factors (inv_ne_zero hp.ne') hz.ne' _ _ _

/-- **The dilute cloud in the trap** is a Gaussian of the size `sᵢ` along each axis. -/
theorem sourceDensity (hT : 0 < kT) (x : Fin d → ℝ) :
    mehlerD (trapLength T) (quantumFactor T kT) x x =
      mehlerD (trapLength T) (quantumFactor T kT) 0 0 *
        Real.exp (-∑ i, x i ^ 2 / (2 * sourceSize T kT i ^ 2)) := by
  have hq := abs_quantumFactor_lt_one (T := T) hT
  rw [mehlerD, mehlerD, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mehler_self _ (hq i), mehler_self _ (hq i), mul_assoc, ← Real.exp_add]
  congr 2
  set a := T.quantum i / kT / 2 with ha
  have h1 : 0 < Real.sinh a := Real.sinh_pos_iff.2 (half_pos (arg_pos hT i))
  have h2 := Real.cosh_pos a
  have e : quantumFactor T kT i = Real.exp (-a) * Real.exp (-a) := by
    rw [quantumFactor, ← Real.exp_add]; congr 1; rw [ha]; ring
  have h3 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have e1 : 1 - quantumFactor T kT i = 2 * Real.exp (-a) * Real.sinh a := by
    rw [e, Real.sinh_eq]; linear_combination -h3
  have e2 : 1 + quantumFactor T kT i = 2 * Real.exp (-a) * Real.cosh a := by
    rw [e, Real.cosh_eq]; linear_combination -h3
  have h4 := (Real.exp_pos (-a)).ne'
  have h5 := (trapLength_pos T i).ne'
  rw [e1, e2, sourceSize, ← ha, mul_pow, Real.sq_sqrt (by positivity)]
  simp only [Pi.zero_apply]
  field_simp
  ring

/-- **The correlation length from the size of the source**:
`L² = (ħt/ms)² (1 + 1/ω²t²) cosh²(ħω/2k_BT)`. -/
theorem hbtLength_sq (hT : 0 < kT) (ht : t ≠ 0) (i : Fin d) :
    hbtLength T kT t i ^ 2 = (ℏ * t / (T.m * sourceSize T kT i)) ^ 2 * (1 + 1 / (T.ω i * t) ^ 2) *
      Real.cosh (T.quantum i / kT / 2) ^ 2 := by
  set a := T.quantum i / kT / 2 with ha
  have h1 : 0 < Real.sinh a := Real.sinh_pos_iff.2 (half_pos (arg_pos hT i))
  have h2 := Real.cosh_pos a
  have h3 : Real.sinh (T.quantum i / kT) = 2 * Real.sinh a * Real.cosh a := by
    rw [← Real.sinh_two_mul]; congr 1; rw [ha]; ring
  have h4 : trapLength T i ^ 2 = ℏ / (T.m * T.ω i) := (T.axis i).ξ_sq
  have hm := T.hm
  have hω := T.hω i
  have hh : (0 : ℝ) < ℏ := ℏ_pos
  rw [hbtLength, sourceSize, ← ha, mul_pow, mul_pow, growth_sq, h3, Real.sq_sqrt (by positivity),
    div_pow, mul_pow (T.m), mul_pow (trapLength T i), Real.sq_sqrt (by positivity), h4]
  field_simp
  ring

/-- **The length is never below `ħt/ms`**, that of a source of size `s` seen from far away. -/
theorem le_hbtLength (hT : 0 < kT) (ht : 0 < t) (i : Fin d) :
    ℏ * t / (T.m * sourceSize T kT i) ≤ hbtLength T kT t i := by
  have h0 : 0 ≤ ℏ * t / (T.m * sourceSize T kT i) :=
    div_nonneg (mul_nonneg ℏ_pos.le ht.le) (mul_pos T.hm (sourceSize_pos hT i)).le
  refine (sq_le_sq₀ h0 (hbtLength_pos t hT i).le).1 ?_
  rw [hbtLength_sq t hT ht.ne', mul_assoc]
  refine le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le ?_ ?_)
  · have : 0 ≤ 1 / (T.ω i * t) ^ 2 := by positivity
    linarith
  · exact one_le_pow₀ (Real.one_le_cosh _)

end PhyslibColdAtoms.Correlations
