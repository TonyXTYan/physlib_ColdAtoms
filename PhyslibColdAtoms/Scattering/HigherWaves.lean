/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EdgeGrowth
import PhyslibColdAtoms.Scattering.Legendre
import PhyslibColdAtoms.Scattering.NearlyIsotropic

/-!
# All partial waves together

## Overview

The amplitude of a potential that depends on the distance only is the partial-wave series
`f(n) = ∑ (2l+1) f_l P_l(cos ϑ)`, with `ϑ` the angle to the beam. `PartialWaves` bounds each term
whose wave grows at the edge of the potential and `EdgeGrowth` says when that is so. Here the terms
are added up.

The result does not contain the strength of the potential, so it holds for the steep repulsive core
of two real atoms as well as for a hard sphere. It replaces, for sharp momenta, the bound of
`PacketScattering`, which grows with the potential.

## Key results

* `ShortRange.norm_waves_beyond_le` : everything beyond the wave `m` is at most
  `(9/8) R (kR)² ((kR)²/9)^m`, in every direction: **`(9/8) R (kR)²` beyond the s-wave**, and
  `R (kR)⁴/8` beyond the p-wave (`norm_sub_sWave_le`, `norm_sub_spWave_le`).
* `ShortRange.halo_visibility_ge`, `ShortRange.halo_chsh_ge` : the contrast and the CHSH value of
  two directions on the collision halo, `S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` with `ε = (9/8) R (kR)²`;
  `ShortRange.tendsto_halo_chsh` : `S → 2√2` at low energy, for either sign of `a`.
* `ShortRange.crossSection_fermions_le` : identical fermions have `σ ≤ (81π/8) R² (kR)⁴`.
* `ShortRange.tendsto_crossSection_all_waves` : with **every** wave included, `σ → 4πa²` for
  different atoms, `8πa²` for identical bosons and `σ/k⁴ → 24πV_p²` for identical fermions.
* `ShortRange.halo_chsh_ge_of_pWave`, `ShortRange.halo_chsh_ge_of_scatteringLength` : the Bell result
  from the p-wave at one energy, or from the scattering length alone.

## Hypotheses

The finite-energy CHSH bound requires `ε < |f₀|` so the selected amplitudes are nonzero.
The formula compares any two directions. A Bell test uses two distinct momentum modes, ideal
local splitters and correlations conditioned on the selected coincidences.

The waves with `l ≥ 1` grow at the edge, which `EdgeGrowth` reduces to one wave without a zero. For a
potential with bound states in the higher waves it has to be checked wave by wave, until one has no
zero; `NodeCount` does this from two energies. The potential has a finite range; `TailAllWaves` adds
a `1/r⁶` tail. The amplitude is defined here as the partial-wave series; `WaveInSpace` and
`WaveFarAway` show that this series is the scattering wave of the two atoms in space.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology Nat

namespace ShortRange

variable (S : ShortRange)

/-! ## A. The series -/

/-- The term `(2l+1) f_l P_l(cos ϑ)` in the direction `n`, for a beam along `e`. -/
noncomputable def waveOf (k : ℝ) (e : Space3) (l : ℕ) (n : Direction) : ℂ :=
  (2 * l + 1) * S.partialAmplitude l k * (legendre l (inner ℝ (n : Space3) e) : ℝ)

/-- **The amplitude with all partial waves.** -/
noncomputable def fullAmplitude (k : ℝ) (e : Space3) (n : Direction) : ℂ :=
  ∑' l, S.waveOf k e l n

lemma continuous_waveOf (k : ℝ) (e : Space3) (l : ℕ) : Continuous (S.waveOf k e l) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_legendre l).comp (continuous_inner_direction e)))

/-- `9^l ≤ ((2l+1)!!)²`. -/
lemma nine_pow_le (l : ℕ) : (9 : ℝ) ^ l ≤ ((2 * l + 1)‼ : ℕ) ^ 2 := by
  have h : ∀ l : ℕ, (3 : ℝ) ^ l ≤ ((2 * l + 1)‼ : ℕ) := fun l => by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, Nat.doubleFactorial, pow_succ]
      push_cast
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
      have h0 : (0 : ℝ) ≤ ((2 * l + 1)‼ : ℕ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hl h0]
  calc (9 : ℝ) ^ l = (3 ^ l) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (h l) 2

section Bounds

variable {S} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1) {e : Space3}
  (he : ‖e‖ = 1)
include hk hR hkR he

/-- One term, for `l + 1` in place of `l`: at most `R (kR)² ((kR)²/9)^{l-1}`. -/
lemma norm_waveOf_le {l : ℕ} (h : S.GrowsAtEdge (l + 1) k) (n : Direction) :
    ‖S.waveOf k e (l + 1) n‖ ≤
      S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ l := by
  have h1 := S.norm_partialAmplitude_le_of_grows hk hR hkR h
  have h2 := abs_legendre_le_one (l + 1) (abs_inner_direction_le he n)
  have hf : (0 : ℝ) < ((2 * l + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have h3 : ‖(2 * ((l + 1 : ℕ) : ℂ) + 1)‖ = 2 * l + 3 := by
    have : (2 * ((l + 1 : ℕ) : ℂ) + 1) = ((2 * l + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [waveOf, norm_mul, norm_mul, h3, Complex.norm_real, Real.norm_eq_abs]
  have e3 : ((2 * l + 3)‼ : ℕ) = (2 * l + 3) * (2 * l + 1)‼ := Nat.doubleFactorial_add_two _
  calc (2 * l + 3 : ℝ) * ‖S.partialAmplitude (l + 1) k‖ * |legendre (l + 1) (inner ℝ (n : Space3) e)|
      ≤ (2 * l + 3 : ℝ) * ((k * S.range) ^ (2 * l + 3) /
          (((2 * l + 3)‼ : ℕ) * ((2 * l + 1)‼ : ℕ)) / k) * 1 := by gcongr
    _ = S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2) ^ l * (1 / ((2 * l + 1)‼ : ℕ) ^ 2) := by
        rw [e3, ← pow_mul, show 2 * l + 3 = 2 * l + 2 + 1 by ring, pow_succ, pow_add]
        push_cast
        have : (2 * (l : ℝ) + 2 + 1) ≠ 0 := by positivity
        field_simp
        ring
    _ ≤ S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2) ^ l * (1 / 9 ^ l) := by
        have := nine_pow_le l
        gcongr
    _ = _ := by rw [div_pow]; ring

omit he in
lemma hasSum_bound (m : ℕ) : HasSum
      (fun j : ℕ => S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ (m + j))
      (S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ m *
        (1 - (k * S.range) ^ 2 / 9)⁻¹) := by
  have hx : (k * S.range) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hkR
  have h := (hasSum_geometric_of_lt_one (r := (k * S.range) ^ 2 / 9) (by positivity)
    (by linarith)).mul_left (S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ m)
  simpa only [pow_add, mul_assoc] using h

/-- The series converges when all waves from some `l` on grow at the edge. -/
lemma summable_waveOf {m : ℕ} (h : ∀ l, m < l → S.GrowsAtEdge l k) (n : Direction) :
    Summable fun l => S.waveOf k e l n := by
  rw [← summable_nat_add_iff (m + 1)]
  refine Summable.of_norm_bounded (hasSum_bound hk hR hkR m).summable fun j => ?_
  have := norm_waveOf_le hk hR hkR he (l := m + j) (h _ (by omega)) n
  rwa [show j + (m + 1) = m + j + 1 by ring]

/-- **Everything beyond the wave `m`**, in every direction, is at most
`(9/8) R (kR)² ((kR)²/9)^m`, if those waves grow at the edge. The strength of the potential does not
occur. -/
theorem norm_waves_beyond_le {m : ℕ} (h : ∀ l, m < l → S.GrowsAtEdge l k) (n : Direction) :
    ‖S.fullAmplitude k e n - ∑ l ∈ Finset.range (m + 1), S.waveOf k e l n‖ ≤
      9 / 8 * (S.range * (k * S.range) ^ 2 * ((k * S.range) ^ 2 / 9) ^ m) := by
  have hs := summable_waveOf hk hR hkR he h n
  have h1 := hs.sum_add_tsum_nat_add (m + 1)
  have hx : (k * S.range) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hkR
  rw [fullAmplitude, ← h1, add_sub_cancel_left]
  have h2 := tsum_of_norm_bounded (hasSum_bound hk hR hkR m)
    (f := fun j => S.waveOf k e (j + (m + 1)) n) fun j => by
      have := norm_waveOf_le hk hR hkR he (l := m + j) (h _ (by omega)) n
      rwa [show j + (m + 1) = m + j + 1 by ring]
  refine h2.trans ?_
  rw [mul_comm (9 / 8 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- It is continuous in the direction. -/
lemma continuous_fullAmplitude {m : ℕ} (h : ∀ l, m < l → S.GrowsAtEdge l k) :
    Continuous (S.fullAmplitude k e) := by
  have e1 : S.fullAmplitude k e = fun n => ∑ l ∈ Finset.range (m + 1), S.waveOf k e l n +
      ∑' j, S.waveOf k e (j + (m + 1)) n :=
    funext fun n => ((summable_waveOf hk hR hkR he h n).sum_add_tsum_nat_add (m + 1)).symm
  rw [e1]
  refine (continuous_finsetSum _ fun l _ => S.continuous_waveOf k e l).add
    (continuous_tsum (fun j => S.continuous_waveOf k e _) (hasSum_bound hk hR hkR m).summable
      fun j n => ?_)
  have := norm_waveOf_le hk hR hkR he (l := m + j) (h _ (by omega)) n
  rwa [show j + (m + 1) = m + j + 1 by ring]

end Bounds

/-! ## B. The s-wave and the p-wave -/

/-- The first term is the s-wave of `LowEnergy`. -/
theorem partialAmplitude_zero {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) :
    S.partialAmplitude 0 k = S.amplitude k := by
  -- the two solutions are proportional at the edge
  have hw : S.u k S.range * S.radialSlope 0 k S.range = S.radial 0 k S.range * S.p k S.range := by
    rcases S.core_le.eq_or_lt with h | h
    · have h0 : S.radial 0 k S.range = 0 := by
        rw [radial, ← h, S.regular_core _ k (h ▸ hR.ne'), mul_zero]
      rw [h0, ← h, S.u_core]; ring
    · have h1 := S.radialFrom_u k
      have h2 := S.radialFrom_radial 0 k
      have hm : S.range ∈ Ioc S.core S.range := right_mem_Ioc.2 h
      have h3 := h1.wronskian_nonneg h2 hm fun r _ => by simp
      have h4 := h2.wronskian_nonneg h1 hm fun r _ => by simp
      linarith
  obtain ⟨c, hc, e1, e2⟩ : ∃ c : ℝ, c ≠ 0 ∧ S.radial 0 k S.range = c * S.u k S.range ∧
      S.radialSlope 0 k S.range = c * S.p k S.range := by
    have hn := S.radial_ne_zero_or 0 k hR S.core_le
    rcases S.u_ne_zero_or_p_ne_zero k S.range with h | h
    · refine ⟨S.radial 0 k S.range / S.u k S.range, ?_, by field_simp, by field_simp; linarith⟩
      refine div_ne_zero (fun h0 => ?_) h
      rw [h0, zero_mul] at hw
      exact hn.elim (· h0) (· ((mul_eq_zero.1 hw).resolve_left h))
    · refine ⟨S.radialSlope 0 k S.range / S.p k S.range, ?_, by field_simp; linarith, by field_simp⟩
      refine div_ne_zero (fun h0 => ?_) h
      rw [h0, mul_zero] at hw
      exact hn.elim (· ((mul_eq_zero.1 hw.symm).resolve_right h)) (· h0)
  have hC : S.waveCos 0 k = c / k * S.cosPart k := by
    rw [waveCos, matchWith, e1, e2, freeC_zero, cosPart]
    simp only [freeC']
    ring
  have hS : S.waveSin 0 k = c / k * S.sinPart k := by
    rw [waveSin, matchWith, e1, e2, freeS_zero, sinPart]
    simp only [freeS']
    ring
  have hck : ((c / k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hc hk
  have hj := S.jost_ne_zero hk
  have e3 : (S.waveCos 0 k - Complex.I * S.waveSin 0 k : ℂ) = ((c / k : ℝ) : ℂ) * S.jost k := by
    rw [hC, hS, jost]; push_cast; ring
  rw [partialAmplitude, amplitude, e3, hS, mul_div_assoc, Complex.ofReal_mul,
    mul_div_mul_left _ _ hck]

lemma waveOf_zero {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (e : Space3) (n : Direction) :
    S.waveOf k e 0 n = S.amplitude k := by
  rw [waveOf, S.partialAmplitude_zero hk hR]; simp

lemma waveOf_one {k : ℝ} (hk : k ≠ 0) (hR : 0 < S.range) (e : Space3) (n : Direction) :
    S.waveOf k e 1 n = pScattering e (S.pAmplitude k) n := by
  rw [waveOf, S.partialAmplitude_one hk hR, pScattering, legendre_one]
  push_cast
  ring

section Low

variable {S} {k : ℝ} (hk : 0 < k) (hR : 0 < S.range) (hkR : k * S.range ≤ 1) {e : Space3}
  (he : ‖e‖ = 1)
include hk hR hkR he

/-- **Everything beyond the s-wave** is at most `(9/8) R (kR)²`. -/
theorem norm_sub_sWave_le (h : ∀ l, 0 < l → S.GrowsAtEdge l k) (n : Direction) :
    ‖S.fullAmplitude k e n - S.amplitude k‖ ≤ 9 / 8 * (S.range * (k * S.range) ^ 2) := by
  have h1 := norm_waves_beyond_le hk hR hkR he h n
  simpa [S.waveOf_zero hk.ne' hR] using h1

/-- **Everything beyond the p-wave** is at most `R (kR)⁴/8`. -/
theorem norm_sub_spWave_le (h : ∀ l, 1 < l → S.GrowsAtEdge l k) (n : Direction) :
    ‖S.fullAmplitude k e n - (S.amplitude k + pScattering e (S.pAmplitude k) n)‖ ≤
      S.range * (k * S.range) ^ 4 / 8 := by
  have h1 := norm_waves_beyond_le hk hR hkR he h n
  rw [Finset.sum_range_succ, Finset.sum_range_one, S.waveOf_zero hk.ne' hR,
    S.waveOf_one hk.ne' hR] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-! ## C. The Bell test on the halo -/

/-- **The contrast of two directions on the halo**: at least `1 - 2ε²/(|f₀| - ε)²`, with
`ε = (9/8) R (kR)²`. -/
theorem halo_visibility_ge (h : ∀ l, 0 < l → S.GrowsAtEdge l k)
    (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖) (n n' : Direction) :
    1 - 2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
        (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 ≤
      visibility (Measure.dirac ()) (fun _ => S.fullAmplitude k e n)
        fun _ => S.fullAmplitude k e n' :=
  visibility_ge_of_close (norm_sub_sWave_le hk hR hkR he h) hf n n'

/-- The CHSH value of the pairs in the directions `n` and `n'` (and their opposites), for the laser
phases that suit their amplitudes. -/
noncomputable def haloCHSH (S : ShortRange) (k : ℝ) (e : Space3) (n n' : Direction) : ℝ :=
  directionCHSH (S.fullAmplitude k e) n n'

/-- **The Bell test on the halo with every partial wave**:
`S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions, with `ε = (9/8) R (kR)²`. -/
theorem halo_chsh_ge (h : ∀ l, 0 < l → S.GrowsAtEdge l k)
    (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖) (n n' : Direction) :
    2 * Real.sqrt 2 * (1 - 2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
        (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
      haloCHSH S k e n n' :=
  chsh_ge_of_close (norm_sub_sWave_le hk hR hkR he h) hf n n'

/-- **From the scattering length alone.** If the zero-energy s-wave has no zero up to the range and
`0 ≤ a < R`, the bound holds for all `kR ≤ 1` for which `|f₀| > ε`. -/
theorem halo_chsh_ge_of_scatteringLength (hc : S.core < S.range)
    (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.u 0 r) (ha : 0 ≤ S.scatteringLength)
    (ha' : S.scatteringLength < S.range)
    (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖) (n n' : Direction) :
    2 * Real.sqrt 2 * (1 - 2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
        (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
      haloCHSH S k e n n' :=
  halo_chsh_ge hk hR hkR he
    (fun _ hl => S.growsAtEdge_of_scatteringLength hc hu ha ha' hl hk.le hkR) hf n n'

omit hk in
/-- **One wave at one energy is enough**, for either sign of the scattering length and also when the
s-wave has a bound state. If the p-wave at the wave number `k₀` has no zero up to the range and
`u₁(R) ≤ R u₁'(R)`, the bound holds for all `0 < k ≤ k₀`. -/
theorem halo_chsh_ge_of_pWave (hc : S.core < S.range) {k₀ : ℝ} (hk : 0 < k) (hk₀ : k ≤ k₀)
    (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.radial 1 k₀ r)
    (hg : S.radial 1 k₀ S.range ≤ S.range * S.radialSlope 1 k₀ S.range)
    (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖) (n n' : Direction) :
    2 * Real.sqrt 2 * (1 - 2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
        (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
      haloCHSH S k e n n' :=
  halo_chsh_ge hk hR hkR he (fun _ hl => S.growsAtEdge_of_wave hc hl
    (pow_le_pow_left₀ hk.le hk₀ 2) hu hg) hf n n'

/-! ## D. Cross-sections -/

/-- **Identical fermions, every wave included**: `σ ≤ (81π/8) R² (kR)⁴`. -/
theorem crossSection_fermions_le (h : ∀ l, 0 < l → S.GrowsAtEdge l k) :
    identicalCrossSection (-1) (S.fullAmplitude k e) ≤
      81 * Real.pi / 8 * (S.range ^ 2 * (k * S.range) ^ 4) := by
  refine (crossSection_fermions_le_of_close (continuous_fullAmplitude hk hR hkR he h)
    (norm_sub_sWave_le hk hR hkR he h)).trans (le_of_eq ?_)
  ring

end Low

/-! ## E. The limit of low energy, every wave included -/

section Limits

variable {S} {e : Space3} (hR : 0 < S.range) (he : ‖e‖ = 1)
  (hg : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ l, 1 < l → S.GrowsAtEdge l k)

/-- Small wave numbers. -/
lemma eventually_small (hR : 0 < S.range) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k ∧ k * S.range ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hR)] with k hk
  refine ⟨hk.1, ?_⟩
  have := mul_le_mul_of_nonneg_right hk.2.le hR.le
  rwa [inv_mul_cancel₀ hR.ne'] at this

/-- The condition from the scattering length. -/
lemma eventually_grows_of_scatteringLength (hc : S.core < S.range)
    (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.u 0 r) (ha : 0 ≤ S.scatteringLength)
    (ha' : S.scatteringLength < S.range) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ l, 1 < l → S.GrowsAtEdge l k := by
  filter_upwards [eventually_small (S.core_nonneg.trans_lt hc)] with k hk l hl
  exact S.growsAtEdge_of_scatteringLength hc hu ha ha' hl.le hk.1.le hk.2

/-- The condition from the scattering volume, for either sign of the scattering length. -/
lemma eventually_grows_of_scatteringVolume (hc : S.core < S.range)
    (hu : ∀ r ∈ Ioc S.core S.range, 0 < S.pWave 0 r) (hA : S.pFar ≠ 0)
    (hV : -(S.range ^ 3 / 6) ≤ S.scatteringVolume) (hV' : S.scatteringVolume < S.range ^ 3 / 3) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ l, 1 < l → S.GrowsAtEdge l k := by
  filter_upwards [eventually_small (S.core_nonneg.trans_lt hc)] with k hk l hl
  exact S.growsAtEdge_of_scatteringVolume hc hu hA hV hV' hl hk.1.le hk.2

lemma eventually_close (hR : 0 < S.range) (he : ‖e‖ = 1)
    (hg : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ l, 1 < l → S.GrowsAtEdge l k) :
    ∀ᶠ k in 𝓝[>] (0 : ℝ), Continuous (S.fullAmplitude k e) ∧
      ∀ n, ‖S.fullAmplitude k e n - (S.amplitude k + pScattering e (S.pAmplitude k) n)‖ ≤
        S.range ^ 4 / 8 * k ^ 3 := by
  filter_upwards [eventually_small hR, hg] with k hk hgk
  refine ⟨continuous_fullAmplitude hk.1 hR hk.2 he hgk, fun n =>
    (norm_sub_spWave_le hk.1 hR hk.2 he hgk n).trans ?_⟩
  have hk0 := hk.1
  calc S.range * (k * S.range) ^ 4 / 8 = S.range ^ 4 / 8 * k ^ 3 * (k * S.range) := by ring
    _ ≤ S.range ^ 4 / 8 * k ^ 3 * 1 := by gcongr; exact hk.2
    _ = _ := mul_one _

include hR he hg in
/-- **Low-energy cross-sections with every partial wave**: `4πa²` for different atoms, `8πa²` for
identical bosons, and `24πV_p² k⁴` for identical fermions. -/
theorem tendsto_crossSection_all_waves (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0) :
    Tendsto (fun k => totalCrossSection (S.fullAmplitude k e)) (𝓝[>] 0)
        (𝓝 (4 * Real.pi * S.scatteringLength ^ 2)) ∧
      Tendsto (fun k => identicalCrossSection 1 (S.fullAmplitude k e)) (𝓝[>] 0)
        (𝓝 (8 * Real.pi * S.scatteringLength ^ 2)) ∧
      Tendsto (fun k => identicalCrossSection (-1) (S.fullAmplitude k e) / k ^ 4) (𝓝[>] 0)
        (𝓝 (24 * Real.pi * S.scatteringVolume ^ 2)) := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => hx.ne'
  exact tendsto_crossSections_of_close he ((S.tendsto_amplitude hp).mono_left hsub)
    ((tendsto_pAmplitude hR hA).mono_left hsub) (eventually_close hR he hg)

include hR he hg in
/-- **At low energy the halo violates the CHSH inequality as much as quantum mechanics allows**, with
every partial wave and for any two directions: `S → 2√2`. -/
theorem tendsto_halo_chsh (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0) (ha : S.scatteringLength ≠ 0)
    (n n' : Direction) :
    Tendsto (fun k => haloCHSH S k e n n') (𝓝[>] 0) (𝓝 (2 * Real.sqrt 2)) := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => hx.ne'
  have hF := fun n => tendsto_of_close he ((S.tendsto_amplitude hp).mono_left hsub)
    ((tendsto_pAmplitude hR hA).mono_left hsub) (eventually_close hR he hg) n
  exact tendsto_chsh (by exact_mod_cast neg_ne_zero.2 ha) (hF n) (hF n')

end Limits

end ShortRange

end PhyslibColdAtoms.Scattering
