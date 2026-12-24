/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.EdgeGrowth
import PhyslibColdAtoms.Scattering.Legendre
import PhyslibColdAtoms.Scattering.PacketBell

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

The waves with `l ≥ 1` grow at the edge, which `EdgeGrowth` reduces to one wave without a zero. For a
potential with bound states in the higher waves it has to be checked wave by wave, until one has no
zero. The potential has a finite range; a tail such as `1/r⁶` is cut off at `R`. The amplitude is taken as
the partial-wave series; that this series is the wave of the two atoms in space is shown for the
s-wave and the p-wave only.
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

lemma abs_inner_direction_le {e : Space3} (he : ‖e‖ = 1) (n : Direction) :
    |inner ℝ (n : Space3) e| ≤ 1 := by
  have h := abs_real_inner_le_norm (n : Space3) e
  have hn : ‖(n : Space3)‖ = 1 := by simp
  rwa [hn, he, one_mul] at h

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
        fun _ => S.fullAmplitude k e n' := by
  set ε := 9 / 8 * (S.range * (k * S.range) ^ 2) with hε
  set u := S.fullAmplitude k e n
  set w := S.fullAmplitude k e n'
  have hu := norm_sub_sWave_le hk hR hkR he h n
  have hw := norm_sub_sWave_le hk hR hkR he h n'
  have hε0 : 0 ≤ ε := by positivity
  set g := ‖S.amplitude k‖ - ε with hg
  have hg0 : 0 < g := sub_pos.2 hf
  have low : ∀ z : ℂ, ‖z - S.amplitude k‖ ≤ ε → g ≤ ‖z‖ := fun z hz => by
    have := norm_sub_norm_le (S.amplitude k) z
    rw [norm_sub_rev] at this
    linarith
  have gu := low u hu
  have gw := low w hw
  have hd : ‖u - w‖ ≤ 2 * ε := by
    have := norm_sub_le (u - S.amplitude k) (w - S.amplitude k)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  have e1 : branchWeight (Measure.dirac ()) (fun _ => u) (fun _ => w) = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    simp [branchWeight]
  have h0 : 0 < branchWeight (Measure.dirac ()) (fun _ => u) (fun _ => w) := by
    rw [e1]; have := hg0.trans_le gu; positivity
  have h1 := one_sub_le_visibility (ν := Measure.dirac ()) (memLp_const u) (memLp_const w) h0 0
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

/-- The CHSH value of the pairs in the directions `n` and `n'` (and their opposites), for the laser
phases that suit their amplitudes. -/
noncomputable def haloCHSH (S : ShortRange) (k : ℝ) (e : Space3) (n n' : Direction) : ℝ :=
  bellS (fun φA φB => packetCorr (Measure.dirac ()) (fun _ => splitter φA) (fun _ => splitter φB)
      (fun _ => S.fullAmplitude k e n) fun _ => S.fullAmplitude k e n')
    (branchPhase (Measure.dirac ()) (fun _ => S.fullAmplitude k e n)
      fun _ => S.fullAmplitude k e n')
    (branchPhase (Measure.dirac ()) (fun _ => S.fullAmplitude k e n)
      (fun _ => S.fullAmplitude k e n') + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)

/-- **The Bell test on the halo with every partial wave**:
`S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions, with `ε = (9/8) R (kR)²`. -/
theorem halo_chsh_ge (h : ∀ l, 0 < l → S.GrowsAtEdge l k)
    (hf : 9 / 8 * (S.range * (k * S.range) ^ 2) < ‖S.amplitude k‖) (n n' : Direction) :
    2 * Real.sqrt 2 * (1 - 2 * (9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2 /
        (‖S.amplitude k‖ - 9 / 8 * (S.range * (k * S.range) ^ 2)) ^ 2) ≤
      haloCHSH S k e n n' := by
  have h1 := halo_visibility_ge hk hR hkR he h hf n n'
  have hu := norm_sub_sWave_le hk hR hkR he h n
  have hu0 : 0 < ‖S.fullAmplitude k e n‖ := by
    have := norm_sub_norm_le (S.amplitude k) (S.fullAmplitude k e n)
    rw [norm_sub_rev] at this
    linarith
  have h0 : 0 < branchWeight (Measure.dirac ()) (fun _ => S.fullAmplitude k e n)
      (fun _ => S.fullAmplitude k e n') := by
    simp only [branchWeight, integral_dirac]
    positivity
  rw [haloCHSH, packet_chsh (memLp_const _) (memLp_const _) h0]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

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
  set ε := 9 / 8 * (S.range * (k * S.range) ^ 2) with hε
  have hb : ∀ n, ‖exchanged (-1) (S.fullAmplitude k e) n‖ ^ 2 ≤ (2 * ε) ^ 2 := fun n => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := norm_sub_sWave_le hk hR hkR he h n
    have h2 := norm_sub_sWave_le hk hR hkR he h (-n)
    have e1 : exchanged (-1) (S.fullAmplitude k e) n =
        (S.fullAmplitude k e n - S.amplitude k) - (S.fullAmplitude k e (-n) - S.amplitude k) := by
      rw [exchanged]; push_cast; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hc := continuous_fullAmplitude hk hR hkR he h
  have i1 : Integrable (fun n => ‖exchanged (-1) (S.fullAmplitude k e) n‖ ^ 2) solidAngle :=
    integrable_direction ((hc.add (continuous_const.mul (hc.comp continuous_neg))).norm.pow 2)
  have h1 := integral_mono i1 (integrable_const _) hb
  rw [integral_const, solidAngle_univ, smul_eq_mul] at h1
  rw [identicalCrossSection]
  calc _ ≤ 1 / 2 * (4 * Real.pi * (2 * ε) ^ 2) := by linarith
    _ = _ := by rw [hε]; ring

end Low

/-! ## E. The limit of low energy, every wave included -/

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

lemma tendsto_nhdsGT_pAmplitude (hR : 0 < S.range) (hA : S.pFar ≠ 0) :
    Tendsto (fun k => ‖S.pAmplitude k‖) (𝓝[>] 0) (𝓝 0) := by
  have h1 := ((tendsto_pAmplitude hR hA).mono_left
    (nhdsWithin_mono _ (s := Ioi (0 : ℝ)) fun x (hx : (0 : ℝ) < x) => hx.ne')).norm
  have h2 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : 0 < k := hk
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le]
  field_simp

lemma tendsto_nhdsGT_rest : Tendsto (fun k : ℝ => S.range * (k * S.range) ^ 4 / 8) (𝓝[>] 0)
    (𝓝 0) := by
  have h : Continuous fun k : ℝ => S.range * (k * S.range) ^ 4 / 8 := by fun_prop
  have h1 := h.tendsto 0
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div] at h1
  exact h1.mono_left nhdsWithin_le_nhds

lemma norm_pScattering_le (he : ‖e‖ = 1) (f : ℂ) (n : Direction) :
    ‖pScattering e f n‖ ≤ 3 * ‖f‖ := by
  rw [pScattering, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (abs_inner_direction_le he n)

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
  have f0 := ((S.tendsto_amplitude hp).mono_left hsub).norm
  have f1 := tendsto_nhdsGT_pAmplitude hR hA
  have d0 := tendsto_nhdsGT_rest (S := S)
  set G : ℝ → Direction → ℂ := fun k n => S.amplitude k + pScattering e (S.pAmplitude k) n with hG
  have cG : ∀ k, Continuous (G k) := fun k => continuous_const.add (continuous_pScattering _ _)
  set δ : ℝ → ℝ := fun k => S.range * (k * S.range) ^ 4 / 8 with hδ
  have close : ∀ᶠ k in 𝓝[>] (0 : ℝ), Continuous (S.fullAmplitude k e) ∧
      ∀ n, ‖S.fullAmplitude k e n - G k n‖ ≤ δ k := by
    filter_upwards [eventually_small hR, hg] with k hk hgk
    exact ⟨continuous_fullAmplitude hk.1 hR hk.2 he hgk,
      norm_sub_spWave_le hk.1 hR hk.2 he hgk⟩
  -- identical atoms
  have ident : ∀ s : ℝ, |s| = 1 → ∀ M : ℝ → ℝ, (∀ k n, ‖exchanged s (G k) n‖ ≤ M k) →
      ∀ᶠ k in 𝓝[>] (0 : ℝ), |identicalCrossSection s (S.fullAmplitude k e) -
        identicalCrossSection s (G k)| ≤ 2 * Real.pi * (2 * δ k * (2 * M k + 2 * δ k)) := by
    intro s hs M hM
    filter_upwards [close] with k hk
    have cx : ∀ {f : Direction → ℂ}, Continuous f → Continuous (exchanged s f) := fun hf =>
      hf.add (continuous_const.mul (hf.comp continuous_neg))
    have h1 := abs_integral_normSq_sub_le (cx hk.1) (cx (cG k)) (hM k) (δ := 2 * δ k) fun n => by
      have e1 : exchanged s (S.fullAmplitude k e) n - exchanged s (G k) n =
          (S.fullAmplitude k e n - G k n) + s * (S.fullAmplitude k e (-n) - G k (-n)) := by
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
        (𝓝 (4 * Real.pi * S.scatteringLength ^ 2)) := by
      have h2 := ((f0.pow 2).const_mul (4 * Real.pi)).add ((f1.pow 2).const_mul (12 * Real.pi))
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero] at h2
      refine h2.congr fun k => ?_
      exact (crossSection_s_add_p he _ _).1.symm
    have h2 : Tendsto (fun k => 4 * Real.pi *
        (δ k * (2 * (‖S.amplitude k‖ + 3 * ‖S.pAmplitude k‖) + δ k))) (𝓝[>] 0) (𝓝 0) := by
      have := ((d0.mul (((f0.add (f1.const_mul 3)).const_mul 2).add d0)).const_mul (4 * Real.pi))
      simpa using this
    have h3 : Tendsto (fun k => totalCrossSection (S.fullAmplitude k e) - totalCrossSection (G k))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [close] with k hk
      exact abs_integral_normSq_sub_le hk.1 (cG k) (fun n => (norm_add_le _ _).trans
        (by linarith [norm_pScattering_le he (S.pAmplitude k) n])) hk.2
    simpa using h3.add h1
  · have h1 : Tendsto (fun k => identicalCrossSection 1 (G k)) (𝓝[>] 0)
        (𝓝 (8 * Real.pi * S.scatteringLength ^ 2)) :=
      (tendsto_crossSection_bosons_s_add_p hp he).mono_left hsub
    have h2 : Tendsto (fun k => 2 * Real.pi * (2 * δ k * (2 * (2 * ‖S.amplitude k‖) + 2 * δ k)))
        (𝓝[>] 0) (𝓝 0) := by
      have := (((d0.const_mul 2).mul (((f0.const_mul 2).const_mul 2).add
        (d0.const_mul 2))).const_mul (2 * Real.pi))
      simpa using this
    have h3 : Tendsto (fun k => identicalCrossSection 1 (S.fullAmplitude k e) -
        identicalCrossSection 1 (G k)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (ident 1 (by simp) (fun k => 2 * ‖S.amplitude k‖)
        fun k n => le_of_eq ?_) h2
      have : exchanged 1 (G k) n = 2 * S.amplitude k := by
        simp only [exchanged, hG, pScattering_neg]; push_cast; ring
      rw [this, norm_mul, Complex.norm_ofNat]
    simpa using h3.add h1
  · have h1 : Tendsto (fun k => identicalCrossSection (-1) (G k) / k ^ 4) (𝓝[>] 0)
        (𝓝 (24 * Real.pi * S.scatteringVolume ^ 2)) :=
      (tendsto_crossSection_fermions hR hA he).mono_left hsub
    have h2 : Tendsto (fun k => 2 * Real.pi * (2 * (S.range ^ 5 / 8) *
        (2 * (6 * ‖S.pAmplitude k‖) + 2 * δ k))) (𝓝[>] 0) (𝓝 0) := by
      have := ((((f1.const_mul 6).const_mul 2).add (d0.const_mul 2)).const_mul
        (2 * (S.range ^ 5 / 8))).const_mul (2 * Real.pi)
      simpa using this
    have h3 : Tendsto (fun k => identicalCrossSection (-1) (S.fullAmplitude k e) / k ^ 4 -
        identicalCrossSection (-1) (G k) / k ^ 4) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [ident (-1) (by simp) (fun k => 6 * ‖S.pAmplitude k‖) (fun k n => by
        have h5 : exchanged (-1) (G k) n = 2 * pScattering e (S.pAmplitude k) n := by
          simp only [exchanged, hG, pScattering_neg]; push_cast; ring
        rw [h5, norm_mul, Complex.norm_ofNat]
        linarith [norm_pScattering_le he (S.pAmplitude k) n]), self_mem_nhdsWithin] with k h4 hk
      have hk : 0 < k := hk
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < k ^ 4),
        div_le_iff₀ (by positivity)]
      refine h4.trans (le_of_eq ?_)
      simp only [hδ]
      ring
    simpa using h3.add h1

include hR he hg in
/-- **At low energy the halo violates the CHSH inequality as much as quantum mechanics allows**, with
every partial wave and for any two directions: `S → 2√2`. -/
theorem tendsto_halo_chsh (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0) (ha : S.scatteringLength ≠ 0)
    (n n' : Direction) :
    Tendsto (fun k => haloCHSH S k e n n') (𝓝[>] 0) (𝓝 (2 * Real.sqrt 2)) := by
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => hx.ne'
  have f0 := (S.tendsto_amplitude hp).mono_left hsub
  have f1 := tendsto_nhdsGT_pAmplitude hR hA
  -- the amplitude goes to `-a` in every direction
  have hF : ∀ n, Tendsto (fun k => S.fullAmplitude k e n) (𝓝[>] 0)
      (𝓝 (-S.scatteringLength : ℝ)) := fun n => by
    have h1 : Tendsto (fun k => S.fullAmplitude k e n - S.amplitude k) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (tendsto_nhdsGT_rest (S := S)).add (f1.const_mul 3)
      rw [mul_zero, add_zero] at h2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_small hR, hg] with k hk hgk
      have h3 := norm_sub_spWave_le hk.1 hR hk.2 he hgk n
      have h4 := norm_pScattering_le he (S.pAmplitude k) n
      have e1 : S.fullAmplitude k e n - S.amplitude k =
          (S.fullAmplitude k e n - (S.amplitude k + pScattering e (S.pAmplitude k) n)) +
            pScattering e (S.pAmplitude k) n := by ring
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add h3 h4)
    simpa using h1.add f0
  have ha2 : 0 < S.scatteringLength ^ 2 := by positivity
  have hv : Tendsto (fun k => 2 * Real.sqrt 2 * (2 * (‖S.fullAmplitude k e n‖ *
      ‖S.fullAmplitude k e n'‖) / (‖S.fullAmplitude k e n‖ ^ 2 + ‖S.fullAmplitude k e n'‖ ^ 2)))
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt 2)) := by
    have h := ((((hF n).norm.mul (hF n').norm).const_mul 2).div
      (((hF n).norm.pow 2).add ((hF n').norm.pow 2)) (by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
        positivity)).const_mul (2 * Real.sqrt 2)
    have e1 : 2 * (‖((-S.scatteringLength : ℝ) : ℂ)‖ * ‖((-S.scatteringLength : ℝ) : ℂ)‖) /
        (‖((-S.scatteringLength : ℝ) : ℂ)‖ ^ 2 + ‖((-S.scatteringLength : ℝ) : ℂ)‖ ^ 2) = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← sq, sq_abs, neg_sq]
      field_simp
      norm_num
    rw [e1, mul_one] at h
    exact h
  refine hv.congr' ?_
  have hpos : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < ‖S.fullAmplitude k e n‖ :=
    (hF n).norm.eventually (lt_mem_nhds (by simpa using ha))
  filter_upwards [hpos] with k hk
  have h0 : 0 < branchWeight (Measure.dirac ()) (fun _ => S.fullAmplitude k e n)
      (fun _ => S.fullAmplitude k e n') := by
    simp only [branchWeight, integral_dirac]
    positivity
  rw [haloCHSH, packet_chsh (memLp_const _) (memLp_const _) h0, visibility, branchWeight,
    branchOverlap]
  simp

end Limits

end ShortRange

end PhyslibColdAtoms.Scattering
