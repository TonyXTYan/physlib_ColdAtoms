/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.TailWaves

/-!
# All partial waves of a potential with a `1/r⁶` tail

## Overview

Two atoms attract each other as `-C₆/r⁶` at every distance. `HigherWaves` adds up all partial waves
of a potential cut off at `R`; here the whole tail beyond `R` is included. By `AmplitudeFlow` it
changes the wave `l` by at most `D k² (nearC l/R + farC l k)`, with `|U| ≤ D/r⁶`, and these numbers
can be summed over all `l`.

## Key results

* `SixTail.norm_partialAmplitude_sub_le` : what the tail beyond any `a ≥ R` does to the wave `l`.
* `SixTail.norm_sub_sWave_le` : **everything beyond the s-wave**, in every direction, is at most
  `ε = (9/8) R (kR)² + D k² (75/(32R) + 680 k)`.
* `SixTail.norm_sub_spWave_le` : everything beyond the p-wave is at most `R (kR)⁴/8 + 683 D k³`. A
  `1/r⁶` tail gives the higher waves an amplitude of third order, not a higher one as for a finite
  range.
* `SixTail.halo_chsh_ge`, `SixTail.tendsto_halo_chsh` : **the Bell test on the halo with the whole
  tail**: `S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)`, and `S → 2√2` at low energy.
* `SixTail.tendsto_scatteringVolume`, `SixTail.tendsto_partialAmplitude_one` : a `1/r⁶` tail has a
  scattering volume, and `f₁/k² → -V_p`.
* `SixTail.tendsto_crossSection_all_waves` : `4πa²`, `8πa²` and `24πV_p² k⁴`.

## Hypotheses

The finite-energy CHSH bound requires `ε < |f₀|` so the selected amplitudes are nonzero.
The formula compares any two directions. A Bell test uses two distinct momentum modes, ideal
local splitters and correlations conditioned on the selected coincidences.

`R` is outside the core, `4D ≤ R⁴` (the tail is weaker than `1/(4r²)`), and the waves `l ≥ 1` of the
potential cut at `R` grow at the edge for all `k ≤ κ ≤ 1/R`. `SixTail.of_pWave` gets the last one
from one p-wave without a zero, `SixTail.of_scatteringLength` from the scattering length of the cut
potential, `SixTail.of_nonneg` from repulsion inside `R`; `NodeCount` treats waves with zeros. The constants `680` and `683` are not
sharp. The amplitude is defined here as the partial-wave series; `WaveInSpace` and `WaveFarAway` show
that this series is the scattering wave of the two atoms in space, without the conditions on growth.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology Nat

/-! ## A. Two sums over the angular momentum -/

/-- `(2l+1) nearC l ≤ (25/12)/9^{l-1}`. -/
lemma mul_nearC_le (j : ℕ) : (2 * j + 3 : ℝ) * TailWave.nearC (j + 1) ≤ 25 / 12 * (1 / 9) ^ j := by
  have h1 := ShortRange.nine_pow_le j
  have hf : (0 : ℝ) < ((2 * j + 1)‼ : ℕ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have e3 : ((2 * (j + 1) + 1)‼ : ℕ) = (2 * j + 3) * (2 * j + 1)‼ := Nat.doubleFactorial_add_two _
  rw [TailWave.nearC, e3]
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  calc (2 * j + 3 : ℝ) * (25 / 4 / ((2 * j + 3) * ((2 * j + 1)‼ : ℕ)) ^ 2)
      = 25 / 4 * (1 / (2 * j + 3)) * (1 / ((2 * j + 1)‼ : ℕ) ^ 2) := by field_simp
    _ ≤ 25 / 4 * (1 / 3) * (1 / 9 ^ j) := by gcongr; linarith
    _ = _ := by rw [one_div_pow]; ring

lemma hasSum_near : HasSum (fun j : ℕ => 25 / 12 * (1 / 9 : ℝ) ^ j) (75 / 32) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (25 / 12)
  convert h using 1
  norm_num

/-- `(2l+1) farC l ≤ 680/(l(l+1))`. -/
lemma mul_farC_le (j : ℕ) :
    (2 * j + 3 : ℝ) * TailWave.farC (j + 1) ≤ 680 * (1 / ((j + 1) * (j + 2))) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  rw [TailWave.farC]
  push_cast
  set s := Real.sqrt (((j : ℝ) + 1) * (j + 1 + 1)) with hs
  have hs2 : s ^ 2 = (j + 1) * (j + 2) := by rw [hs, Real.sq_sqrt (by positivity)]; ring
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have h1 : (2 * j + 3 : ℝ) ≤ 17 / 8 * s := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs2]
    nlinarith
  rw [← hs2, mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 320 * s ^ 2)
  linarith [h2, show 17 / 8 * s * (320 * s ^ 2) = 680 * s ^ 3 by ring]

lemma hasSum_far : HasSum (fun j : ℕ => 680 * (1 / (((j : ℝ) + 1) * (j + 2)))) 680 := by
  have h : HasSum (fun j : ℕ => 1 / (((j : ℝ) + 1) * (j + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun j => by positivity]
    have e : ∀ n : ℕ, ∑ j ∈ Finset.range n, 1 / (((j : ℝ) + 1) * (j + 2)) = 1 - 1 / ((n : ℝ) + 1) :=
      fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          field_simp
          ring
    simp only [e]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_sub 1
  simpa using h.mul_left 680

namespace LongTail

/-! ## B. The amplitude -/

/-- The term `(2l+1) f_l P_l(cos ϑ)`. -/
noncomputable def waveOf (L : LongTail) (k : ℝ) (e : Space3) (l : ℕ) (n : Direction) : ℂ :=
  (2 * l + 1) * L.partialAmplitude l k * (legendre l (inner ℝ (n : Space3) e) : ℝ)

/-- **The amplitude with all partial waves**, for the potential with its tail. -/
noncomputable def fullAmplitude (L : LongTail) (k : ℝ) (e : Space3) (n : Direction) : ℂ :=
  ∑' l, L.waveOf k e l n

lemma continuous_waveOf (L : LongTail) (k : ℝ) (e : Space3) (l : ℕ) :
    Continuous (L.waveOf k e l) :=
  continuous_const.mul (Complex.continuous_ofReal.comp
    ((continuous_legendre l).comp (continuous_inner_direction e)))

lemma waveOf_one (L : LongTail) (k : ℝ) (e : Space3) (n : Direction) :
    L.waveOf k e 1 n = pScattering e (L.partialAmplitude 1 k) n := by
  rw [waveOf, pScattering, legendre_one]
  push_cast
  ring

/-- **The scattering volume of a potential with a tail**: the limit for the cut potentials. -/
noncomputable def scatteringVolume (L : LongTail) : ℝ :=
  limUnder atTop fun ρ => (L.cut (max ρ L.core) (le_max_right _ _)).scatteringVolume

end LongTail

/-- The conditions on the potential: a tail `|U| ≤ D/r⁶` beyond `R`, weaker than `1/(4r²)`, and
waves `l ≥ 1` that grow at `R` for all wave numbers up to `κ`. -/
structure SixTail (L : LongTail) (D R κ : ℝ) : Prop where
  core_lt : L.core < R
  tail_le : ∀ r, R < r → |L.U r| ≤ D / r ^ 6
  weak : 4 * D ≤ R ^ 4
  κ_pos : 0 < κ
  κ_le : κ * R ≤ 1
  grows : ∀ l, 1 ≤ l → ∀ k, 0 ≤ k → k ≤ κ → (L.cut R core_lt.le).GrowsAtEdge l k

namespace SixTail

variable {L : LongTail} {D R κ : ℝ}

/-- **From one p-wave**: it has no zero between the core and `R` at the wave number `κ`, and
`u₁(R) ≤ R u₁'(R)` there. -/
theorem of_pWave (hc : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4)
    (hκ : 0 < κ) (hκR : κ * R ≤ 1) (hu : ∀ r ∈ Ioc L.core R, 0 < L.radial 1 κ r)
    (hg : L.radial 1 κ R ≤ R * L.radialSlope 1 κ R) : SixTail L D R κ := by
  refine ⟨hc, hD, hw, hκ, hκR, fun l hl k hk hkκ => ?_⟩
  obtain ⟨e1, e2⟩ := LongTail.radial_eq_cut hc.le 1 κ (r := R) ⟨hc.le, le_rfl⟩
  refine (L.cut R hc.le).growsAtEdge_of_wave hc hl (pow_le_pow_left₀ hk hkκ 2) (fun r hr => ?_) ?_
  · rw [← (LongTail.radial_eq_cut hc.le 1 κ ⟨hr.1.le, hr.2⟩).1]; exact hu r hr
  · rw [e1, e2] at hg; exact hg

/-- **From the scattering length of the cut potential**, up to `kR = 1`: the zero-energy s-wave has
no zero between the core and `R`, and `0 ≤ a_R < R`. -/
theorem of_scatteringLength (hc : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6)
    (hw : 4 * D ≤ R ^ 4) (hu : ∀ r ∈ Ioc L.core R, 0 < L.u 0 r)
    (ha : 0 ≤ (L.cut R hc.le).scatteringLength) (ha' : (L.cut R hc.le).scatteringLength < R) :
    SixTail L D R (1 / R) := by
  have hR0 : 0 < R := L.core_nonneg.trans_lt hc
  have e : 1 / R * R = 1 := by field_simp
  refine ⟨hc, hD, hw, by positivity, e.le, fun l hl k hk hkκ => ?_⟩
  refine (L.cut R hc.le).growsAtEdge_of_scatteringLength hc (fun r hr => ?_) ha ha' hl hk
    ((mul_le_mul_of_nonneg_right hkκ hR0.le).trans e.le)
  rw [← (L.u_eq_cut hc.le 0 ⟨hr.1.le, hr.2⟩).1]; exact hu r hr

/-- **From repulsion inside `R`**, whatever the sign of the tail beyond: `U ≥ 0` between the core
and `R`, up to `kR = 1`. -/
theorem of_nonneg (hc : L.core < R) (hD : ∀ r, R < r → |L.U r| ≤ D / r ^ 6) (hw : 4 * D ≤ R ^ 4)
    (hU : ∀ r ∈ Icc L.core R, 0 ≤ L.U r) : SixTail L D R (1 / R) := by
  have hR0 : 0 < R := L.core_nonneg.trans_lt hc
  have e : 1 / R * R = 1 := by field_simp
  refine ⟨hc, hD, hw, by positivity, e.le, fun l hl k hk hkκ => ?_⟩
  refine (L.cut R hc.le).growsAtEdge_of_nonneg (fun r hr => ?_) hl hk
    ((mul_le_mul_of_nonneg_right hkκ hR0.le).trans e.le)
  change 0 ≤ if r ≤ R then L.U r else 0
  split_ifs with h
  · exact hU r ⟨hr, h⟩
  · exact le_rfl

variable (H : SixTail L D R κ)
include H

lemma R_pos : 0 < R := L.core_nonneg.trans_lt H.core_lt

lemma D_nonneg : 0 ≤ D := TailWave.tail_const_nonneg H.R_pos H.tail_le

lemma grows' {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 ≤ k) (hkκ : k ≤ κ) :
    L.radial l k R ^ 2 ≤ L.radial l k R * (R * L.radialSlope l k R) := by
  have h := H.grows l hl k hk hkκ
  obtain ⟨e1, e2⟩ := LongTail.radial_eq_cut H.core_lt.le l k (r := R) ⟨H.core_lt.le, le_rfl⟩
  rw [e1, e2]; exact h

/-! ## C. What the tail does to one wave -/

section One

variable {k : ℝ} (hk : 0 < k) (hkκ : k ≤ κ)
include hk hkκ

omit hk in
lemma kR_le : k * R ≤ 1 := (mul_le_mul_of_nonneg_right hkκ H.R_pos.le).trans H.κ_le

/-- **The tail beyond `a`** changes the wave `l ≥ 1` by at most `D k² (nearC l/a + farC l k)`. -/
theorem norm_partialAmplitude_sub_le {l : ℕ} (hl : 1 ≤ l) {a : ℝ} (ha : R ≤ a) :
    ‖L.partialAmplitude l k -
        (L.cut a (H.core_lt.le.trans ha)).partialAmplitude l k‖ ≤
      D * k ^ 2 * (TailWave.nearC l / a + TailWave.farC l * k) := by
  rw [← L.flow_eq_cut]
  refine le_of_tendsto ((LongTail.tendsto_flow H.core_lt H.tail_le hk l).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  exact (L.tailWave l k H.core_lt).norm_flow_le hk H.R_pos (H.kR_le hkκ) H.tail_le H.weak hl
    (H.grows' hl hk.le hkκ) ha hb

/-- For `l ≥ 2` the whole tail changes the wave by at most `D k³ (nearC l + farC l)`. -/
theorem norm_partialAmplitude_sub_le_two {l : ℕ} (hl : 2 ≤ l) :
    ‖L.partialAmplitude l k - (L.cut R H.core_lt.le).partialAmplitude l k‖ ≤
      D * k ^ 3 * (TailWave.nearC l + TailWave.farC l) := by
  rw [← L.flow_eq_cut]
  refine le_of_tendsto ((LongTail.tendsto_flow H.core_lt H.tail_le hk l).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop R] with b hb
  exact (L.tailWave l k H.core_lt).norm_flow_le_two hk H.R_pos (H.kR_le hkκ) H.tail_le H.weak
    (by omega) (H.grows' (by omega) hk.le hkκ) hl hb

/-! ## D. All waves -/

variable {e : Space3} (he : ‖e‖ = 1)
include he

omit H hk hkκ in
lemma norm_term_sub_le (S : ShortRange) (l : ℕ) (n : Direction) :
    ‖L.waveOf k e l n - S.waveOf k e l n‖ ≤
      (2 * l + 1) * ‖L.partialAmplitude l k - S.partialAmplitude l k‖ := by
  have h2 := abs_legendre_le_one l (abs_inner_direction_le he n)
  have h3 : ‖(2 * (l : ℂ) + 1)‖ = 2 * l + 1 := by
    have : (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [LongTail.waveOf, ShortRange.waveOf, ← sub_mul, ← mul_sub, norm_mul, norm_mul, h3,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) h2

/-- The term `l + 1`: from the potential up to `R`, and from the tail. -/
lemma norm_waveOf_le (j : ℕ) (n : Direction) : ‖L.waveOf k e (j + 1) n‖ ≤
    R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (0 + j) +
      D * k ^ 2 * (25 / 12 * (1 / 9) ^ j / R + 680 * (1 / (((j : ℝ) + 1) * (j + 2))) * k) := by
  have hR := H.R_pos
  have hD := H.D_nonneg
  have h1 := ShortRange.norm_waveOf_le (S := L.cut R H.core_lt.le) hk hR (H.kR_le hkκ) he
    (H.grows (j + 1) (by omega) k hk.le hkκ) n
  have h2 := norm_term_sub_le (L := L) (k := k) he (L.cut R H.core_lt.le) (j + 1) n
  have h3 := H.norm_partialAmplitude_sub_le hk hkκ (l := j + 1) (by omega) le_rfl
  have h4 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * ‖L.partialAmplitude (j + 1) k -
      (L.cut R H.core_lt.le).partialAmplitude (j + 1) k‖ ≤
      D * k ^ 2 * (25 / 12 * (1 / 9) ^ j / R + 680 * (1 / (((j : ℝ) + 1) * (j + 2))) * k) := by
    calc _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
          (D * k ^ 2 * (TailWave.nearC (j + 1) / R + TailWave.farC (j + 1) * k)) := by gcongr
      _ = D * k ^ 2 * ((2 * j + 3) * TailWave.nearC (j + 1) / R +
          (2 * j + 3) * TailWave.farC (j + 1) * k) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
          (div_le_div_of_nonneg_right (mul_nearC_le j) hR.le)
          (mul_le_mul_of_nonneg_right (mul_farC_le j) hk.le)) (by positivity)
  have h5 := norm_add_le ((L.cut R H.core_lt.le).waveOf k e (j + 1) n)
    (L.waveOf k e (j + 1) n - (L.cut R H.core_lt.le).waveOf k e (j + 1) n)
  rw [add_sub_cancel] at h5
  have h1 : ‖(L.cut R H.core_lt.le).waveOf k e (j + 1) n‖ ≤
    R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ j := h1
  rw [zero_add]
  linarith [h2.trans h4]

/-- The term `l + 2`, with one more power of `k` from the tail. -/
lemma norm_waveOf_le_two (j : ℕ) (n : Direction) : ‖L.waveOf k e (j + 2) n‖ ≤
    R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (1 + j) +
      D * k ^ 3 * (25 / 12 * (1 / 9) ^ j + 680 * (1 / (((j : ℝ) + 1) * (j + 2)))) := by
  have hR := H.R_pos
  have hD := H.D_nonneg
  have h1 := ShortRange.norm_waveOf_le (S := L.cut R H.core_lt.le) hk hR (H.kR_le hkκ) he
    (H.grows (j + 1 + 1) (by omega) k hk.le hkκ) n
  have h2 := norm_term_sub_le (L := L) (k := k) he (L.cut R H.core_lt.le) (j + 2) n
  have h3 := H.norm_partialAmplitude_sub_le_two hk hkκ (l := j + 2) (by omega)
  have b1 : (2 * ((j + 1 : ℕ) : ℝ) + 3) * TailWave.nearC (j + 1 + 1) ≤ 25 / 12 * (1 / 9) ^ j := by
    refine (mul_nearC_le (j + 1)).trans ?_
    rw [pow_succ]
    have : (0 : ℝ) < (1 / 9) ^ j := by positivity
    linarith
  have b2 : (2 * ((j + 1 : ℕ) : ℝ) + 3) * TailWave.farC (j + 1 + 1) ≤
      680 * (1 / (((j : ℝ) + 1) * (j + 2))) := by
    refine (mul_farC_le (j + 1)).trans ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    push_cast
    gcongr <;> linarith
  have h4 : (2 * ((j + 2 : ℕ) : ℝ) + 1) * ‖L.partialAmplitude (j + 2) k -
      (L.cut R H.core_lt.le).partialAmplitude (j + 2) k‖ ≤
      D * k ^ 3 * (25 / 12 * (1 / 9) ^ j + 680 * (1 / (((j : ℝ) + 1) * (j + 2)))) := by
    calc _ ≤ (2 * ((j + 2 : ℕ) : ℝ) + 1) *
          (D * k ^ 3 * (TailWave.nearC (j + 1 + 1) + TailWave.farC (j + 1 + 1))) := by gcongr
      _ = D * k ^ 3 * ((2 * ((j + 1 : ℕ) : ℝ) + 3) * TailWave.nearC (j + 1 + 1) +
          (2 * ((j + 1 : ℕ) : ℝ) + 3) * TailWave.farC (j + 1 + 1)) := by push_cast; ring
      _ ≤ _ := by gcongr
  have h5 := norm_add_le ((L.cut R H.core_lt.le).waveOf k e (j + 2) n)
    (L.waveOf k e (j + 2) n - (L.cut R H.core_lt.le).waveOf k e (j + 2) n)
  rw [add_sub_cancel] at h5
  have h1 : ‖(L.cut R H.core_lt.le).waveOf k e (j + 2) n‖ ≤
    R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (j + 1) := h1
  rw [add_comm 1 j]
  linarith [h2.trans h4]

omit he in
lemma hasSum_terms : HasSum (fun j : ℕ => R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ (0 + j) +
      D * k ^ 2 * (25 / 12 * (1 / 9) ^ j / R + 680 * (1 / (((j : ℝ) + 1) * (j + 2))) * k))
    (R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ 0 * (1 - (k * R) ^ 2 / 9)⁻¹ +
      D * k ^ 2 * (75 / 32 / R + 680 * k)) :=
  (ShortRange.hasSum_bound (S := L.cut R H.core_lt.le) hk H.R_pos (H.kR_le hkκ) 0).add
    (((hasSum_near.div_const R).add (hasSum_far.mul_right k)).mul_left _)

/-- The series converges. -/
lemma summable_waveOf (n : Direction) : Summable fun l => L.waveOf k e l n := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_norm_bounded (H.hasSum_terms hk hkκ).summable fun j =>
    H.norm_waveOf_le hk hkκ he j n

/-- **Everything beyond the s-wave**, with the whole tail and in every direction, is at most
`(9/8) R (kR)² + D k² (75/(32R) + 680 k)`. -/
theorem norm_sub_sWave_le (n : Direction) : ‖L.fullAmplitude k e n - L.amplitude k‖ ≤
    9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k) := by
  have hR := H.R_pos
  have h1 := (H.summable_waveOf hk hkκ he n).sum_add_tsum_nat_add 1
  have h0 : L.waveOf k e 0 n = L.amplitude k := by
    rw [LongTail.waveOf, LongTail.partialAmplitude_zero H.core_lt H.tail_le hk]; simp
  rw [LongTail.fullAmplitude, ← h1, Finset.sum_range_one, h0, add_sub_cancel_left]
  refine (tsum_of_norm_bounded (H.hasSum_terms hk hkκ) fun j =>
    H.norm_waveOf_le hk hkκ he j n).trans ?_
  have hx : (k * R) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (H.kR_le hkκ)
  have h2 : (1 - (k * R) ^ 2 / 9)⁻¹ ≤ 9 / 8 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rw [pow_zero, mul_one, mul_comm (9 / 8 : ℝ)]
  gcongr

/-- **Everything beyond the p-wave** is at most `R (kR)⁴/8 + 683 D k³`. -/
theorem norm_sub_spWave_le (n : Direction) :
    ‖L.fullAmplitude k e n - (L.amplitude k + pScattering e (L.partialAmplitude 1 k) n)‖ ≤
      R * (k * R) ^ 4 / 8 + 683 * (D * k ^ 3) := by
  have hR := H.R_pos
  have hD := H.D_nonneg
  have h1 := (H.summable_waveOf hk hkκ he n).sum_add_tsum_nat_add 2
  have h0 : L.waveOf k e 0 n = L.amplitude k := by
    rw [LongTail.waveOf, LongTail.partialAmplitude_zero H.core_lt H.tail_le hk]; simp
  rw [LongTail.fullAmplitude, ← h1, Finset.sum_range_succ, Finset.sum_range_one, h0, L.waveOf_one,
    add_sub_cancel_left]
  have hs := (ShortRange.hasSum_bound (S := L.cut R H.core_lt.le) hk hR (H.kR_le hkκ) 1).add
    ((hasSum_near.add hasSum_far).mul_left (D * k ^ 3))
  refine (tsum_of_norm_bounded hs fun j => H.norm_waveOf_le_two hk hkκ he j n).trans ?_
  have hx : (k * R) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (H.kR_le hkκ)
  have h2 : (1 - (k * R) ^ 2 / 9)⁻¹ ≤ 9 / 8 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  change R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ 1 * (1 - (k * R) ^ 2 / 9)⁻¹ + _ ≤ _
  have h3 : R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ 1 * (1 - (k * R) ^ 2 / 9)⁻¹ ≤
      R * (k * R) ^ 2 * ((k * R) ^ 2 / 9) ^ 1 * (9 / 8) := by gcongr
  have h4 : 0 ≤ D * k ^ 3 := by positivity
  nlinarith

lemma continuous_fullAmplitude : Continuous (L.fullAmplitude k e) := by
  have e1 : L.fullAmplitude k e = fun n => ∑ l ∈ Finset.range 1, L.waveOf k e l n +
      ∑' j, L.waveOf k e (j + 1) n :=
    funext fun n => ((H.summable_waveOf hk hkκ he n).sum_add_tsum_nat_add 1).symm
  rw [e1]
  exact (continuous_finsetSum _ fun l _ => L.continuous_waveOf k e l).add
    (continuous_tsum (fun j => L.continuous_waveOf k e _) (H.hasSum_terms hk hkκ).summable
      fun j n => H.norm_waveOf_le hk hkκ he j n)

/-! ## E. The Bell test on the halo -/

/-- **The Bell test on the halo with every partial wave and the whole tail**:
`S ≥ 2√2 (1 - 2ε²/(|f₀| - ε)²)` for any two directions, where `|f₀| > ε`. -/
theorem halo_chsh_ge {ε : ℝ}
    (hε : ε = 9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k))
    (hf : ε < ‖L.amplitude k‖) (n n' : Direction) :
    2 * Real.sqrt 2 * (1 - 2 * ε ^ 2 / (‖L.amplitude k‖ - ε) ^ 2) ≤
      directionCHSH (L.fullAmplitude k e) n n' := by
  subst hε
  exact chsh_ge_of_close (H.norm_sub_sWave_le hk hkκ he) hf n n'

/-- **Identical fermions**: `σ ≤ 8πε²`, with the same `ε`. -/
theorem crossSection_fermions_le : identicalCrossSection (-1) (L.fullAmplitude k e) ≤
    8 * Real.pi * (9 / 8 * (R * (k * R) ^ 2) + D * k ^ 2 * (75 / 32 / R + 680 * k)) ^ 2 :=
  crossSection_fermions_le_of_close (H.continuous_fullAmplitude hk hkκ he)
    (H.norm_sub_sWave_le hk hkκ he)

end One

/-! ## F. The scattering volume -/

/-- Each cut beyond `R` has a scattering volume: no resonance at zero energy. -/
lemma pFar_ne_zero {ρ : ℝ} (hρ : R ≤ ρ) : (L.cut ρ (H.core_lt.le.trans hρ)).pFar ≠ 0 := by
  have hc : L.core ≤ ρ := H.core_lt.le.trans hρ
  have hρ0 : 0 < ρ := H.R_pos.trans_le hρ
  have h1 := (L.tailWave 1 0 H.core_lt).grows_at H.R_pos H.tail_le H.weak le_rfl
    (H.grows' le_rfl le_rfl H.κ_pos.le) le_rfl hρ (by simp)
  obtain ⟨e1, e2⟩ := LongTail.radial_eq_cut hc 1 0 (r := ρ) ⟨hc, le_rfl⟩
  have hne := (L.cut ρ hc).regular_ne_zero_or_flux_ne_zero 4 0 hρ0 hc
  set v := (L.cut ρ hc).pWave 0 ρ with hv
  set F := (L.cut ρ hc).pFlux 0 ρ with hF
  have u1 : (L.cut ρ hc).radial 1 0 ρ = ρ ^ 2 * v := rfl
  have u2 : (L.cut ρ hc).radialSlope 1 0 ρ = ((1 : ℕ) + 1) * ρ ^ 1 * v + F / ρ ^ 2 := rfl
  rw [e1, e2, u1, u2] at h1
  intro h0
  have h2 : v + F / (3 * ρ ^ 3) = 0 := h0
  have h3 : F = -(3 * ρ ^ 3 * v) := by field_simp at h2; linarith
  rw [h3] at h1
  have h4 : (ρ ^ 2 * v) ^ 2 ≤ -(ρ ^ 2 * v) ^ 2 := by
    refine h1.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have h5 : v = 0 := by
    have h6 : (ρ ^ 2 * v) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)).resolve_left (by positivity)
  exact hne.elim (· h5) (· (show F = 0 by rw [h3, h5]; ring))

omit H in
lemma nhdsGT_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => hx.ne'

/-- The p-wave of a cut potential at low energy. -/
lemma tendsto_cut_one {ρ : ℝ} (hρ : R ≤ ρ) :
    Tendsto (fun k => (L.cut ρ (H.core_lt.le.trans hρ)).partialAmplitude 1 k / (k : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 (-(L.cut ρ (H.core_lt.le.trans hρ)).scatteringVolume : ℝ)) := by
  have hρ0 : 0 < ρ := H.R_pos.trans_le hρ
  have h := (ShortRange.tendsto_pAmplitude (S := L.cut ρ (H.core_lt.le.trans hρ)) hρ0
    (H.pFar_ne_zero hρ)).mono_left nhdsGT_le
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [ShortRange.partialAmplitude_one _ (ne_of_gt hk) hρ0]

/-- `|V(ρ') - V(ρ)| ≤ nearC 1 D/ρ`: the scattering volume converges like `1/ρ`. -/
lemma abs_volume_sub_le {ρ ρ' : ℝ} (hρ : R ≤ ρ) (h : ρ ≤ ρ') :
    |(L.cut ρ' (H.core_lt.le.trans (hρ.trans h))).scatteringVolume -
        (L.cut ρ (H.core_lt.le.trans hρ)).scatteringVolume| ≤ D * TailWave.nearC 1 / ρ := by
  have h1 := ((H.tendsto_cut_one (hρ.trans h)).sub (H.tendsto_cut_one hρ)).norm
  have h2 : Tendsto (fun k : ℝ => D * (TailWave.nearC 1 / ρ + TailWave.farC 1 * k)) (𝓝[>] 0)
      (𝓝 (D * TailWave.nearC 1 / ρ)) := by
    have hc : Continuous fun k : ℝ => D * (TailWave.nearC 1 / ρ + TailWave.farC 1 * k) := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [mul_zero, add_zero, ← mul_div_assoc] at this
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [Ioc_mem_nhdsGT H.κ_pos] with k hk
    have hk0 : 0 < k := hk.1
    have h4 := (L.tailWave 1 k H.core_lt).norm_flow_le hk0 H.R_pos (H.kR_le hk.2) H.tail_le
      H.weak le_rfl (H.grows' le_rfl hk0.le hk.2) hρ h
    rw [L.flow_eq_cut (H.core_lt.le.trans (hρ.trans h)), L.flow_eq_cut (H.core_lt.le.trans hρ)] at h4
    rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk0.le,
      div_le_iff₀ (by positivity)]
    refine h4.trans (le_of_eq ?_)
    ring)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  rwa [show ∀ a b : ℝ, |a - b| = |-a - -b| from fun a b => by rw [← abs_neg]; congr 1; ring]

/-- **A `1/r⁶` tail has a scattering volume**: those of the cut potentials converge. -/
theorem tendsto_scatteringVolume :
    Tendsto (fun ρ => (L.cut (max ρ L.core) (le_max_right _ _)).scatteringVolume) atTop
      (𝓝 L.scatteringVolume) := by
  refine tendsto_limUnder_of_le (M := D * TailWave.nearC 1) (a₀ := R) fun a b ha hab => ?_
  have h := H.abs_volume_sub_le ha hab
  have ea : max a L.core = a := max_eq_left (H.core_lt.le.trans ha)
  have eb : max b L.core = b := max_eq_left (H.core_lt.le.trans (ha.trans hab))
  simp only [ea, eb]
  exact h

lemma abs_volume_sub_lim_le {ρ : ℝ} (hρ : R ≤ ρ) :
    |L.scatteringVolume - (L.cut ρ (H.core_lt.le.trans hρ)).scatteringVolume| ≤
      D * TailWave.nearC 1 / ρ := by
  refine le_of_tendsto (H.tendsto_scatteringVolume.sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop ρ] with b hb
  have eb : max b L.core = b := max_eq_left (H.core_lt.le.trans (hρ.trans hb))
  simp only [eb]
  exact H.abs_volume_sub_le hρ hb

/-- **Wigner's threshold law of the p-wave with a `1/r⁶` tail**: `f₁/k² → -V_p`. -/
theorem tendsto_partialAmplitude_one :
    Tendsto (fun k => L.partialAmplitude 1 k / (k : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 (-L.scatteringVolume : ℝ)) := by
  have hD := H.D_nonneg
  have hn := TailWave.nearC_nonneg 1
  have hf := TailWave.farC_nonneg 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a cut so far out that it does not matter
  have h1 : Tendsto (fun ρ => D * TailWave.nearC 1 / ρ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨ρ, hρε, hρ⟩ := ((h1.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
    (eventually_ge_atTop R)).exists
  have h2 := Metric.tendsto_nhds.1 (H.tendsto_cut_one hρ) (ε / 4) (by positivity)
  have h3 : Tendsto (fun k : ℝ => D * (TailWave.farC 1 * k)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun k : ℝ => D * (TailWave.farC 1 * k) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [mul_zero, mul_zero] at this
  filter_upwards [h2, h3.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    Ioc_mem_nhdsGT H.κ_pos] with k k2 k3 hk
  have hk0 : 0 < k := hk.1
  have h4 := H.norm_partialAmplitude_sub_le hk0 hk.2 (l := 1) le_rfl hρ
  have h5 := H.abs_volume_sub_lim_le hρ
  set S := L.cut ρ (H.core_lt.le.trans hρ)
  have e1 : ‖L.partialAmplitude 1 k / (k : ℂ) ^ 2 - S.partialAmplitude 1 k / (k : ℂ) ^ 2‖ ≤
      D * TailWave.nearC 1 / ρ + D * (TailWave.farC 1 * k) := by
    rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk0.le,
      div_le_iff₀ (by positivity)]
    refine h4.trans (le_of_eq ?_)
    ring
  have e2 : ‖((-S.scatteringVolume : ℝ) : ℂ) - ((-L.scatteringVolume : ℝ) : ℂ)‖ ≤
      D * TailWave.nearC 1 / ρ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, neg_sub_neg]
    exact h5
  rw [dist_eq_norm] at k2 ⊢
  calc _ = ‖(L.partialAmplitude 1 k / (k : ℂ) ^ 2 - S.partialAmplitude 1 k / (k : ℂ) ^ 2) +
        (S.partialAmplitude 1 k / (k : ℂ) ^ 2 - ((-S.scatteringVolume : ℝ) : ℂ)) +
        (((-S.scatteringVolume : ℝ) : ℂ) - ((-L.scatteringVolume : ℝ) : ℂ))‖ := by congr 1; ring
    _ ≤ _ := norm_add₃_le
    _ < ε := by linarith

/-! ## G. Low energy, with every wave and the whole tail -/

variable {e : Space3} (he : ‖e‖ = 1)
include he

lemma eventually_close : ∀ᶠ k in 𝓝[>] (0 : ℝ), Continuous (L.fullAmplitude k e) ∧
    ∀ n, ‖L.fullAmplitude k e n - (L.amplitude k + pScattering e (L.partialAmplitude 1 k) n)‖ ≤
      (R ^ 4 / 8 + 683 * D) * k ^ 3 := by
  have hR := H.R_pos
  filter_upwards [Ioc_mem_nhdsGT H.κ_pos] with k hk
  have hk0 : 0 < k := hk.1
  refine ⟨H.continuous_fullAmplitude hk0 hk.2 he, fun n =>
    (H.norm_sub_spWave_le hk0 hk.2 he n).trans ?_⟩
  have h1 : R * (k * R) ^ 4 / 8 ≤ R ^ 4 / 8 * k ^ 3 := by
    calc R * (k * R) ^ 4 / 8 = R ^ 4 / 8 * k ^ 3 * (k * R) := by ring
      _ ≤ R ^ 4 / 8 * k ^ 3 * 1 := by gcongr; exact H.kR_le hk.2
      _ = _ := mul_one _
  linarith

/-- **Low-energy cross-sections with every partial wave and the whole tail**: `4πa²` for different
atoms, `8πa²` for identical bosons, and `24πV_p² k⁴` for identical fermions. -/
theorem tendsto_crossSection_all_waves (h0 : L.outerSin 0 ≠ 0) :
    Tendsto (fun k => totalCrossSection (L.fullAmplitude k e)) (𝓝[>] 0)
        (𝓝 (4 * Real.pi * L.scatteringLength ^ 2)) ∧
      Tendsto (fun k => identicalCrossSection 1 (L.fullAmplitude k e)) (𝓝[>] 0)
        (𝓝 (8 * Real.pi * L.scatteringLength ^ 2)) ∧
      Tendsto (fun k => identicalCrossSection (-1) (L.fullAmplitude k e) / k ^ 4) (𝓝[>] 0)
        (𝓝 (24 * Real.pi * L.scatteringVolume ^ 2)) :=
  tendsto_crossSections_of_close he ((L.tendsto_amplitude h0).mono_left nhdsWithin_le_nhds)
    H.tendsto_partialAmplitude_one (H.eventually_close he)

/-- **At low energy the halo violates the CHSH inequality as much as quantum mechanics allows**,
with every partial wave and the whole tail, for any two directions: `S → 2√2`. -/
theorem tendsto_halo_chsh (h0 : L.outerSin 0 ≠ 0) (ha : L.scatteringLength ≠ 0) (n n' : Direction) :
    Tendsto (fun k => directionCHSH (L.fullAmplitude k e) n n') (𝓝[>] 0)
      (𝓝 (2 * Real.sqrt 2)) := by
  have hF := fun n => tendsto_of_close he ((L.tendsto_amplitude h0).mono_left nhdsWithin_le_nhds)
    H.tendsto_partialAmplitude_one (H.eventually_close he) n
  exact tendsto_chsh (by exact_mod_cast neg_ne_zero.2 ha) (hF n) (hF n')

end SixTail

end PhyslibColdAtoms.Scattering
