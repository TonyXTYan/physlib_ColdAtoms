/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.BoseGas.CriticalTemperature
import PhyslibColdAtoms.BoseGas.SaturatedNumber

/-!
# The critical temperature of a finite number of atoms

## Overview

`criticalTemp` is the critical temperature for very many atoms. A gas with finitely many atoms has
no sharp transition, so its critical temperature needs a definition. Here `finiteCriticalTemp N` is
**the temperature at which the excited levels can hold exactly `N` atoms**: the sum over excited
levels of the Bose occupation at `μ = E₀` equals `N`. Below it at least `N - N_sat(Θ) > 0` atoms
must sit in the lowest level (`condensed_ge`, `lt_finiteCriticalTemp_iff`), and at it the condensed
fraction still tends to zero for many atoms (`tendsto_condensedFraction_finite`).

## Key results

* `existsUnique_saturated` : this temperature exists and is unique, for every `N > 0` and `d ≥ 2`.
* `tendsto_shift` : in a fixed trap in `d ≥ 3` dimensions
  `k_B T_c^∞(N) - k_B T_c(N) → ζ(d-1)/(2 d ζ(d)) · ∑ ħωᵢ`: the shift tends to a fixed energy.
* `tendsto_relative_shift` : `N^{1/d} (1 - T_c/T_c^∞) → ζ(d-1)/(2 ζ(d)^{1-1/d}) · ω_mean/ω_geom`,
  with the arithmetic and the geometric mean of the trap frequencies.
* `finiteCriticalTemp_lt`, `shift_three_error` : in space, once `∑ ħωᵢ ≤ (4/5) k_B T_c^∞`, the
  finite cloud has the lower critical temperature, and the leading shift is correct up to
  `(∑ ħωᵢ)²/(2 k_B T_c^∞) · (1 + log(1 + k_B T_c^∞/ħω_min)/4)`.
* `shift_coefficient_three` : the number `ζ(2)/(2 ζ(3)^{2/3})` lies between `0.726` and `0.729`.

No interactions, and no density of states: everything starts from the sum over levels.
-/

namespace PhyslibColdAtoms

open Filter Topology Finset Constants

variable {d : ℕ}

/-- Closer levels hold more atoms at saturation. -/
theorem excited_one_lt (hd : 2 ≤ d) {x y : Fin d → ℝ} (hx : ∀ i, 0 < x i) (hxy : ∀ i, x i < y i) :
    excited y 1 < excited x 1 := by
  have hy : ∀ i, 0 < y i := fun i => (hx i).trans (hxy i)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have h : ∀ k : ℕ, (1 : ℝ) ^ (k + 1) * (boltz y (k + 1) - 1) < 1 ^ (k + 1) * (boltz x (k + 1) - 1) :=
    fun k => by
      have hk : (0 : ℝ) < k + 1 := by positivity
      rw [one_pow, one_mul, one_mul, boltz_eq_prod hx hk, boltz_eq_prod hy hk]
      refine sub_lt_sub_right (prod_lt_prod₀ (fun i _ => ?_) (fun i _ => ?_) ?_) 1
      · linarith [bose_pos (mul_pos hk (hy i))]
      · have := bose_lt_bose (mul_pos hk (hx i)) (mul_lt_mul_of_pos_left (hxy i) hk)
        linarith
      · obtain ⟨i⟩ := this
        have := bose_lt_bose (mul_pos hk (hx i)) (mul_lt_mul_of_pos_left (hxy i) hk)
        exact ⟨i, mem_univ i, by linarith⟩
  rw [excited_eq_series hd hx zero_le_one le_rfl, excited_eq_series hd hy zero_le_one le_rfl]
  exact Summable.tsum_lt_tsum (i := 0) (fun k => (h k).le) (h 0)
    (summable_series hd hy zero_le_one le_rfl) (summable_series hd hx zero_le_one le_rfl)

/-- A crude bound on the saturated number, good enough for `T → 0`. -/
theorem excited_one_le (hd : 2 ≤ d) {x : Fin d → ℝ} {c : ℝ} (hc : 0 < c) (hcx : ∀ i, c ≤ x i) :
    excited x 1 ≤ boundConst d * zetaSum d / c ^ d := by
  have hx : ∀ i, 0 < x i := fun i => hc.trans_le (hcx i)
  have h := (summable_series hd hx zero_le_one le_rfl).tsum_le_tsum (fun k : ℕ => ?_)
    ((summable_zeta hd).mul_left (boundConst d / c ^ d))
  · rw [tsum_mul_left, ← zetaSum, ← series, ← excited_eq_series hd hx zero_le_one le_rfl] at h
    exact h.trans_eq (by ring)
  · have hk : (0 : ℝ) < k + 1 := by positivity
    rw [one_pow, one_mul]
    refine (boltz_sub_one_le hc hcx hk).trans_eq ?_
    rw [mul_pow]
    field_simp

namespace HarmonicTrap

variable (T : HarmonicTrap d) (kB : BoltzmannConstant)

/-! ## A. The definition -/

/-- The largest number of atoms that the excited levels hold at temperature `Θ`. -/
noncomputable def saturated (Θ : ℝ) : ℝ := excited (T.spacing kB Θ) 1

theorem prod_quantum_pos : 0 < ∏ i, T.quantum i := prod_pos fun i _ => T.quantum_pos i

theorem prod_spacing (Θ : ℝ) : ∏ i, T.spacing kB Θ i = (∏ i, T.quantum i) / (kB.val * Θ) ^ d := by
  simp [spacing, prod_div_distrib]

theorem sum_spacing (Θ : ℝ) : ∑ i, T.spacing kB Θ i = (∑ i, T.quantum i) / (kB.val * Θ) := by
  simp only [spacing, sum_div]

theorem saturated_strictMonoOn (hd : 2 ≤ d) : StrictMonoOn (T.saturated kB) (Set.Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  exact excited_one_lt hd (T.spacing_pos kB hb) fun i =>
    div_lt_div_of_pos_left (T.quantum_pos i) (mul_pos kB.pos ha) (mul_lt_mul_of_pos_left hab kB.pos)

theorem continuousOn_saturated (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (T.saturated kB) (Set.Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · rw [Set.Icc_eq_empty (not_le.2 hab)]; exact continuousOn_empty _
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨c, hc, hcx⟩ := exists_lower_bound (T.spacing_pos kB hb)
  have hpos : ∀ Θ ∈ Set.Icc a b, 0 < Θ := fun Θ h => ha.trans_le h.1
  have hle : ∀ Θ ∈ Set.Icc a b, ∀ i, c ≤ T.spacing kB Θ i := fun Θ h i =>
    (hcx i).trans (div_le_div_of_nonneg_left (T.quantum_pos i).le (mul_pos kB.pos (hpos Θ h))
      (mul_le_mul_of_nonneg_left h.2 kB.pos.le))
  have h : ContinuousOn (fun Θ => ∑' k : ℕ, (boltz (T.spacing kB Θ) (k + 1) - 1)) (Set.Icc a b) := by
    refine continuousOn_tsum (fun k => ?_) ((summable_zeta hd).mul_left (boundConst d / c ^ d))
      fun k Θ hΘ => ?_
    · have hf : ∀ i, ContinuousOn
          (fun Θ => (1 - Real.exp (-(((k : ℝ) + 1) * T.spacing kB Θ i)))⁻¹) (Set.Icc a b) := by
        intro i
        have hk : ContinuousOn (fun Θ => T.spacing kB Θ i) (Set.Icc a b) :=
          continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            fun Θ hΘ => (mul_pos kB.pos (hpos Θ hΘ)).ne'
        refine ContinuousOn.inv₀ (continuousOn_const.sub
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hk).neg)) fun Θ hΘ => ?_
        have h1 : 0 < ((k : ℝ) + 1) * T.spacing kB Θ i :=
          mul_pos (by positivity) (T.spacing_pos kB (hpos Θ hΘ) i)
        exact (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))).ne'
      have hp := continuousOn_finsetProd (univ : Finset (Fin d)) fun i _ => hf i
      simp only [boltz]
      exact hp.sub continuousOn_const
    · have hk : (0 : ℝ) < k + 1 := by positivity
      rw [Real.norm_of_nonneg (one_le_boltz (T.spacing_pos kB (hpos Θ hΘ)) hk)]
      refine (boltz_sub_one_le hc (hle Θ hΘ) hk).trans_eq ?_
      rw [mul_pow]
      field_simp
  refine h.congr fun Θ hΘ => ?_
  rw [saturated, excited_eq_series hd (T.spacing_pos kB (hpos Θ hΘ)) zero_le_one le_rfl, series]
  exact tsum_congr fun k => by rw [one_pow, one_mul]

theorem tendsto_saturated_atTop (hd : 2 ≤ d) : Tendsto (T.saturated kB) atTop atTop := by
  have h1 : Tendsto (fun Θ : ℝ => (kB.val * Θ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp (tendsto_id.const_mul_atTop kB.pos)
  have h2 := (T.tendsto_saturated kB hd).pos_mul_atTop
    (div_pos (zetaSum_pos hd) T.prod_quantum_pos) h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Θ hΘ
  have : 0 < (kB.val * Θ) ^ d := pow_pos (mul_pos kB.pos hΘ) d
  rw [saturated]
  field_simp

/-- **The definition makes sense**: for every `N > 0` there is one temperature at which the excited
levels hold exactly `N` atoms when they are full. -/
theorem existsUnique_saturated (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) :
    ∃! Θ, 0 < Θ ∧ T.saturated kB Θ = N := by
  obtain ⟨c, hc, hcq⟩ := exists_lower_bound T.quantum_pos
  have hsmall : ∃ a, 0 < a ∧ T.saturated kB a < N := by
    have hcont : ContinuousAt
        (fun Θ : ℝ => boundConst d * zetaSum d * ((kB.val * Θ) ^ d / c ^ d)) 0 := by fun_prop
    have h0 := hcont.tendsto
    simp only [mul_zero, zero_pow (show d ≠ 0 by omega), zero_div] at h0
    obtain ⟨a, ha, ha0⟩ := (((h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually_lt_const
      hN).and self_mem_nhdsWithin).exists
    have ha0' : 0 < a := ha0
    refine ⟨a, ha0', lt_of_le_of_lt ?_ ha⟩
    have hka : 0 < kB.val * a := mul_pos kB.pos ha0'
    refine (excited_one_le hd (div_pos hc hka) fun i =>
      div_le_div_of_nonneg_right (hcq i) hka.le).trans_eq ?_
    rw [div_pow]
    field_simp
  obtain ⟨a, ha, haN⟩ := hsmall
  obtain ⟨b, hbN, hab⟩ :=
    (((T.tendsto_saturated_atTop kB hd).eventually_ge_atTop N).and (eventually_ge_atTop a)).exists
  obtain ⟨Θ, hΘ, hΘN⟩ := intermediate_value_Icc hab (T.continuousOn_saturated kB hd ha)
    ⟨haN.le, hbN⟩
  refine ⟨Θ, ⟨ha.trans_le hΘ.1, hΘN⟩, ?_⟩
  rintro Θ' ⟨h1, h2⟩
  exact (T.saturated_strictMonoOn kB hd).injOn h1 (ha.trans_le hΘ.1) (h2.trans hΘN.symm)

open Classical in
/-- **Critical temperature of `N` atoms**: the temperature at which the excited levels, when full,
hold exactly `N` atoms (and `0` if there is none, which does not happen for `N > 0`, `d ≥ 2`). -/
noncomputable def finiteCriticalTemp (N : ℝ) : ℝ :=
  if h : ∃ Θ, 0 < Θ ∧ T.saturated kB Θ = N then h.choose else 0

theorem finiteCriticalTemp_spec (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) :
    0 < T.finiteCriticalTemp kB N ∧ T.saturated kB (T.finiteCriticalTemp kB N) = N := by
  have h := (T.existsUnique_saturated kB hd hN).exists
  rw [finiteCriticalTemp, dite_eq_left h]
  exact h.choose_spec

/-- Below the critical temperature, and only there, the excited levels cannot hold all atoms. -/
theorem lt_finiteCriticalTemp_iff (hd : 2 ≤ d) {N Θ : ℝ} (hN : 0 < N) (hΘ : 0 < Θ) :
    Θ < T.finiteCriticalTemp kB N ↔ T.saturated kB Θ < N := by
  obtain ⟨h0, h1⟩ := T.finiteCriticalTemp_spec kB hd hN
  have h := (T.saturated_strictMonoOn kB hd).lt_iff_lt (a := Θ) (b := T.finiteCriticalTemp kB N) hΘ h0
  rw [h1] at h
  exact h.symm

/-- The lowest level holds at least the atoms that do not fit into the excited levels. -/
theorem condensed_ge (hd : 2 ≤ d) {N Θ : ℝ} (hN : 0 < N) (hΘ : 0 < Θ) :
    N - T.saturated kB Θ ≤
      fugacity (T.spacing kB Θ) N / (1 - fugacity (T.spacing kB Θ) N) := by
  have hx := T.spacing_pos kB hΘ
  obtain ⟨⟨h0, h1⟩, h2⟩ := fugacity_spec hd hx hN
  have h3 := excited_le_saturated hd hx h0.le h1.le
  rw [total] at h2
  rw [saturated]
  linarith

/-! ## B. Many atoms -/

theorem tendsto_finiteCriticalTemp (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => T.finiteCriticalTemp kB N) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : 0 < max b 1 := lt_max_of_lt_right one_pos
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (T.saturated kB (max b 1))] with N hN h
  exact (le_max_left _ _).trans
    ((T.lt_finiteCriticalTemp_iff kB hd (Nat.cast_pos.2 hN) hb).2 h).le

private theorem tendsto_energy (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => kB.val * T.finiteCriticalTemp kB N) atTop atTop :=
  (T.tendsto_finiteCriticalTemp kB hd).const_mul_atTop kB.pos

/-- The ratio of the two critical temperatures tends to one. -/
theorem tendsto_criticalTemp_ratio (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => T.criticalTemp kB N / T.finiteCriticalTemp kB N) atTop (𝓝 1) := by
  have hζ := zetaSum_pos hd
  have hQ := T.prod_quantum_pos
  have h1 := ((T.tendsto_saturated kB hd).comp (T.tendsto_finiteCriticalTemp kB hd)).mul_const
    ((∏ i, T.quantum i) / zetaSum d)
  have e : zetaSum d / (∏ i, T.quantum i) * ((∏ i, T.quantum i) / zetaSum d) = 1 := by field_simp
  rw [e] at h1
  have h2 := h1.rpow_const (p := (d : ℝ)⁻¹) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨p, hs⟩ := T.finiteCriticalTemp_spec kB hd hN'
  have p0 := T.criticalTemp_pos kB hd hN'
  have hc := T.criticalTemp_pow kB hd hN'.le
  have hk := kB.pos
  rw [saturated] at hs
  simp only [Function.comp]
  rw [hs]
  have e2 : (N : ℝ) / (kB.val * T.finiteCriticalTemp kB N) ^ d *
      ((∏ i, T.quantum i) / zetaSum d) =
      (T.criticalTemp kB N / T.finiteCriticalTemp kB N) ^ d := by
    rw [div_mul_div_comm, ← hc, mul_pow, mul_pow, div_pow]
    field_simp
  rw [e2, Real.pow_rpow_inv_natCast (by positivity) (by omega)]

/-- At this critical temperature the condensed fraction tends to zero: the definition agrees with
the sharp transition of a very large cloud. -/
theorem tendsto_condensedFraction_finite (hd : 2 ≤ d) :
    Tendsto (fun N : ℕ => T.condensedFraction kB N (T.finiteCriticalTemp kB N)) atTop (𝓝 0) := by
  have hζ := zetaSum_pos hd
  have hQ := T.prod_quantum_pos
  let s : ℕ → ℝ := fun N => 1 / (kB.val * T.finiteCriticalTemp kB N)
  have hsp : ∀ N : ℕ, T.spacing kB (T.finiteCriticalTemp kB N) = fun j => s N * T.quantum j := by
    intro N; ext j; simp only [spacing, s]; ring
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    refine (tendsto_inv_atTop_nhdsGT_zero.comp (T.tendsto_energy kB hd)).congr fun N => ?_
    simp only [Function.comp, s, one_div]
  have hspec : ∀ᶠ N : ℕ in atTop,
      (0 < fugacity (fun j => s N * T.quantum j) N ∧ fugacity (fun j => s N * T.quantum j) N < 1) ∧
        total (fun j => s N * T.quantum j) (fugacity (fun j => s N * T.quantum j) N) = N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h := fugacity_spec hd (T.spacing_pos kB (T.finiteCriticalTemp_spec kB hd hN').1) hN'
    rwa [hsp] at h
  have hν : Tendsto (fun N : ℕ => (N : ℝ) * s N ^ d) atTop (𝓝 (zetaSum d / ∏ i, T.quantum i)) := by
    refine ((T.tendsto_saturated kB hd).comp (T.tendsto_finiteCriticalTemp kB hd)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h := (T.finiteCriticalTemp_spec kB hd (Nat.cast_pos.2 hN)).2
    rw [saturated] at h
    simp only [Function.comp, s]
    rw [h, div_pow, one_pow, mul_one_div]
  have h := tendsto_condensed_fraction hd T.quantum_pos (by positivity) hs
    (hspec.mono fun _ h => h.1) (hspec.mono fun _ h => h.2) hν
  have e : max 0 (1 - zetaSum d / (zetaSum d / (∏ i, T.quantum i) * ∏ i, T.quantum i)) = 0 := by
    rw [div_mul_cancel₀ _ hQ.ne', div_self hζ.ne', sub_self, max_self]
  rw [e] at h
  refine h.congr fun N => ?_
  rw [condensedFraction, hsp]

/-- Second term of the saturated number, in terms of the temperature. -/
theorem tendsto_saturated_second (hd : 3 ≤ d) :
    Tendsto (fun Θ : ℝ => (T.saturated kB Θ - zetaSum d * (kB.val * Θ) ^ d / ∏ i, T.quantum i) /
        (kB.val * Θ) ^ (d - 1)) atTop
      (𝓝 (zetaSum (d - 1) * (∑ i, T.quantum i) / (2 * ∏ i, T.quantum i))) := by
  have hs : Tendsto (fun Θ : ℝ => 1 / (kB.val * Θ)) atTop (𝓝[>] 0) := by
    have h1 : Tendsto (fun Θ : ℝ => kB.val * Θ) atTop atTop := tendsto_id.const_mul_atTop kB.pos
    refine (tendsto_inv_atTop_nhdsGT_zero.comp h1).congr fun Θ => ?_
    simp only [Function.comp, one_div]
  refine ((tendsto_excited_second hd T.quantum_pos).comp hs).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Θ hΘ
  have hk : 0 < kB.val * Θ := mul_pos kB.pos hΘ
  have e : (fun j => 1 / (kB.val * Θ) * T.quantum j) = T.spacing kB Θ := by
    ext j; simp only [spacing]; ring
  simp only [Function.comp]
  rw [e, show univ.prod (T.spacing kB Θ) = _ from T.prod_spacing kB Θ, saturated, div_pow, one_pow, one_div_mul_eq_div]
  congr 1
  rw [div_div_eq_mul_div]

/-- **Shift of the critical temperature**, `d ≥ 3`. In a fixed trap the critical temperature of `N`
atoms lies below the large-cloud formula by an energy that tends to a constant,
`ζ(d-1)/(2 d ζ(d)) · ∑ ħωᵢ`. -/
theorem tendsto_shift (hd : 3 ≤ d) :
    Tendsto (fun N : ℕ => kB.val * T.criticalTemp kB N - kB.val * T.finiteCriticalTemp kB N) atTop
      (𝓝 (zetaSum (d - 1) / (2 * d * zetaSum d) * ∑ i, T.quantum i)) := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hζ := zetaSum_pos hd2
  have hQ := T.prod_quantum_pos
  have h1 := ((T.tendsto_saturated_second kB hd).comp
    (T.tendsto_finiteCriticalTemp kB hd2)).mul_const ((∏ i, T.quantum i) / zetaSum d)
  have h2 : Tendsto (fun N : ℕ => ∑ i ∈ range d,
      (T.criticalTemp kB N / T.finiteCriticalTemp kB N) ^ i) atTop (𝓝 d) := by
    have h := tendsto_finsetSum (range d) fun i _ => (T.tendsto_criticalTemp_ratio kB hd2).pow i
    simpa using h
  have h := h1.div h2 hd0.ne'
  have e : zetaSum (d - 1) * (∑ i, T.quantum i) / (2 * ∏ i, T.quantum i) *
      ((∏ i, T.quantum i) / zetaSum d) / d =
      zetaSum (d - 1) / (2 * d * zetaSum d) * ∑ i, T.quantum i := by field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨p, hs⟩ := T.finiteCriticalTemp_spec kB hd2 hN'
  have p0 := T.criticalTemp_pos kB hd2 hN'
  have hc := T.criticalTemp_pow kB hd2 hN'.le
  have hk := kB.pos
  simp only [Pi.div_apply, Function.comp]
  rw [hs]
  have hG : 0 < ∑ i ∈ range d, (T.criticalTemp kB N / T.finiteCriticalTemp kB N) ^ i :=
    sum_pos (fun i _ => by positivity) ⟨0, mem_range.2 (by omega)⟩
  rw [div_eq_iff hG.ne']
  have hg := geom_sum_mul (T.criticalTemp kB N / T.finiteCriticalTemp kB N) d
  set G := ∑ i ∈ range d, (T.criticalTemp kB N / T.finiteCriticalTemp kB N) ^ i
  set t := kB.val * T.finiteCriticalTemp kB N with ht
  set t₀ := kB.val * T.criticalTemp kB N with ht₀
  have ht0 : 0 < t := mul_pos hk p
  have er : T.criticalTemp kB N / T.finiteCriticalTemp kB N = t₀ / t := by
    rw [ht, ht₀, mul_div_mul_left _ _ hk.ne']
  rw [er] at hg
  have htd : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ]; congr 1; omega
  have e1 : ((N : ℝ) - zetaSum d * t ^ d / ∏ i, T.quantum i) / t ^ (d - 1) *
      ((∏ i, T.quantum i) / zetaSum d) = (t₀ ^ d - t ^ d) / t ^ (d - 1) := by
    have : (N : ℝ) = zetaSum d * t₀ ^ d / ∏ i, T.quantum i := by
      rw [hc]; field_simp
    rw [this]
    field_simp
  have e2 : (t₀ ^ d - t ^ d) / t ^ (d - 1) = t * ((t₀ / t) ^ d - 1) := by
    rw [div_pow, htd]
    field_simp
  rw [e1, e2, ← hg]
  field_simp

/-- `k_B T_c^∞ = N^{1/d} · ħ (∏ ωᵢ)^{1/d} / ζ(d)^{1/d}`. -/
theorem criticalTemp_eq_mul (hd : 2 ≤ d) {N : ℝ} (hN : 0 ≤ N) :
    kB.val * T.criticalTemp kB N =
      N ^ ((d : ℝ)⁻¹) * (ℏ * (∏ i, T.ω i) ^ ((d : ℝ)⁻¹) / zetaSum d ^ ((d : ℝ)⁻¹)) := by
  have hk := kB.val_ne_zero
  have h1 := T.prod_ω_pos
  have h2 := zetaSum_pos hd
  rw [criticalTemp, Real.div_rpow (by positivity) h2.le, Real.mul_rpow hN h1.le]
  field_simp

/-- **Relative shift**, `d ≥ 3`:
`1 - T_c/T_c^∞ ≈ ζ(d-1)/(2 ζ(d)^{1-1/d}) · (ω_mean/ω_geom) · N^{-1/d}`, where `ω_mean = ∑ ωᵢ / d` and
`ω_geom = (∏ ωᵢ)^{1/d}`. -/
theorem tendsto_relative_shift (hd : 3 ≤ d) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ ((d : ℝ)⁻¹) *
        (1 - T.finiteCriticalTemp kB N / T.criticalTemp kB N)) atTop
      (𝓝 (zetaSum (d - 1) / (2 * zetaSum d ^ (1 - (d : ℝ)⁻¹)) *
        ((∑ i, T.ω i) / d / (∏ i, T.ω i) ^ ((d : ℝ)⁻¹)))) := by
  have hd2 : 2 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hζ := zetaSum_pos hd2
  have hP := T.prod_ω_pos
  have hħ : (0 : ℝ) < ℏ := ℏ_pos
  have hg : 0 < (∏ i, T.ω i) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hP _
  have hz : 0 < zetaSum d ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hζ _
  have h := (T.tendsto_shift kB hd).div_const
    (ℏ * (∏ i, T.ω i) ^ ((d : ℝ)⁻¹) / zetaSum d ^ ((d : ℝ)⁻¹))
  have e : zetaSum (d - 1) / (2 * d * zetaSum d) * (∑ i, T.quantum i) /
      (ℏ * (∏ i, T.ω i) ^ ((d : ℝ)⁻¹) / zetaSum d ^ ((d : ℝ)⁻¹)) =
      zetaSum (d - 1) / (2 * zetaSum d ^ (1 - (d : ℝ)⁻¹)) *
        ((∑ i, T.ω i) / d / (∏ i, T.ω i) ^ ((d : ℝ)⁻¹)) := by
    rw [Real.rpow_sub hζ, Real.rpow_one]
    simp only [quantum, ← mul_sum]
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have p0 := T.criticalTemp_pos kB hd2 hN'
  have hk := kB.pos
  have hr : 0 < (N : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_pos_of_pos hN' _
  have hc := T.criticalTemp_eq_mul kB hd2 hN'.le
  set g := ℏ * (∏ i, T.ω i) ^ ((d : ℝ)⁻¹) / zetaSum d ^ ((d : ℝ)⁻¹)
  have hg0 : 0 < g := by positivity
  rw [div_eq_iff hg0.ne']
  have e3 : (N : ℝ) ^ ((d : ℝ)⁻¹) * (1 - T.finiteCriticalTemp kB N / T.criticalTemp kB N) * g =
      (N : ℝ) ^ ((d : ℝ)⁻¹) * g * (1 - T.finiteCriticalTemp kB N / T.criticalTemp kB N) := by ring
  rw [e3, ← hc]
  field_simp

/-! ## C. Three dimensions, with an error bound -/

/-- The saturated number in space from below, for every temperature. -/
theorem saturated_three_ge (T : HarmonicTrap 3) {Θ : ℝ} (hΘ : 0 < Θ) :
    (zetaSum 3 * (kB.val * Θ) ^ 3 + zetaSum 2 * (∑ i, T.quantum i) * (kB.val * Θ) ^ 2 / 2 -
      (∑ i, T.quantum i) ^ 2 * (kB.val * Θ)) / ∏ i, T.quantum i ≤ T.saturated kB Θ := by
  have h := excited_three_ge (T.spacing_pos kB hΘ)
  have hk : 0 < kB.val * Θ := mul_pos kB.pos hΘ
  have hQ := T.prod_quantum_pos
  rw [prod_spacing, sum_spacing] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

/-- The saturated number in space from above, for every temperature. -/
theorem saturated_three_le (T : HarmonicTrap 3) {Θ ε : ℝ} (hΘ : 0 < Θ) (hε : 0 < ε)
    (hεq : ∀ i, ε ≤ T.quantum i) :
    T.saturated kB Θ ≤
      (zetaSum 3 * (kB.val * Θ) ^ 3 + zetaSum 2 * (∑ i, T.quantum i) * (kB.val * Θ) ^ 2 / 2 +
        (∑ i, T.quantum i) ^ 2 * (kB.val * Θ) * (3 / 4 + Real.log (1 + kB.val * Θ / ε) / 4)) /
        ∏ i, T.quantum i := by
  have hk : 0 < kB.val * Θ := mul_pos kB.pos hΘ
  have h := excited_three_le (x := T.spacing kB Θ) (div_pos hε hk)
    fun i => div_le_div_of_nonneg_right (hεq i) hk.le
  have hQ := T.prod_quantum_pos
  rw [prod_spacing, sum_spacing, one_div_div] at h
  refine h.trans_eq ?_
  field_simp

private theorem zetaSum_two_bounds : 1.6448 < zetaSum 2 ∧ zetaSum 2 < 1.6451 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  rw [zetaSum_two]
  constructor <;> nlinarith

/-- **A finite cloud condenses at a lower temperature** than the large-cloud formula says, once
`k_B T_c^∞ ≥ (5/4) ∑ ħωᵢ`. In a round trap 64 atoms are enough. -/
theorem finiteCriticalTemp_lt (T : HarmonicTrap 3) {N : ℝ} (hN : 0 < N)
    (hA : ∑ i, T.quantum i ≤ 4 / 5 * (kB.val * T.criticalTemp kB N)) :
    T.finiteCriticalTemp kB N < T.criticalTemp kB N := by
  have hd : 2 ≤ 3 := by norm_num
  have hQ := T.prod_quantum_pos
  have p0 := T.criticalTemp_pos kB hd hN
  have hk : 0 < kB.val * T.criticalTemp kB N := mul_pos kB.pos p0
  have hc := T.criticalTemp_pow kB hd hN.le
  have hA0 : 0 < ∑ i, T.quantum i := sum_pos (fun i _ => T.quantum_pos i) univ_nonempty
  have hz := zetaSum_two_bounds.1
  have h : N < T.saturated kB (T.criticalTemp kB N) := by
    refine lt_of_lt_of_le ?_ (T.saturated_three_ge kB p0)
    rw [lt_div_iff₀ hQ, ← hc]
    set A := ∑ i, T.quantum i
    set t := kB.val * T.criticalTemp kB N
    have h1 : 0 < A * t * (zetaSum 2 * t / 2 - A) := by
      refine mul_pos (mul_pos hA0 hk) ?_
      nlinarith
    nlinarith
  by_contra hcon
  rcases (not_lt.1 hcon).lt_or_eq with h2 | h2
  · exact absurd ((T.lt_finiteCriticalTemp_iff kB hd hN p0).1 h2) (not_lt.2 h.le)
  · have h3 := (T.finiteCriticalTemp_spec kB hd hN).2
    rw [← h2] at h3
    exact h.ne' h3

/-- The algebra behind `shift_three_error`. -/
private theorem shift_algebra {z₃ z₂ A t t₀ L : ℝ} (hz3 : 1.2 ≤ z₃) (hz2 : 1.6 ≤ z₂)
    (hz2' : z₂ ≤ 1.66) (hA : 0 < A) (ht : 0 < t) (htt : t < t₀) (hAt : A ≤ 4 / 5 * t₀) (hL : 1 ≤ L)
    (h1 : z₃ * t ^ 3 + z₂ * A * t ^ 2 / 2 - A ^ 2 * t ≤ z₃ * t₀ ^ 3)
    (h2 : z₃ * t₀ ^ 3 ≤ z₃ * t ^ 3 + z₂ * A * t ^ 2 / 2 + A ^ 2 * t * L) :
    |t₀ - t - z₂ * A / (6 * z₃)| ≤ A ^ 2 / (2 * t₀) * L := by
  have ht0 : 0 < t₀ := ht.trans htt
  have hz : 0 < z₃ := by linarith
  set D := t₀ - t with hD
  have hD0 : 0 < D := sub_pos.2 htt
  set q := t₀ ^ 2 + t₀ * t + t ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hcube : z₃ * D * q = z₃ * t₀ ^ 3 - z₃ * t ^ 3 := by rw [hD, hq]; ring
  have a1 : t ^ 2 ≤ q / 3 := by rw [hq]; nlinarith
  have a2 : t ≤ q / (3 * t₀) := by
    rw [le_div_iff₀ (by positivity), hq]; nlinarith [sq_nonneg (t₀ - t)]
  have a3 : t₀ + 2 * t ≤ 4 * q / (3 * t₀) := by
    rw [le_div_iff₀ (by positivity), hq]; nlinarith [sq_nonneg (t₀ - 2 * t)]
  -- the shift from above
  have up : z₃ * D ≤ z₂ * A / 6 + A ^ 2 * L / (3 * t₀) := by
    refine le_of_mul_le_mul_right ?_ hq0
    have b1 : z₂ * A / 2 * t ^ 2 ≤ z₂ * A / 2 * (q / 3) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have b2 : A ^ 2 * L * t ≤ A ^ 2 * L * (q / (3 * t₀)) :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have e : (z₂ * A / 6 + A ^ 2 * L / (3 * t₀)) * q =
        z₂ * A / 2 * (q / 3) + A ^ 2 * L * (q / (3 * t₀)) := by ring
    rw [e, hcube]
    linarith
  -- a crude bound on the shift
  have hu : A / t₀ ≤ 4 / 5 := (div_le_iff₀ ht0).2 hAt
  have crude : D ≤ A * L / 2 := by
    have c1 : A ^ 2 * L / (3 * t₀) = A * L * (A / t₀) / 3 := by field_simp
    have c2 : A * L * (A / t₀) ≤ A * L * (4 / 5) := mul_le_mul_of_nonneg_left hu (by positivity)
    have c3 : A ≤ A * L := le_mul_of_one_le_right hA.le hL
    have c4 : z₂ * A ≤ 1.66 * A := mul_le_mul_of_nonneg_right hz2' hA.le
    have c5 : 1.2 * D ≤ z₃ * D := mul_le_mul_of_nonneg_right hz3 hD0.le
    rw [c1] at up
    linarith
  -- the shift from below
  have low : z₂ * A / 6 - z₃ * D ≤ 2 / 9 * z₂ * A * D / t₀ + A ^ 2 / (3 * t₀) := by
    refine le_of_mul_le_mul_right ?_ hq0
    have b1 : z₂ * A / 6 * D * (t₀ + 2 * t) ≤ z₂ * A / 6 * D * (4 * q / (3 * t₀)) :=
      mul_le_mul_of_nonneg_left a3 (by positivity)
    have b2 : A ^ 2 * t ≤ A ^ 2 * (q / (3 * t₀)) := mul_le_mul_of_nonneg_left a2 (by positivity)
    have e1 : z₂ * A / 6 * q - z₂ * A / 2 * t ^ 2 = z₂ * A / 6 * D * (t₀ + 2 * t) := by
      rw [hq, hD]; ring
    have e2 : (2 / 9 * z₂ * A * D / t₀ + A ^ 2 / (3 * t₀)) * q =
        z₂ * A / 6 * D * (4 * q / (3 * t₀)) + A ^ 2 * (q / (3 * t₀)) := by field_simp; ring
    have e3 : (z₂ * A / 6 - z₃ * D) * q = z₂ * A / 6 * q - z₃ * D * q := by ring
    rw [e2, e3, hcube]
    linarith
  have hW : 0 ≤ A ^ 2 / t₀ * L := by positivity
  have hW1 : A ^ 2 / t₀ ≤ A ^ 2 / t₀ * L := le_mul_of_one_le_right (by positivity) hL
  have eR : A ^ 2 / (2 * t₀) * L = A ^ 2 / t₀ * L / 2 := by field_simp
  have eS : z₂ * A / (6 * z₃) = z₂ * A / 6 / z₃ := by field_simp
  have scale : ∀ {y : ℝ}, 0 ≤ y → 1.2 * y ≤ z₃ * y := fun h => mul_le_mul_of_nonneg_right hz3 h
  have hsc := scale hW
  rw [eR, eS, abs_le]
  constructor
  · have c1 : 2 / 9 * z₂ * A * D / t₀ ≤ 2 / 9 * 1.66 * (A ^ 2 / t₀ * L / 2) := by
      have d1 : z₂ * D ≤ 1.66 * (A * L / 2) :=
        mul_le_mul hz2' crude hD0.le (by norm_num)
      have e : 2 / 9 * z₂ * A * D / t₀ = 2 / 9 * (A / t₀) * (z₂ * D) := by ring
      have e' : 2 / 9 * 1.66 * (A ^ 2 / t₀ * L / 2) = 2 / 9 * (A / t₀) * (1.66 * (A * L / 2)) := by
        ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left d1 (by positivity)
    have c2 : A ^ 2 / (3 * t₀) = A ^ 2 / t₀ / 3 := by field_simp
    have c3 : z₂ * A / 6 / z₃ - D ≤ A ^ 2 / t₀ * L / 2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hz]
      rw [c2] at low
      linarith
    linarith
  · have c2 : A ^ 2 * L / (3 * t₀) = A ^ 2 / t₀ * L / 3 := by field_simp
    have c3 : D ≤ (A ^ 2 / t₀ * L / 2) + z₂ * A / 6 / z₃ := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hz]
      rw [c2] at up
      linarith
    linarith

/-- **The leading shift with an error bound**, in space, for finite `N`. Write `A = ∑ ħωᵢ` and
`t₀ = k_B T_c^∞`. Once `A ≤ (4/5) t₀`,
`k_B T_c(N) = t₀ - ζ(2)/(6 ζ(3)) A` up to `A²/(2t₀) · (1 + log(1 + t₀/ε)/4)`, where `ε` is the
smallest `ħωᵢ`. -/
theorem shift_three_error (T : HarmonicTrap 3) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε)
    (hεq : ∀ i, ε ≤ T.quantum i)
    (hA : ∑ i, T.quantum i ≤ 4 / 5 * (kB.val * T.criticalTemp kB N)) :
    |kB.val * T.criticalTemp kB N - kB.val * T.finiteCriticalTemp kB N -
        zetaSum 2 * (∑ i, T.quantum i) / (6 * zetaSum 3)| ≤
      (∑ i, T.quantum i) ^ 2 / (2 * (kB.val * T.criticalTemp kB N)) *
        (1 + Real.log (1 + kB.val * T.criticalTemp kB N / ε) / 4) := by
  have hd : 2 ≤ 3 := by norm_num
  have hQ := T.prod_quantum_pos
  obtain ⟨p, hs⟩ := T.finiteCriticalTemp_spec kB hd hN
  have p0 := T.criticalTemp_pos kB hd hN
  have hk := kB.pos
  have hc := T.criticalTemp_pow kB hd hN.le
  have hA0 : 0 < ∑ i, T.quantum i := sum_pos (fun i _ => T.quantum_pos i) univ_nonempty
  have hlt := mul_lt_mul_of_pos_left (T.finiteCriticalTemp_lt kB hN hA) hk
  have h1 := T.saturated_three_ge kB p
  have h2 := T.saturated_three_le kB p hε hεq
  rw [hs, div_le_iff₀ hQ, ← hc] at h1
  rw [hs, le_div_iff₀ hQ, ← hc] at h2
  have hz2 := zetaSum_two_bounds
  have hz3 := zetaSum_three_bounds
  have ht : 0 < kB.val * T.finiteCriticalTemp kB N := mul_pos hk p
  set A := ∑ i, T.quantum i
  set t := kB.val * T.finiteCriticalTemp kB N
  set t₀ := kB.val * T.criticalTemp kB N
  have ht0 : 0 < t₀ := ht.trans hlt
  have hlog0 : 0 ≤ Real.log (1 + t₀ / ε) := Real.log_nonneg (by linarith [div_pos ht0 hε])
  have hlog : Real.log (1 + t / ε) ≤ Real.log (1 + t₀ / ε) := by
    refine Real.log_le_log (by positivity) ?_
    have := div_le_div_of_nonneg_right hlt.le hε.le
    linarith
  refine shift_algebra (by linarith) (by linarith) (by linarith) hA0 ht hlt hA (by linarith) h1
    (h2.trans ?_)
  have h3 : A ^ 2 * t * (3 / 4 + Real.log (1 + t / ε) / 4) ≤
      A ^ 2 * t * (1 + Real.log (1 + t₀ / ε) / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- The number in front of `(ω_mean/ω_geom) N^{-1/3}` in space, `ζ(2)/(2 ζ(3)^{2/3}) ≈ 0.73`. -/
theorem shift_coefficient_three :
    0.726 < zetaSum 2 / (2 * zetaSum 3 ^ (1 - ((3 : ℕ) : ℝ)⁻¹)) ∧
      zetaSum 2 / (2 * zetaSum 3 ^ (1 - ((3 : ℕ) : ℝ)⁻¹)) < 0.729 := by
  obtain ⟨a1, a2⟩ := zetaSum_two_bounds
  obtain ⟨b1, b2⟩ := zetaSum_three_bounds
  have hz : 0 < zetaSum 3 := by linarith
  set w := zetaSum 3 ^ (1 - ((3 : ℕ) : ℝ)⁻¹) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hz _
  have hw3 : w ^ 3 = zetaSum 3 ^ 2 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hz.le, ← Real.rpow_natCast]
    norm_num
  have h1 : 1.129 < w := by
    refine lt_of_pow_lt_pow_left₀ 3 hw0.le ?_
    rw [hw3]; nlinarith
  have h2 : w < 1.132 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [hw3]; nlinarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

end HarmonicTrap

end PhyslibColdAtoms
