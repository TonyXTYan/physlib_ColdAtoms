/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LowEnergy

/-!
# Hard sphere, square well and square barrier

## Key results

* `hardSphere_scatteringLength` : a hard sphere has `a = R`; `hardSphere_phaseShift` : its phase
  shift is `-kR` at every energy (up to a multiple of `π`); `hardSphere_crossSection` :
  `σ = 4π sin²(kR)/k²`.
* `well_scatteringLength` : a square well of depth `ħ²q²/m` has `a = R - tan(qR)/q`.
* `well_resonance_iff` : its zero-energy resonances are `qR = (n + 1/2)π`.
* `well_scatteringLength_neg` : below the first resonance `a < 0`;
  `tendsto_well_below`, `tendsto_well_above` : `a → -∞` just below it and `a → +∞` just above.
* `barrier_scatteringLength` : a square barrier of height `ħ²κ²/m` has `a = R - tanh(κR)/κ`;
  `tendsto_barrier` : it becomes the hard sphere as `κ → ∞`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-! ## A. The hard sphere -/

/-- Two hard spheres that touch at distance `R`: only a core. -/
@[simps] def hardSphere (R : ℝ) (hR : 0 ≤ R) : ShortRange where
  U _ := 0
  core := R
  range := R
  bound := 0
  core_nonneg := hR
  core_le := le_rfl
  boundedBy := ⟨measurable_const, fun _ => by simp⟩
  eq_zero _ _ := rfl

variable {R : ℝ} (hR : 0 ≤ R)

lemma hardSphere_u (k : ℝ) : (hardSphere R hR).u k R = 0 := (hardSphere R hR).u_core k

lemma hardSphere_p (k : ℝ) : (hardSphere R hR).p k R = 1 := (hardSphere R hR).p_core k

/-- **The scattering length of a hard sphere is its radius.** -/
theorem hardSphere_scatteringLength : (hardSphere R hR).scatteringLength = R := by
  rw [ShortRange.scatteringLength, hardSphere_range, hardSphere_u, zero_div, sub_zero]

/-- The wave outside a hard sphere is `sin(k(r - R))/k`, so its phase shift is `-kR` at every
energy, up to a multiple of `π`. -/
theorem hardSphere_phaseShift {k : ℝ} (hk : k ≠ 0) :
    (∀ r, R ≤ r → (hardSphere R hR).u k r = 1 / k * Real.sin (k * r + -(k * R))) ∧
      ∃ n : ℤ, -(k * R) = (hardSphere R hR).phaseShift k + n * Real.pi := by
  have h : ∀ r, R ≤ r → (hardSphere R hR).u k r = 1 / k * Real.sin (k * r + -(k * R)) :=
    fun r hr => by
      have := ((hardSphere R hR).u_outside hk (r := r) hr).1
      rw [hardSphere_range, hardSphere_u, hardSphere_p] at this
      rw [this, zero_mul, zero_add]
      congr 2; ring
  exact ⟨h, (hardSphere R hR).phaseShift_unique hk (one_div_ne_zero hk) h⟩

/-- `σ = 4π sin²(kR)/k²` for the s-wave of a hard sphere. -/
theorem hardSphere_crossSection (k : ℝ) :
    (hardSphere R hR).crossSection k = 4 * Real.pi * (Real.sin (k * R) / k) ^ 2 := by
  rw [ShortRange.crossSection_eq, ShortRange.sinPart, ShortRange.cosPart, hardSphere_range,
    hardSphere_u, hardSphere_p]
  have h := Real.sin_sq_add_cos_sq (k * R)
  rw [show (k * 0 * Real.sin (k * R) + 1 * Real.cos (k * R)) ^ 2 +
    (k * 0 * Real.cos (k * R) - 1 * Real.sin (k * R)) ^ 2 = 1 by linear_combination h, div_one]
  ring

/-! ## B. Square potentials -/

/-- A flat potential `U = v` for `r ≤ R`, zero outside, without core. -/
@[simps] noncomputable def square (v R : ℝ) (hR : 0 ≤ R) : ShortRange where
  U r := if r ≤ R then v else 0
  core := 0
  range := R
  bound := |v|
  core_nonneg := le_rfl
  core_le := hR
  boundedBy := ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const, fun r => by
    split_ifs <;> simp⟩
  eq_zero r hr := by simp [not_le.2 hr]

/-- Inside a square well of depth `ħ²q²/m` the zero-energy wave is `sin(qr)/q`. -/
theorem well_wave {q : ℝ} (hq : q ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 R) :
    (square (-q ^ 2) R hR).u 0 r = Real.sin (q * r) / q ∧
      (square (-q ^ 2) R hR).p 0 r = Real.cos (q * r) := by
  have h := ((square (-q ^ 2) R hR).isRadialWave 0).eqOn_of_initial
    (isRadialWave_free q 0 0 (1 / q)) ((square (-q ^ 2) R hR).coeff_boundedBy 0)
    (boundedBy_const _) (a := 0) (b := R)
    (fun s hs => by simp [ShortRange.coeff_zero, hs.2])
    (by have := (square (-q ^ 2) R hR).u_core 0; simpa using this)
    (by
      have := (square (-q ^ 2) R hR).p_core 0
      simp only [square_core] at this
      rw [this]; simp; field_simp) hr
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp; ring
  · simp; field_simp

/-- **Scattering length of a square well** of depth `ħ²q²/m` and radius `R`: `a = R - tan(qR)/q`. -/
theorem well_scatteringLength {q : ℝ} (hq : q ≠ 0) :
    (square (-q ^ 2) R hR).scatteringLength = R - Real.tan (q * R) / q := by
  have h := well_wave hR hq (right_mem_Icc.2 hR)
  rw [ShortRange.scatteringLength, square_range, h.1, h.2, Real.tan_eq_sin_div_cos, div_right_comm]

/-- **Resonances of the square well**: the zero-energy wave is flat outside exactly when
`qR = (n + 1/2)π`. -/
theorem well_resonance_iff {q : ℝ} (hq : q ≠ 0) :
    (square (-q ^ 2) R hR).p 0 R = 0 ↔ ∃ n : ℤ, q * R = (2 * n + 1) * Real.pi / 2 := by
  rw [(well_wave hR hq (right_mem_Icc.2 hR)).2, Real.cos_eq_zero_iff]

/-- A well too shallow for a resonance has a negative scattering length: weak attraction. -/
theorem well_scatteringLength_neg {q : ℝ} (hq : 0 < q) (hR' : 0 < R) (h : q * R < Real.pi / 2) :
    (square (-q ^ 2) R hR).scatteringLength < 0 := by
  rw [well_scatteringLength hR hq.ne', sub_neg, lt_div_iff₀ hq, mul_comm]
  exact Real.lt_tan (by positivity) h

/-- Just below the depth of the first resonance `a → -∞`. -/
theorem tendsto_well_below (hR' : 0 < R) :
    Tendsto (fun q => (square (-q ^ 2) R hR).scatteringLength) (𝓝[<] (Real.pi / (2 * R)))
      atBot := by
  have hq0 : 0 < Real.pi / (2 * R) := by positivity
  have hc : Tendsto (fun q : ℝ => q * R) (𝓝[<] (Real.pi / (2 * R))) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => q * R) (𝓝 (Real.pi / (2 * R))) (𝓝 (Real.pi / (2 * R) * R)) :=
        (continuous_mul_const R).tendsto _
      rw [show Real.pi / (2 * R) * R = Real.pi / 2 by field_simp] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have h1 := mul_lt_mul_of_pos_right (mem_Iio.1 hq) hR'
      rwa [show Real.pi / (2 * R) * R = Real.pi / 2 by field_simp] at h1
  have hi : Tendsto (fun q : ℝ => q⁻¹) (𝓝[<] (Real.pi / (2 * R))) (𝓝 (Real.pi / (2 * R))⁻¹) :=
    (tendsto_inv₀ hq0.ne').mono_left nhdsWithin_le_nhds
  have h := (Real.tendsto_tan_pi_div_two.comp hc).atTop_mul_pos (inv_pos.2 hq0) hi
  have h2 := tendsto_atBot_add_const_left _ R (tendsto_neg_atTop_atBot.comp h)
  refine h2.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hq0)] with q hq
  rw [well_scatteringLength hR (ne_of_gt hq)]
  simp only [Function.comp_def]
  ring

/-- Just above it `a → +∞`: tuning the depth through a resonance gives any scattering length. -/
theorem tendsto_well_above (hR' : 0 < R) :
    Tendsto (fun q => (square (-q ^ 2) R hR).scatteringLength) (𝓝[>] (Real.pi / (2 * R)))
      atTop := by
  have hq0 : 0 < Real.pi / (2 * R) := by positivity
  have hc : Tendsto (fun q : ℝ => q * R - Real.pi) (𝓝[>] (Real.pi / (2 * R)))
      (𝓝[>] (-(Real.pi / 2))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun q : ℝ => q * R - Real.pi) (𝓝 (Real.pi / (2 * R)))
          (𝓝 (Real.pi / (2 * R) * R - Real.pi)) :=
        (by fun_prop : Continuous fun q : ℝ => q * R - Real.pi).tendsto _
      rw [show Real.pi / (2 * R) * R - Real.pi = -(Real.pi / 2) by field_simp; ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have h1 := mul_lt_mul_of_pos_right (mem_Ioi.1 hq) hR'
      rw [show Real.pi / (2 * R) * R = Real.pi / 2 by field_simp] at h1
      rw [mem_Ioi]; linarith
  have hi : Tendsto (fun q : ℝ => q⁻¹) (𝓝[>] (Real.pi / (2 * R))) (𝓝 (Real.pi / (2 * R))⁻¹) :=
    (tendsto_inv₀ hq0.ne').mono_left nhdsWithin_le_nhds
  have h := (Real.tendsto_tan_neg_pi_div_two.comp hc).atBot_mul_pos (inv_pos.2 hq0) hi
  have h2 := tendsto_atTop_add_const_left _ R (tendsto_neg_atBot_atTop.comp h)
  refine h2.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hq0)] with q hq
  rw [well_scatteringLength hR (ne_of_gt hq)]
  simp only [Function.comp_def, Real.tan_sub_pi]
  ring

/-- Inside a square barrier of height `ħ²κ²/m` the zero-energy wave is `sinh(κr)/κ`. -/
theorem barrier_wave {κ : ℝ} (hκ : κ ≠ 0) {r : ℝ} (hr : r ∈ Icc 0 R) :
    (square (κ ^ 2) R hR).u 0 r = Real.sinh (κ * r) / κ ∧
      (square (κ ^ 2) R hR).p 0 r = Real.cosh (κ * r) := by
  have h := ((square (κ ^ 2) R hR).isRadialWave 0).eqOn_of_initial
    (isRadialWave_barrier κ (1 / κ)) ((square (κ ^ 2) R hR).coeff_boundedBy 0)
    (boundedBy_const _) (a := 0) (b := R)
    (fun s hs => by simp [ShortRange.coeff_zero, hs.2])
    (by have := (square (κ ^ 2) R hR).u_core 0; simpa using this)
    (by
      have := (square (κ ^ 2) R hR).p_core 0
      simp only [square_core] at this
      rw [this]; simp; field_simp) hr
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · ring
  · field_simp

/-- **Scattering length of a square barrier** of height `ħ²κ²/m`: `a = R - tanh(κR)/κ`. -/
theorem barrier_scatteringLength {κ : ℝ} (hκ : κ ≠ 0) :
    (square (κ ^ 2) R hR).scatteringLength = R - Real.tanh (κ * R) / κ := by
  have h := barrier_wave hR hκ (right_mem_Icc.2 hR)
  rw [ShortRange.scatteringLength, square_range, h.1, h.2, Real.tanh_eq_sinh_div_cosh,
    div_right_comm]

/-- A high barrier is a hard sphere: `R - 1/κ ≤ a ≤ R`, so `a → R` as `κ → ∞`. -/
theorem tendsto_barrier :
    Tendsto (fun κ => (square (κ ^ 2) R hR).scatteringLength) atTop
      (𝓝 (hardSphere R hR).scatteringLength) := by
  rw [hardSphere_scatteringLength]
  have h1 : Tendsto (fun κ : ℝ => R - κ⁻¹) atTop (𝓝 R) := by
    simpa using tendsto_inv_atTop_zero.const_sub R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with κ hκ
    rw [barrier_scatteringLength hR hκ.ne', div_eq_mul_inv]
    have := mul_le_of_le_one_left (inv_pos.2 hκ).le (Real.tanh_lt_one (κ * R)).le
    linarith
  · filter_upwards with κ
    refine (square (κ ^ 2) R hR).scatteringLength_le_range fun r _ => ?_
    simp only [square_U]
    split_ifs <;> positivity

end PhyslibColdAtoms.Scattering
