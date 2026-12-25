/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Condensate.ThomasFermi
import PhyslibColdAtoms.Scattering.TwoAtoms

/-!
# The coupling `g = 4πħ²a/m` from two atoms

## Overview

A contact term `g δ(x₁ - x₂)` acts on a wave that is `1` at contact with strength `g`. The true
potential `V` acts on the true zero-energy pair wave `ψ₀`, which is `1` far away but is bent at
short distance, with total strength `∫ V ψ₀ d³x`. This file proves that this number is exactly
`4πħ²a/m`, for every short-range potential without core. With a hard core the integral has no
meaning; the same number is then the flux of `∇ψ₀` through any sphere outside the range.

What is **not** proved here: that a gas of many atoms with potential `V` may be described by the contact
term. For repulsion and the lowest energy, `DiluteGas.GasLimit` proves it for a uniform dilute gas,
`DiluteGas.BoxLimit` for a fixed number of atoms in a large box, and `DiluteGas.TrapLimit` for a gas in a trap.
For excited states and for motion the step stays a hypothesis of the Gross-Pitaevskii and Bogoliubov files.

## Key results

* `pairWave_eq` : `ψ₀ = 1 - a/r` beyond the range; `tendsto_pairWave` : `ψ₀ → 1` far away.
* `integral_potential_mul_pairWave` : **`∫ V ψ₀ d³x = 4πħ²a/m`**, the `coupling` used for the
  condensate.
* `flux_pairWave` : `(ħ²/m) 4πr² ψ₀'(r) = 4πħ²a/m` for every `r > R`, hard core or not.
* `coupling_le_integral` : for repulsion `g ≤ ∫ V d³x`.
* `tendsto_coupling_born` : **Born approximation**: for the potential `lV`, `g(l)/l → ∫ V d³x`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Constants
open scoped Topology

/-- `∫ f(|x|) d³x = 4π ∫₀^∞ r² f(r) dr`. -/
lemma integral_radial (f : ℝ → ℝ) :
    ∫ x : Space3, f ‖x‖ = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := integral_fun_norm_addHaar (volume : Measure Space3) f
  have hv : (volume : Measure Space3).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  rw [h, hv]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  norm_num
  ring

/-- The same for a function that vanishes beyond `R`. -/
lemma integral_radial_of_range {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : ∀ r, R < r → f r = 0) :
    ∫ x : Space3, f ‖x‖ = 4 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ 2 * f r := by
  rw [integral_radial, intervalIntegral.integral_of_le hR]
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun r hr => ?_
  rw [hf r (not_le.1 fun h => hr.2 ⟨hr.1, h⟩), mul_zero]

namespace ShortRange

variable (S : ShortRange)

/-- The zero-energy wave of a pair at distance `r`, scaled to `1` far away. -/
noncomputable def pairWave (r : ℝ) : ℝ := S.u 0 r / (S.p 0 S.range * r)

/-- Beyond the range `ψ₀ = 1 - a/r`. -/
theorem pairWave_eq (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range ≤ r) (h0 : r ≠ 0) :
    S.pairWave r = 1 - S.scatteringLength / r := by
  rw [pairWave, S.u_zero_eq hp hr]
  field_simp

/-- `ψ₀ → 1` far away. -/
theorem tendsto_pairWave (hp : S.p 0 S.range ≠ 0) : Tendsto S.pairWave atTop (𝓝 1) := by
  have h : Tendsto (fun r => 1 - S.scatteringLength / r) atTop (𝓝 (1 - 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop S.range, eventually_gt_atTop 0] with r hr h0
  exact (S.pairWave_eq hp hr h0.ne').symm

/-- **The coupling from two atoms.** For a short-range potential without core,
`∫ V(|x|) ψ₀(|x|) d³x = 4πħ²a/m`, with `ψ₀` the zero-energy pair wave that is `1` far away. -/
theorem integral_potential_mul_pairWave {m : ℝ} (hc : S.core = 0) (hp : S.p 0 S.range ≠ 0) :
    ∫ x : Space3, S.potential m ‖x‖ * S.pairWave ‖x‖ =
      4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m := by
  have hR : 0 ≤ S.range := hc ▸ S.core_le
  rw [integral_radial_of_range (f := fun r => S.potential m r * S.pairWave r) hR fun r hr => by
    simp [potential, S.eq_zero r hr]]
  have h1 := S.slope_mul_scatteringLength hp
  rw [hc, zero_add] at h1
  have h2 : ∫ r in (0 : ℝ)..S.range, r ^ 2 * (S.potential m r * S.pairWave r) =
      ℏ ^ 2 / m / S.p 0 S.range * ∫ s in (0 : ℝ)..S.range, s * (S.U s * S.u 0 s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [potential, pairWave]
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · field_simp
  rw [h2, ← h1]
  field_simp

/-- **The coupling of the condensate files is this number**: `coupling T a = ∫ V ψ₀ d³x`, for atoms
of the mass in the trap `T`. -/
theorem coupling_eq_integral (T : HarmonicTrap 3) (hc : S.core = 0) (hp : S.p 0 S.range ≠ 0) :
    ThomasFermi.coupling T S.scatteringLength =
      ∫ x : Space3, S.potential T.m ‖x‖ * S.pairWave ‖x‖ := by
  rw [S.integral_potential_mul_pairWave hc hp, ThomasFermi.coupling]

/-- **With or without a core**: `(ħ²/m)` times the flux `4πr² ψ₀'(r)` of the zero-energy wave
through a sphere of any radius `r > R` is `4πħ²a/m`. -/
theorem flux_pairWave (m : ℝ) (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range < r) :
    ∃ s, HasDerivAt S.pairWave s r ∧
      ℏ ^ 2 / m * (4 * Real.pi * r ^ 2 * s) = 4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m := by
  have h0 : r ≠ 0 := ((S.core_nonneg.trans S.core_le).trans_lt hr).ne'
  refine ⟨S.scatteringLength / r ^ 2, ?_, by field_simp⟩
  have h : HasDerivAt (fun r => 1 - S.scatteringLength / r) (S.scatteringLength / r ^ 2) r := by
    have := ((hasDerivAt_inv h0).const_mul S.scatteringLength).const_sub 1
    simp only [← div_eq_mul_inv] at this
    refine this.congr_deriv ?_
    field_simp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr, isOpen_ne.mem_nhds h0] with s hs hs0
  exact S.pairWave_eq hp hs.le hs0

/-- `∫ V d³x = (4πħ²/m) ∫₀ᴿ r² U dr`. -/
lemma integral_potential (m : ℝ) (hR : 0 ≤ S.range) :
    ∫ x : Space3, S.potential m ‖x‖ =
      4 * Real.pi * ℏ ^ 2 / m * ∫ s in (0 : ℝ)..S.range, s ^ 2 * S.U s := by
  rw [integral_radial_of_range (f := S.potential m) hR fun r hr => by
    simp [potential, S.eq_zero r hr]]
  have h : ∫ r in (0 : ℝ)..S.range, r ^ 2 * S.potential m r =
      ℏ ^ 2 / m * ∫ s in (0 : ℝ)..S.range, s ^ 2 * S.U s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    simp only [potential]
    ring
  rw [h]
  ring

/-- **For repulsion the bare potential overestimates the coupling**: `4πħ²a/m ≤ ∫ V d³x`. -/
theorem coupling_le_integral {m : ℝ} (hm : 0 < m) (hc : S.core = 0) (hU : ∀ r, 0 ≤ r → 0 ≤ S.U r) :
    4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m ≤ ∫ x : Space3, S.potential m ‖x‖ := by
  have h := S.scatteringLength_le_born (by rwa [hc])
  rw [S.integral_potential m (hc ▸ S.core_le), mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [hc, ← pow_two] using h

/-- **Born approximation of the coupling.** For the potential `lV` without core, of either sign,
the coupling divided by `l` tends to `∫ V d³x` as `l → 0`. -/
theorem tendsto_coupling_born (m : ℝ) (hc : S.core = 0) :
    Tendsto (fun l => 4 * Real.pi * ℏ ^ 2 * (S.scale l).scatteringLength / m / l) (𝓝[≠] 0)
      (𝓝 (∫ x : Space3, S.potential m ‖x‖)) := by
  rw [S.integral_potential m (hc ▸ S.core_le)]
  refine ((S.tendsto_born hc).const_mul (4 * Real.pi * ℏ ^ 2 / m)).congr fun l => ?_
  ring

end ShortRange

end PhyslibColdAtoms.Scattering
