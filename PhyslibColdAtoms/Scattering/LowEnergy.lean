/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import PhyslibColdAtoms.Scattering.ScatteringLength

/-!
# Phase shift, amplitude and cross-section at low energy

## Overview

At wave number `k` the s-wave outside a short-range potential is `u ∝ sin(kr + δ)`. Written as an
incoming plane wave plus a scattered spherical wave it is `sin(kr)/k + f e^{ikr}`, which fixes the
amplitude `f`. At low energy everything is set by the scattering length `a`.

## Key results

* `u_eq_sin`, `phaseShift_unique` : the phase shift `δ(k)` exists and is unique up to multiples of
  `π`.
* `amplitude_wave`, `eq_amplitude` : the amplitude `f(k)` exists and is unique;
  `amplitude_eq_exp` : `f = e^{iδ} sin δ / k`; `amplitude_eq_inv` : `f = 1/(k cot δ - ik)`.
* `im_amplitude` : `Im f = k |f|²` (optical theorem for the s-wave); `crossSection_le` :
  `σ ≤ 4π/k²`.
* `tendsto_tan_phaseShift` : `tan δ / k → -a`; `tendsto_k_cot` : **`k cot δ → -1/a`**.
* `tendsto_amplitude`, `tendsto_crossSection` : **`f → -a` and `σ → 4πa²`** as `k → 0`;
  `tendsto_crossSection_bosons` : `8πa²` for two identical bosons.
* `tendsto_k_cot_resonance`, `tendsto_crossSection_resonance` : at a zero-energy resonance
  `k cot δ → 0` and `k²σ → 4π`, the largest value allowed.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open scoped Topology

/-- The plane wave `e^{ikz}` averaged over directions is `sin(kr)/(kr)`: its s-wave part. -/
theorem average_plane_wave {x : ℝ} (hx : x ≠ 0) :
    (1 / 2 : ℂ) * ∫ c in (-1 : ℝ)..1, Complex.exp (Complex.I * x * c) = (Real.sin x / x : ℝ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have h := integral_exp_mul_complex (a := -1) (b := 1) (c := Complex.I * x)
    (mul_ne_zero Complex.I_ne_zero hx')
  rw [h]
  push_cast
  rw [Complex.sin]
  have h1 : Complex.I * (x : ℂ) * 1 = x * Complex.I := by ring
  have h2 : Complex.I * (x : ℂ) * -1 = -x * Complex.I := by ring
  rw [h1, h2]
  field_simp
  rw [Complex.I_sq]
  ring

namespace ShortRange

variable (S : ShortRange)

/-! ## A. The phase shift -/

/-- `k` times the coefficient of `cos kr` in the outside wave. -/
noncomputable def sinPart (k : ℝ) : ℝ :=
  k * S.u k S.range * Real.cos (k * S.range) - S.p k S.range * Real.sin (k * S.range)

/-- `k` times the coefficient of `sin kr` in the outside wave. -/
noncomputable def cosPart (k : ℝ) : ℝ :=
  k * S.u k S.range * Real.sin (k * S.range) + S.p k S.range * Real.cos (k * S.range)

/-- The outside wave: `k u = C sin kr + S cos kr`. -/
theorem k_mul_u {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
    k * S.u k r = S.cosPart k * Real.sin (k * r) + S.sinPart k * Real.cos (k * r) := by
  rw [(S.u_outside hk hr).1, mul_sub, Real.cos_sub, Real.sin_sub, cosPart, sinPart]
  field_simp
  ring

lemma sq_add_sq_eq (k : ℝ) : S.cosPart k ^ 2 + S.sinPart k ^ 2 =
    (k * S.u k S.range) ^ 2 + S.p k S.range ^ 2 := by
  rw [cosPart, sinPart]
  linear_combination ((k * S.u k S.range) ^ 2 + S.p k S.range ^ 2) *
    Real.sin_sq_add_cos_sq (k * S.range)

lemma sq_add_sq_pos {k : ℝ} (hk : k ≠ 0) : 0 < S.cosPart k ^ 2 + S.sinPart k ^ 2 := by
  rw [sq_add_sq_eq]
  rcases S.u_ne_zero_or_p_ne_zero k S.range with h | h
  · have := mul_ne_zero hk h
    positivity
  · positivity

/-- **The s-wave phase shift** `δ(k)`, chosen in `(-π, π]`. -/
noncomputable def phaseShift (k : ℝ) : ℝ := Complex.arg ⟨S.cosPart k, S.sinPart k⟩

/-- Size of the outside wave times `k`. -/
noncomputable def outerNorm (k : ℝ) : ℝ := ‖(⟨S.cosPart k, S.sinPart k⟩ : ℂ)‖

lemma outerNorm_sq (k : ℝ) : S.outerNorm k ^ 2 = S.cosPart k ^ 2 + S.sinPart k ^ 2 := by
  rw [outerNorm, Complex.sq_norm, Complex.normSq_mk]; ring

lemma outerNorm_pos {k : ℝ} (hk : k ≠ 0) : 0 < S.outerNorm k := by
  have h := S.sq_add_sq_pos hk
  rw [← outerNorm_sq] at h
  exact (norm_nonneg _).lt_of_ne fun h0 => by
    rw [show S.outerNorm k = 0 from h0.symm] at h; simp at h

lemma outerNorm_mul_cos (k : ℝ) : S.outerNorm k * Real.cos (S.phaseShift k) = S.cosPart k :=
  Complex.norm_mul_cos_arg _

lemma outerNorm_mul_sin (k : ℝ) : S.outerNorm k * Real.sin (S.phaseShift k) = S.sinPart k :=
  Complex.norm_mul_sin_arg _

/-- **Outside the range the wave is a shifted sine**: `u = A sin(kr + δ)` with `A ≠ 0`. -/
theorem u_eq_sin {k : ℝ} (hk : k ≠ 0) :
    S.outerNorm k / k ≠ 0 ∧ ∀ r, S.range ≤ r →
      S.u k r = S.outerNorm k / k * Real.sin (k * r + S.phaseShift k) := by
  refine ⟨div_ne_zero (S.outerNorm_pos hk).ne' hk, fun r hr => ?_⟩
  have h := S.k_mul_u hk hr
  rw [← outerNorm_mul_cos, ← outerNorm_mul_sin] at h
  rw [Real.sin_add]
  field_simp
  linear_combination h

/-- Two numbers are fixed by the outside wave: if `A sin kr + B cos kr` vanishes for all large `r`,
then `A = B = 0`. -/
lemma coeffs_eq_zero {k : ℝ} (hk : k ≠ 0) (R : ℝ) {A B : ℂ}
    (h : ∀ r, R ≤ r → A * (Real.sin (k * r) : ℂ) + B * (Real.cos (k * r) : ℂ) = 0) :
    A = 0 ∧ B = 0 := by
  -- the wave repeats after `2π/|k|`, so it vanishes at `kr = 0` and `kr = π/2` as well
  have h' : ∀ x : ℝ, A * (Real.sin x : ℂ) + B * (Real.cos x : ℂ) = 0 := by
    intro x
    have hpos : 0 < 2 * Real.pi / |k| := by positivity
    obtain ⟨n, hn⟩ := exists_nat_ge ((R - x / k) / (2 * Real.pi / |k|))
    rw [div_le_iff₀ hpos] at hn
    have h1 := h (x / k + n * (2 * Real.pi / |k|)) (by linarith)
    rcases lt_or_gt_of_ne hk with hk' | hk'
    · have e : k * (x / k + n * (2 * Real.pi / |k|)) = x - n * (2 * Real.pi) := by
        rw [abs_of_neg hk']; field_simp; ring
      rwa [e, Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi] at h1
    · have e : k * (x / k + n * (2 * Real.pi / |k|)) = x + n * (2 * Real.pi) := by
        rw [abs_of_pos hk']; field_simp
      rwa [e, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi] at h1
  exact ⟨by simpa using h' (Real.pi / 2), by simpa using h' 0⟩

/-- **The phase shift is unique** up to a multiple of `π`. -/
theorem phaseShift_unique {k : ℝ} (hk : k ≠ 0) {A δ : ℝ} (hA : A ≠ 0)
    (h : ∀ r, S.range ≤ r → S.u k r = A * Real.sin (k * r + δ)) :
    ∃ n : ℤ, δ = S.phaseShift k + n * Real.pi := by
  have h1 := coeffs_eq_zero hk S.range (A := (k * (A * Real.cos δ) - S.cosPart k : ℝ))
    (B := (k * (A * Real.sin δ) - S.sinPart k : ℝ)) fun r hr => by
      have h2 := S.k_mul_u hk hr
      rw [h r hr, Real.sin_add] at h2
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
      linear_combination h2
  have hC := sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h1.1)
  have hS := sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h1.2)
  rw [← outerNorm_mul_cos] at hC
  rw [← outerNorm_mul_sin] at hS
  have h3 : k * A * S.outerNorm k * Real.sin (δ - S.phaseShift k) = 0 := by
    rw [Real.sin_sub]
    linear_combination S.outerNorm k * Real.cos (S.phaseShift k) * hS -
      S.outerNorm k * Real.sin (S.phaseShift k) * hC
  have h4 : Real.sin (δ - S.phaseShift k) = 0 :=
    (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (mul_ne_zero hk hA) (S.outerNorm_pos hk).ne')
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h4
  exact ⟨n, by linarith⟩

/-! ## B. The amplitude -/

/-- `C - iS`, the factor between `k u` and the wave with a unit incoming plane wave. -/
noncomputable def jost (k : ℝ) : ℂ := S.cosPart k - Complex.I * S.sinPart k

lemma normSq_jost (k : ℝ) : ‖S.jost k‖ ^ 2 = S.cosPart k ^ 2 + S.sinPart k ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [jost]; ring

lemma jost_ne_zero {k : ℝ} (hk : k ≠ 0) : S.jost k ≠ 0 := fun h => by
  have h1 := S.normSq_jost k
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  exact (S.sq_add_sq_pos hk).ne h1

/-- **The s-wave scattering amplitude** `f(k)`. -/
noncomputable def amplitude (k : ℝ) : ℂ := (S.sinPart k / k : ℝ) / S.jost k

/-- Outside the range a multiple of the radial wave is `sin(kr)/k + f e^{ikr}`: divided by `r`, the
s-wave part of a plane wave plus a scattered spherical wave. -/
theorem amplitude_wave {k : ℝ} (hk : k ≠ 0) {r : ℝ} (hr : S.range ≤ r) :
    (S.u k r : ℂ) / S.jost k =
      (Real.sin (k * r) / k : ℝ) + S.amplitude k * Complex.exp (Complex.I * (k * r : ℝ)) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hj := S.jost_ne_zero hk
  have h : (k : ℂ) * S.u k r = S.cosPart k * (Real.sin (k * r) : ℂ) +
      S.sinPart k * (Real.cos (k * r) : ℂ) := by exact_mod_cast S.k_mul_u hk hr
  have h4 : (k : ℂ) * ((Real.sin (k * r) : ℂ) / k) = Real.sin (k * r) := by field_simp
  have h5 : (k : ℂ) * (S.amplitude k * S.jost k) = S.sinPart k := by
    rw [amplitude, div_mul_cancel₀ _ hj, Complex.ofReal_div]; field_simp
  have h6 : S.jost k = S.cosPart k - Complex.I * S.sinPart k := rfl
  rw [div_eq_iff hj, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.ofReal_div]
  refine mul_left_cancel₀ hk' ?_
  linear_combination h - S.jost k * h4 -
    ((Real.cos (k * r) : ℂ) + (Real.sin (k * r) : ℂ) * Complex.I) * h5 -
    (Real.sin (k * r) : ℂ) * h6

/-- **The amplitude is unique**: no other number turns a multiple of the radial wave into
`sin(kr)/k + f e^{ikr}` outside the range. -/
theorem eq_amplitude {k : ℝ} (hk : k ≠ 0) {N f : ℂ}
    (h : ∀ r, S.range ≤ r → N * S.u k r =
      (Real.sin (k * r) / k : ℝ) + f * Complex.exp (Complex.I * (k * r : ℝ))) :
    f = S.amplitude k := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hj := S.jost_ne_zero hk
  have h1 := coeffs_eq_zero hk S.range (A := N * S.cosPart k - 1 - k * f * Complex.I)
    (B := N * S.sinPart k - k * f) fun r hr => by
      have h2 : (k : ℂ) * S.u k r = S.cosPart k * (Real.sin (k * r) : ℂ) +
        S.sinPart k * (Real.cos (k * r) : ℂ) := by exact_mod_cast S.k_mul_u hk hr
      have h3 := h r hr
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_div] at h3
      have h4 : (k : ℂ) * ((Real.sin (k * r) : ℂ) / k) = Real.sin (k * r) := by field_simp
      linear_combination -N * h2 + (k : ℂ) * h3 + h4
  have hN : N * S.jost k = 1 := by
    rw [jost]
    linear_combination h1.1 - Complex.I * h1.2
  have hf : (k : ℂ) * f = N * S.sinPart k := by linear_combination -h1.2
  rw [amplitude, eq_div_iff hj, Complex.ofReal_div, eq_div_iff hk']
  linear_combination S.jost k * hf + (S.sinPart k : ℂ) * hN

lemma jost_eq (k : ℝ) :
    S.jost k = S.outerNorm k * Complex.exp (-(Complex.I * S.phaseShift k)) := by
  have h : -(Complex.I * (S.phaseShift k : ℂ)) = (-(S.phaseShift k) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    jost, ← outerNorm_mul_cos, ← outerNorm_mul_sin]
  push_cast
  ring

/-- `f = e^{iδ} sin δ / k`. -/
theorem amplitude_eq_exp {k : ℝ} (hk : k ≠ 0) : S.amplitude k =
    Complex.exp (Complex.I * S.phaseShift k) * (Real.sin (S.phaseShift k) / k : ℝ) := by
  have hn : (S.outerNorm k : ℂ) ≠ 0 := by exact_mod_cast (S.outerNorm_pos hk).ne'
  have he := Complex.exp_ne_zero (-(Complex.I * S.phaseShift k))
  rw [amplitude, div_eq_iff (S.jost_ne_zero hk), jost_eq, ← outerNorm_mul_sin]
  have h : Complex.exp (Complex.I * S.phaseShift k) *
      Complex.exp (-(Complex.I * S.phaseShift k)) = 1 := by rw [← Complex.exp_add]; simp
  push_cast
  linear_combination -(S.outerNorm k * (Complex.sin (S.phaseShift k) / k)) * h

/-- `f = 1/(k cot δ - ik)`. -/
theorem amplitude_eq_inv {k : ℝ} (hk : k ≠ 0) (hs : S.sinPart k ≠ 0) :
    S.amplitude k = 1 / ((k * Real.cot (S.phaseShift k) : ℝ) - Complex.I * k) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hs' : (S.sinPart k : ℂ) ≠ 0 := by exact_mod_cast hs
  have hn := (S.outerNorm_pos hk).ne'
  have hc : Real.cot (S.phaseShift k) = S.cosPart k / S.sinPart k := by
    rw [Real.cot_eq_cos_div_sin, ← outerNorm_mul_cos, ← outerNorm_mul_sin,
      mul_div_mul_left _ _ hn]
  have h1 : ((k * Real.cot (S.phaseShift k) : ℝ) : ℂ) - Complex.I * k =
      k * S.jost k / S.sinPart k := by
    rw [hc, jost]; push_cast; field_simp
  rw [h1, amplitude]
  have := S.jost_ne_zero hk
  push_cast
  field_simp

/-- **Optical theorem** for the s-wave: `Im f = k |f|²`. No atoms are lost. -/
theorem im_amplitude {k : ℝ} (hk : k ≠ 0) : (S.amplitude k).im = k * ‖S.amplitude k‖ ^ 2 := by
  have hj := (S.sq_add_sq_pos hk).ne'
  have h1 : ‖S.amplitude k‖ ^ 2 = (S.sinPart k / k) ^ 2 / (S.cosPart k ^ 2 + S.sinPart k ^ 2) := by
    rw [amplitude, norm_div, div_pow, normSq_jost, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (S.amplitude k).im =
      S.sinPart k / k * S.sinPart k / (S.cosPart k ^ 2 + S.sinPart k ^ 2) := by
    rw [amplitude, Complex.div_im, ← Complex.sq_norm, normSq_jost]
    simp [jost]
    ring
  rw [h1, h2]
  field_simp

/-- **Total s-wave cross-section** `σ = 4π |f|²` of two distinguishable atoms. -/
noncomputable def crossSection (k : ℝ) : ℝ := 4 * Real.pi * ‖S.amplitude k‖ ^ 2

/-- Cross-section of two identical bosons: the amplitudes for angles `θ` and `π - θ` add up, `2f`,
and only half of the directions are different: `σ = 2π |2f|² = 8π |f|²`. -/
noncomputable def crossSectionBosons (k : ℝ) : ℝ := 2 * Real.pi * ‖2 * S.amplitude k‖ ^ 2

lemma crossSectionBosons_eq (k : ℝ) : S.crossSectionBosons k = 2 * S.crossSection k := by
  rw [crossSectionBosons, crossSection, norm_mul, mul_pow]
  norm_num; ring

lemma crossSection_eq (k : ℝ) : S.crossSection k =
    4 * Real.pi * ((S.sinPart k / k) ^ 2 / (S.cosPart k ^ 2 + S.sinPart k ^ 2)) := by
  rw [crossSection, amplitude, norm_div, div_pow, normSq_jost, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- **Unitarity bound**: `σ ≤ 4π/k²`, whatever the potential. -/
theorem crossSection_le {k : ℝ} (hk : k ≠ 0) : S.crossSection k ≤ 4 * Real.pi / k ^ 2 := by
  have h := S.sq_add_sq_pos hk
  rw [crossSection_eq, div_eq_mul_one_div (4 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg (S.cosPart k))]

/-! ## C. The limit of low energy -/

/-- Value and slope of the wave at a point move by at most `C k²` for `|k| ≤ 1`. -/
lemma exists_low_energy_bound {r : ℝ} (hr : S.core ≤ r) : ∃ C, ∀ k, |k| ≤ 1 →
    |S.u k r - S.u 0 r| + |S.p k r - S.p 0 r| ≤ k ^ 2 * C := by
  refine ⟨(r - S.core) * Real.exp (2 * ((1 + (S.bound + 1)) * (r - S.core))), fun k hk => ?_⟩
  have h0 : BoundedBy (S.coeff 0) (S.bound + 1) := by
    refine ⟨(S.coeff_boundedBy 0).meas, fun s => ((S.coeff_boundedBy 0).abs_le s).trans ?_⟩
    norm_num
  have h1 : BoundedBy (S.coeff k) (S.bound + 1) := by
    refine ⟨(S.coeff_boundedBy k).meas, fun s => ((S.coeff_boundedBy k).abs_le s).trans ?_⟩
    have := (sq_le_one_iff_abs_le_one k).2 hk
    linarith
  have h := abs_wave_sub_wave_le h1 h0 (η := k ^ 2) (fun s => by
    simp [coeff]) hr
  rw [← mul_assoc]
  exact h

/-- Value and slope of the wave at a point are continuous in the wave number. -/
theorem continuous_u_p {r : ℝ} (hr : S.core ≤ r) :
    Continuous (fun k => S.u k r) ∧ Continuous fun k => S.p k r := by
  have key : ∀ k₀, Tendsto (fun k => |S.u k r - S.u k₀ r| + |S.p k r - S.p k₀ r|) (𝓝 k₀) (𝓝 0) := by
    intro k₀
    set M := S.bound + (|k₀| + 1) ^ 2
    have hb : ∀ k, |k| ≤ |k₀| + 1 → BoundedBy (S.coeff k) M := fun k hk =>
      ⟨(S.coeff_boundedBy k).meas, fun s => ((S.coeff_boundedBy k).abs_le s).trans (by
        have : k ^ 2 ≤ (|k₀| + 1) ^ 2 := by rw [← sq_abs k]; gcongr
        simp only [M]; linarith)⟩
    have h0 : Tendsto (fun k : ℝ => |k ^ 2 - k₀ ^ 2| * (r - S.core) *
        Real.exp (2 * ((1 + M) * (r - S.core)))) (𝓝 k₀) (𝓝 0) := by
      have : Tendsto (fun k : ℝ => |k ^ 2 - k₀ ^ 2| * (r - S.core) *
          Real.exp (2 * ((1 + M) * (r - S.core)))) (𝓝 k₀) (𝓝 (|k₀ ^ 2 - k₀ ^ 2| * (r - S.core) *
          Real.exp (2 * ((1 + M) * (r - S.core))))) :=
        (by fun_prop : Continuous fun k : ℝ => |k ^ 2 - k₀ ^ 2| * (r - S.core) *
          Real.exp (2 * ((1 + M) * (r - S.core)))).tendsto k₀
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h0
    filter_upwards [Metric.closedBall_mem_nhds k₀ one_pos] with k hk
    rw [Metric.mem_closedBall, Real.dist_eq] at hk
    have hk' : |k| ≤ |k₀| + 1 := by
      have := abs_sub_abs_le_abs_sub k k₀
      linarith
    exact abs_wave_sub_wave_le (hb k hk') (hb k₀ (by linarith)) (fun s => by
      rw [coeff, coeff, abs_sub_comm (k ^ 2)]; apply le_of_eq; congr 1; ring) hr
  constructor <;> refine continuous_iff_continuousAt.2 fun k₀ => ?_ <;>
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (key k₀))
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

lemma continuous_cosPart : Continuous S.cosPart := by
  have h := S.continuous_u_p S.core_le
  exact ((continuous_id.mul h.1).mul (by fun_prop)).add (h.2.mul (by fun_prop))

lemma continuous_sinPart : Continuous S.sinPart := by
  have h := S.continuous_u_p S.core_le
  exact ((continuous_id.mul h.1).mul (by fun_prop)).sub (h.2.mul (by fun_prop))

lemma tendsto_of_sq_bound {f : ℝ → ℝ} {l C : ℝ} (h : ∀ k, |k| ≤ 1 → |f k - l| ≤ k ^ 2 * C) :
    Tendsto f (𝓝 0) (𝓝 l) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun k => k ^ 2 * C) ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with k hk
    exact h k (by simpa using hk)
  · have : Tendsto (fun k : ℝ => k ^ 2 * C) (𝓝 0) (𝓝 (0 ^ 2 * C)) :=
      (by fun_prop : Continuous fun k : ℝ => k ^ 2 * C).tendsto 0
    simpa using this

/-- The wave at low energy tends to the zero-energy wave. -/
theorem tendsto_u {r : ℝ} (hr : S.core ≤ r) : Tendsto (fun k => S.u k r) (𝓝 0) (𝓝 (S.u 0 r)) := by
  obtain ⟨C, hC⟩ := S.exists_low_energy_bound hr
  exact tendsto_of_sq_bound (C := C) fun k hk => by
    linarith [hC k hk, abs_nonneg (S.p k r - S.p 0 r)]

/-- So does its slope. -/
theorem tendsto_p {r : ℝ} (hr : S.core ≤ r) : Tendsto (fun k => S.p k r) (𝓝 0) (𝓝 (S.p 0 r)) := by
  obtain ⟨C, hC⟩ := S.exists_low_energy_bound hr
  exact tendsto_of_sq_bound (C := C) fun k hk => by
    linarith [hC k hk, abs_nonneg (S.u k r - S.u 0 r)]

lemma tendsto_sin_mul_div (R : ℝ) :
    Tendsto (fun k => Real.sin (k * R) / k) (𝓝[≠] 0) (𝓝 R) := by
  have h : HasDerivAt (fun k => Real.sin (k * R)) R 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const R).sin
    simpa using this
  have h1 := hasDerivAt_iff_tendsto_slope.1 h
  refine h1.congr fun k => ?_
  simp [slope_def_field]

lemma cosPart_zero : S.cosPart 0 = S.p 0 S.range := by simp [cosPart]

lemma sinPart_zero : S.sinPart 0 = 0 := by simp [sinPart]

lemma tendsto_cosPart : Tendsto S.cosPart (𝓝 0) (𝓝 (S.p 0 S.range)) := by
  rw [← cosPart_zero]
  exact S.continuous_cosPart.tendsto 0

lemma tendsto_sinPart : Tendsto S.sinPart (𝓝[≠] 0) (𝓝 0) := by
  have h := S.continuous_sinPart.tendsto 0
  rw [sinPart_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma tendsto_sinPart_div : Tendsto (fun k => S.sinPart k / k) (𝓝[≠] 0)
    (𝓝 (S.u 0 S.range - S.p 0 S.range * S.range)) := by
  have hc : Tendsto (fun k : ℝ => Real.cos (k * S.range)) (𝓝 0) (𝓝 (Real.cos (0 * S.range))) :=
    (by fun_prop : Continuous fun k : ℝ => Real.cos (k * S.range)).tendsto 0
  have h := (((S.tendsto_u S.core_le).mul hc).mono_left nhdsWithin_le_nhds).sub
    (((S.tendsto_p S.core_le).mono_left nhdsWithin_le_nhds).mul (tendsto_sin_mul_div S.range))
  rw [zero_mul, Real.cos_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  rw [sinPart]
  field_simp

lemma sub_eq_neg_mul (hp : S.p 0 S.range ≠ 0) : S.u 0 S.range - S.p 0 S.range * S.range =
    -(S.p 0 S.range * S.scatteringLength) := by
  rw [scatteringLength]; field_simp; ring

/-- `tan δ / k → -a`: at low energy the phase shift is `-ka`, up to a multiple of `π`. -/
theorem tendsto_tan_phaseShift (hp : S.p 0 S.range ≠ 0) :
    Tendsto (fun k => Real.tan (S.phaseShift k) / k) (𝓝[≠] 0) (𝓝 (-S.scatteringLength)) := by
  have h := S.tendsto_sinPart_div.div (S.tendsto_cosPart.mono_left nhdsWithin_le_nhds) hp
  rw [S.sub_eq_neg_mul hp, neg_div, mul_div_cancel_left₀ _ hp] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  simp only [Pi.div_apply]
  rw [Real.tan_eq_sin_div_cos, ← outerNorm_mul_cos, ← outerNorm_mul_sin, div_right_comm,
    mul_div_mul_left _ _ (S.outerNorm_pos hk).ne']

/-- `k cot δ` tends to `u'(R)/(u(R) - R u'(R))`, with `u` the zero-energy wave. -/
lemma tendsto_k_cot_aux (h0 : S.u 0 S.range - S.p 0 S.range * S.range ≠ 0) :
    Tendsto (fun k => k * Real.cot (S.phaseShift k)) (𝓝[≠] 0)
      (𝓝 (S.p 0 S.range / (S.u 0 S.range - S.p 0 S.range * S.range))) := by
  have h := (S.tendsto_cosPart.mono_left nhdsWithin_le_nhds).div S.tendsto_sinPart_div h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  simp only [Pi.div_apply]
  rw [Real.cot_eq_cos_div_sin, ← outerNorm_mul_cos, ← outerNorm_mul_sin, div_div_eq_mul_div,
    mul_assoc, mul_div_mul_left _ _ (S.outerNorm_pos hk).ne']
  ring

/-- **`k cot δ → -1/a`** as `k → 0`. -/
theorem tendsto_k_cot (hp : S.p 0 S.range ≠ 0) (ha : S.scatteringLength ≠ 0) :
    Tendsto (fun k => k * Real.cot (S.phaseShift k)) (𝓝[≠] 0) (𝓝 (-1 / S.scatteringLength)) := by
  have h := S.tendsto_k_cot_aux (by
    rw [S.sub_eq_neg_mul hp]; exact neg_ne_zero.2 (mul_ne_zero hp ha))
  rw [S.sub_eq_neg_mul hp] at h
  convert h using 2
  field_simp

/-- At a zero-energy resonance `k cot δ → 0`. -/
theorem tendsto_k_cot_resonance (hp : S.p 0 S.range = 0) :
    Tendsto (fun k => k * Real.cot (S.phaseShift k)) (𝓝[≠] 0) (𝓝 0) := by
  have h := S.tendsto_k_cot_aux (by
    rw [hp, zero_mul, sub_zero]; exact (S.u_zero_resonance hp le_rfl).2)
  rwa [hp, zero_div] at h

lemma tendsto_jost : Tendsto S.jost (𝓝[≠] 0) (𝓝 (S.p 0 S.range : ℂ)) := by
  have h1 : Tendsto (fun k => (S.cosPart k : ℂ)) (𝓝[≠] 0) (𝓝 (S.p 0 S.range : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (S.tendsto_cosPart.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun k => (S.sinPart k : ℂ)) (𝓝[≠] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp S.tendsto_sinPart
  have h := h1.sub (h2.const_mul Complex.I)
  simpa using h.congr (f₂ := S.jost) fun _ => rfl

/-- **`f → -a`** as `k → 0`: at low energy the amplitude is one real number, the same for every
potential with the same scattering length. -/
theorem tendsto_amplitude (hp : S.p 0 S.range ≠ 0) :
    Tendsto S.amplitude (𝓝[≠] 0) (𝓝 (-S.scatteringLength : ℝ)) := by
  have hp' : (S.p 0 S.range : ℂ) ≠ 0 := by exact_mod_cast hp
  have h1 : Tendsto (fun k => ((S.sinPart k / k : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 ((-(S.p 0 S.range * S.scatteringLength) : ℝ) : ℂ)) := by
    rw [← S.sub_eq_neg_mul hp]
    exact (Complex.continuous_ofReal.tendsto _).comp S.tendsto_sinPart_div
  have h := h1.div S.tendsto_jost hp'
  have e : ((-(S.p 0 S.range * S.scatteringLength) : ℝ) : ℂ) / (S.p 0 S.range : ℂ) =
      ((-S.scatteringLength : ℝ) : ℂ) := by push_cast; field_simp
  rw [e] at h
  exact h.congr fun _ => rfl

/-- **`σ → 4πa²`** as `k → 0`. -/
theorem tendsto_crossSection (hp : S.p 0 S.range ≠ 0) :
    Tendsto S.crossSection (𝓝[≠] 0) (𝓝 (4 * Real.pi * S.scatteringLength ^ 2)) := by
  have h := ((S.tendsto_amplitude hp).norm.pow 2).const_mul (4 * Real.pi)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq] at h
  exact h

/-- `σ → 8πa²` for two identical bosons. -/
theorem tendsto_crossSection_bosons (hp : S.p 0 S.range ≠ 0) :
    Tendsto S.crossSectionBosons (𝓝[≠] 0) (𝓝 (8 * Real.pi * S.scatteringLength ^ 2)) := by
  have h := (S.tendsto_crossSection hp).const_mul 2
  simp only [← crossSectionBosons_eq] at h
  convert h using 2
  ring

/-- **At a resonance** the cross-section reaches the unitarity bound: `k²σ → 4π`. -/
theorem tendsto_crossSection_resonance (hp : S.p 0 S.range = 0) :
    Tendsto (fun k => k ^ 2 * S.crossSection k) (𝓝[≠] 0) (𝓝 (4 * Real.pi)) := by
  have hu := (S.u_zero_resonance hp le_rfl).2
  -- the slope at the range vanishes like `k²`, so `C/k → 0`
  obtain ⟨C, hC⟩ := S.exists_low_energy_bound S.core_le
  have hpk : Tendsto (fun k => S.p k S.range / k) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun k : ℝ => |k| * C) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun k : ℝ => |k| * C) (𝓝 0) (𝓝 (|0| * C)) :=
        (by fun_prop : Continuous fun k : ℝ => |k| * C).tendsto 0
      rw [abs_zero, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with k hk hk1
    have hk0 : 0 < |k| := abs_pos.2 hk
    have h1 := hC k (by simpa using hk1)
    rw [hp, sub_zero] at h1
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ hk0]
    calc |S.p k S.range| ≤ k ^ 2 * C := by linarith [abs_nonneg (S.u k S.range - S.u 0 S.range)]
      _ = |k| * C * |k| := by rw [← sq_abs]; ring
  have hcos : Tendsto (fun k : ℝ => Real.cos (k * S.range)) (𝓝[≠] 0) (𝓝 1) := by
    have : Tendsto (fun k : ℝ => Real.cos (k * S.range)) (𝓝 0) (𝓝 (Real.cos (0 * S.range))) :=
      (by fun_prop : Continuous fun k : ℝ => Real.cos (k * S.range)).tendsto 0
    rw [zero_mul, Real.cos_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun k : ℝ => Real.sin (k * S.range)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => Real.sin (k * S.range)) (𝓝 0) (𝓝 (Real.sin (0 * S.range))) :=
      (by fun_prop : Continuous fun k : ℝ => Real.sin (k * S.range)).tendsto 0
    rw [zero_mul, Real.sin_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hCk : Tendsto (fun k => S.cosPart k / k) (𝓝[≠] 0) (𝓝 0) := by
    have h := (((S.tendsto_u S.core_le).mono_left nhdsWithin_le_nhds).mul hsin).add (hpk.mul hcos)
    rw [mul_zero, zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk : k ≠ 0 := hk
    rw [cosPart]; field_simp
  have hSk := S.tendsto_sinPart_div
  rw [hp, zero_mul, sub_zero] at hSk
  have h := (((hSk.pow 2).div ((hCk.pow 2).add (hSk.pow 2)) (by
    simpa using hu)).const_mul (4 * Real.pi))
  have e : 4 * Real.pi * (S.u 0 S.range ^ 2 / (0 ^ 2 + S.u 0 S.range ^ 2)) = 4 * Real.pi := by
    rw [zero_pow two_ne_zero, zero_add, div_self (pow_ne_zero 2 hu), mul_one]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk : k ≠ 0 := hk
  have hj := (S.sq_add_sq_pos hk).ne'
  simp only [Pi.div_apply]
  have e2 : (S.cosPart k / k) ^ 2 + (S.sinPart k / k) ^ 2 =
      (S.cosPart k ^ 2 + S.sinPart k ^ 2) / k ^ 2 := by rw [div_pow, div_pow, add_div]
  rw [crossSection_eq, e2, div_div_eq_mul_div]
  ring

end ShortRange

end PhyslibColdAtoms.Scattering
