/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PhyslibColdAtoms.Condensate.GrossPitaevskii
import PhyslibColdAtoms.Condensate.SmoothedProfile
import PhyslibColdAtoms.Condensate.ThomasFermi
import PhyslibColdAtoms.Trap.AllLevels

/-!
# How good the Thomas-Fermi energy is

## Overview

`Condensate/ThomasFermi` drops the kinetic term of the Gross-Pitaevskii energy. Here the term is kept,

`𝓔[φ] = ∫ (ħ²/2m |∇φ|² + V |φ|² + ½ g |φ|⁴)`, `∫ |φ|² = N`,

and the lowest value of `𝓔` is compared with the Thomas-Fermi energy `𝓔_TF`. It is never smaller, and
with `μ` the Thomas-Fermi chemical potential and `δ = ħ²(ω₁² + ω₂² + ω₃²)/μ²` it exceeds `𝓔_TF` by a
factor of at most `(1 + 21 δ log(1 + 1/δ))/(1 - 15δ/2)²`. In terms of the number of atoms `δ` is
proportional to `(N a/a_ho)^{-4/5}`, so the ratio tends to one when `N a/a_ho` is large.

The upper bound comes from a trial wave. The Thomas-Fermi wave itself does not work, since its slope
at the edge of the cloud makes the kinetic energy infinite. It is replaced by the wave of
`Condensate/SmoothedProfile`. The numbers 21 and 15/2 are not optimal.

## Key results

* `IsWave`, `gpGround` : the waves of `N` atoms, and the lowest value of the energy
  `ManyAtoms.gpEnergy` over them.
* `energy_add_le_gpEnergy` : `𝓔_TF + kinetic energy + ½g ∫ (|φ|² - n_TF)² ≤ 𝓔[φ]` for every wave.
* `exists_trial` : a wave with `𝓔` at most the bound above.
* `gpGround_ge`, `gpGround_le` : the two bounds on the lowest energy.
* `density_error` : any wave with energy at most `𝓔_TF + η` has `½g ∫ (|φ|² - n_TF)² ≤ η`.
* `gpEnergy_of_minimiser`, `minimiser_density_error` : a minimiser in the sense of
  `Condensate/GrossPitaevskii` has the energy `gpGround`, and its density is this close to `n_TF`.
* `tendsto_energy_ratio` : `gpGround / 𝓔_TF → 1` as `N a / a_ho → ∞`.
-/

namespace PhyslibColdAtoms.ThomasFermi

open MeasureTheory Filter Topology Finset Constants
open HarmonicTrap (deriv_slice)
open ManyAtoms (partialD gradSq gpEnergy)
open GrossPitaevskii (FiniteEnergy IsMinimiser)

variable (T : HarmonicTrap 3)

/-! ## A. The Gross-Pitaevskii energy -/

theorem gradSq_nonneg (φ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : 0 ≤ gradSq φ x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- A wave of `N` atoms with finite kinetic, trap and interaction energy. -/
structure IsWave (N : ℝ) (φ : (Fin 3 → ℝ) → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  finite : FiniteEnergy (potential T) φ
  norm_eq : ∫ x, ‖φ x‖ ^ 2 = N

/-- The lowest Gross-Pitaevskii energy of `N` atoms. -/
noncomputable def gpGround (g N : ℝ) : ℝ :=
  sInf (gpEnergy T.m g (potential T) '' {φ | IsWave T N φ})

variable {T} {g μ N : ℝ} {φ : (Fin 3 → ℝ) → ℂ}

private theorem norm_pow_four (φ : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) :
    ‖φ x‖ ^ 4 = (‖φ x‖ ^ 2) ^ 2 := by ring

private theorem IsWave.interaction (h : IsWave T N φ) :
    Integrable fun x => (‖φ x‖ ^ 2) ^ 2 := by
  simpa only [norm_pow_four] using h.finite.interaction

/-- The energy is the kinetic energy plus the functional without kinetic term. -/
theorem gpEnergy_eq (h : IsWave T N φ) (g : ℝ) : gpEnergy T.m g (potential T) φ =
    ℏ ^ 2 / (2 * T.m) * (∫ x, gradSq φ x) + energy T g fun x => ‖φ x‖ ^ 2 := by
  have h1 : Integrable fun x => g / 2 * (‖φ x‖ ^ 2) ^ 2 := h.interaction.const_mul _
  rw [gpEnergy, ManyAtoms.oneBody, energy, integral_add h.finite.potential h1, integral_const_mul,
    add_assoc]
  simp only [norm_pow_four]

/-- **Lower bound.** With as many atoms as the Thomas-Fermi cloud, every wave pays at least the
Thomas-Fermi energy, its kinetic energy, and `½ g ∫ (|φ|² - n_TF)²`. -/
theorem energy_add_le_gpEnergy (hg : 0 < g) (hμ : 0 < μ)
    (h : IsWave T (∫ x, density T g μ x) φ) :
    energy T g (density T g μ) + ℏ ^ 2 / (2 * T.m) * (∫ x, gradSq φ x) +
      g / 2 * ∫ x, (‖φ x‖ ^ 2 - density T g μ x) ^ 2 ≤ gpEnergy T.m g (potential T) φ := by
  have h1 := energy_ge T hg hμ (n := fun x => ‖φ x‖ ^ 2) (fun _ => sq_nonneg _)
    h.finite.number h.interaction h.finite.potential h.norm_eq
  rw [gpEnergy_eq h]
  linarith

theorem kinetic_nonneg (T : HarmonicTrap 3) (φ : (Fin 3 → ℝ) → ℂ) :
    0 ≤ ℏ ^ 2 / (2 * T.m) * ∫ x, gradSq φ x := by
  have := T.hm
  have h : 0 ≤ ∫ x, gradSq φ x := integral_nonneg fun x => gradSq_nonneg φ x
  positivity

theorem energy_le_gpEnergy (hg : 0 < g) (hμ : 0 < μ) (h : IsWave T (∫ x, density T g μ x) φ) :
    energy T g (density T g μ) ≤ gpEnergy T.m g (potential T) φ := by
  have h1 := energy_add_le_gpEnergy hg hμ h
  have h2 := kinetic_nonneg T φ
  have h3 : 0 ≤ ∫ x, (‖φ x‖ ^ 2 - density T g μ x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h4 := mul_nonneg (half_pos hg).le h3
  linarith

/-- **The density is close to the Thomas-Fermi density** whenever the energy is. -/
theorem density_error (hg : 0 < g) (hμ : 0 < μ) (h : IsWave T (∫ x, density T g μ x) φ) {η : ℝ}
    (he : gpEnergy T.m g (potential T) φ ≤ energy T g (density T g μ) + η) :
    g / 2 * ∫ x, (‖φ x‖ ^ 2 - density T g μ x) ^ 2 ≤ η := by
  have h1 := energy_add_le_gpEnergy hg hμ h
  have h2 := kinetic_nonneg T φ
  linarith

/-! ## B. The trial wave -/

/-- `ω₁² + ω₂² + ω₃²`. -/
noncomputable def sumSq (T : HarmonicTrap 3) : ℝ := ∑ i, T.ω i ^ 2

theorem sumSq_pos (T : HarmonicTrap 3) : 0 < sumSq T :=
  sum_pos (fun i _ => pow_pos (T.hω i) 2) univ_nonempty

variable (T) in
/-- The Thomas-Fermi wave with its edge smoothed, before normalisation. -/
noncomputable def smoothWave (g μ ε : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  √(μ / g) * cap ε (1 - potential T x / μ)

theorem contDiff_potential : ContDiff ℝ 1 (potential T) := by
  unfold potential
  fun_prop

theorem contDiff_smoothWave {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (smoothWave T g μ ε) :=
  contDiff_const.mul ((contDiff_cap hε).comp (contDiff_const.sub (contDiff_potential.div_const _)))

/-- Outside the box with the half axes of the cloud the potential is above `μ`. -/
private theorem lt_potential (hμ : 0 < μ) {x : Fin 3 → ℝ}
    (hx : x ∉ Set.pi Set.univ fun i => Set.Icc (-radius T μ i) (radius T μ i)) :
    μ < potential T x := by
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  have hR := radius_pos T hμ i
  have h1 : 1 < (x i / radius T μ i) ^ 2 := by
    rw [div_pow, one_lt_div (by positivity)]
    refine sq_lt_sq.2 ?_
    rw [abs_of_pos hR]
    by_contra h
    exact hi (abs_le.1 (not_lt.1 h))
  have h2 : (x i / radius T μ i) ^ 2 ≤ radiusSq (radius T μ) x :=
    single_le_sum (f := fun i => (x i / radius T μ i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [potential_eq T hμ]
  nlinarith

private theorem compact_of_zero (hμ : 0 < μ) {E : Type*} [Zero E] {f : (Fin 3 → ℝ) → E}
    (hf : ∀ x, μ < potential T x → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_Icc) fun x hx =>
    hf x (lt_potential hμ hx)

theorem potential_slice (x : Fin 3 → ℝ) (i : Fin 3) (y : ℝ) :
    potential T (Function.update x i y) =
      potential T x + T.m / 2 * T.ω i ^ 2 * (y ^ 2 - x i ^ 2) := by
  fin_cases i <;> simp [potential, Fin.sum_univ_three, Function.update] <;> ring

/-- Slope of the trial wave along axis `i`. -/
theorem partialD_smooth (l : ℝ) {ε : ℝ} (hε : 0 < ε) (x : Fin 3 → ℝ) (i : Fin 3) :
    partialD i (fun x => ((l * smoothWave T g μ ε x : ℝ) : ℂ)) x =
      ((l * (√(μ / g) * (capSlope ε (1 - potential T x / μ) *
        (-(T.m * T.ω i ^ 2 * x i) / μ))) : ℝ) : ℂ) := by
  have hc : ContDiff ℝ 1 fun x => ((l * smoothWave T g μ ε x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_smoothWave hε))
  have h := congrFun (deriv_slice (hc.differentiable (by simp)) x i) (x i)
  simp only [Function.update_eq_self] at h
  rw [← h]
  refine HasDerivAt.deriv ?_
  set c := T.m / 2 * T.ω i ^ 2 with hcdef
  have h1 : HasDerivAt (fun y : ℝ => 1 - (potential T x + c * (y ^ 2 - x i ^ 2)) / μ)
      (-(T.m * T.ω i ^ 2 * x i) / μ) (x i) := by
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x i) (x i) := by
      simpa using hasDerivAt_pow 2 (x i)
    have h3 := (((h2.sub_const (x i ^ 2)).const_mul c).const_add (potential T x)).div_const μ
    refine (h3.const_sub 1).congr_deriv ?_
    rw [hcdef]; ring
  have h5 : HasDerivAt (fun y : ℝ => cap ε (1 - (potential T x + c * (y ^ 2 - x i ^ 2)) / μ))
      (capSlope ε (1 - potential T x / μ) * (-(T.m * T.ω i ^ 2 * x i) / μ)) (x i) :=
    HasDerivAt.comp_of_eq (x i) (hasDerivAt_cap hε (1 - potential T x / μ)) h1 (by ring)
  have h6 : HasDerivAt (fun y : ℝ =>
      l * (√(μ / g) * cap ε (1 - (potential T x + c * (y ^ 2 - x i ^ 2)) / μ)))
      (l * (√(μ / g) * (capSlope ε (1 - potential T x / μ) * (-(T.m * T.ω i ^ 2 * x i) / μ))))
      (x i) := (h5.const_mul _).const_mul l
  have e : (fun y => ((l * smoothWave T g μ ε (Function.update x i y) : ℝ) : ℂ)) = fun y =>
      ((l * (√(μ / g) * cap ε (1 - (potential T x + c * (y ^ 2 - x i ^ 2)) / μ)) : ℝ) : ℂ) := by
    funext y
    rw [smoothWave, potential_slice]
  rw [e]
  exact HasDerivAt.ofReal_comp h6

theorem gradSq_smooth (l : ℝ) (hg : 0 < g) (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) (x : Fin 3 → ℝ) :
    gradSq (fun x => ((l * smoothWave T g μ ε x : ℝ) : ℂ)) x =
      l ^ 2 * (T.m ^ 2 / (μ * g) * capSlope ε (1 - potential T x / μ) ^ 2 *
        ∑ i, T.ω i ^ 4 * x i ^ 2) := by
  have hs : √(μ / g) ^ 2 = μ / g := Real.sq_sqrt (by positivity)
  rw [gradSq, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [partialD_smooth l hε, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, mul_pow,
    hs]
  field_simp

/-- `∑ ωᵢ⁴ xᵢ² ≤ (∑ ωᵢ²) · 2V/m`. -/
theorem sum_pow_four_le (x : Fin 3 → ℝ) :
    ∑ i, T.ω i ^ 4 * x i ^ 2 ≤ sumSq T * (2 * potential T x / T.m) := by
  have hm := T.hm
  have e : 2 * potential T x / T.m = ∑ i, T.ω i ^ 2 * x i ^ 2 := by
    rw [potential]; field_simp
  rw [e, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 : T.ω i ^ 2 ≤ sumSq T :=
    single_le_sum (f := fun i => T.ω i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  calc T.ω i ^ 4 * x i ^ 2 = T.ω i ^ 2 * (T.ω i ^ 2 * x i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-! ## C. Three radial integrals -/

/-- `1` inside the cloud, `0` outside. -/
private noncomputable def inside (r : ℝ) : ℝ := if r ≤ 1 then 1 else 0

/-- `1/(r (1 + ε - r²))` inside the cloud, `0` outside. -/
private noncomputable def edge (ε r : ℝ) : ℝ := if r ≤ 1 then 1 / (r * (1 + ε - r ^ 2)) else 0

private theorem integral_inside {R : Fin 3 → ℝ} (hR : ∀ i, 0 < R i) :
    ∫ x, inside √(radiusSq R x) = 4 * Real.pi / 3 * (R 0 * R 1 * R 2) := by
  rw [integral_ellipsoid hR inside, integral_Ioi_eq (q := fun r => r ^ 2)]
  · rw [integral_pow]; norm_num; ring
  · intro r hr; rw [inside, ite_eq_right (not_le.2 hr), mul_zero]
  · intro r _ h1; rw [inside, ite_eq_left h1, mul_one]

private theorem integral_edge {R : Fin 3 → ℝ} (hR : ∀ i, 0 < R i) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, edge ε √(radiusSq R x) =
      2 * Real.pi * (R 0 * R 1 * R 2) * Real.log (1 + 1 / ε) := by
  rw [integral_ellipsoid hR (edge ε), integral_Ioi_eq (q := fun r => r / (1 + ε - r ^ 2))]
  · have hpos : ∀ r ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + ε - r ^ 2 := by
      intro r hr
      rw [Set.uIcc_of_le zero_le_one] at hr
      nlinarith [hr.1, hr.2]
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun r => -(1 / 2) * Real.log (1 + ε - r ^ 2)) (r / (1 + ε - r ^ 2)) r := by
      intro r hr
      have h := hpos r hr
      have h1 := (((hasDerivAt_pow 2 r).const_sub (1 + ε)).log h.ne').const_mul (-(1 / 2) : ℝ)
      refine h1.congr_deriv ?_
      push_cast
      ring
    have hc : ContinuousOn (fun r : ℝ => r / (1 + ε - r ^ 2)) (Set.uIcc 0 1) :=
      ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun r hr => (hpos r hr).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    have e : 1 + 1 / ε = (1 + ε) / ε := by field_simp; ring
    rw [e, Real.log_div (by positivity) hε.ne']
    norm_num
    ring
  · intro r hr; rw [edge, ite_eq_right (not_le.2 hr), mul_zero]
  · intro r h0 h1
    have h : 0 < 1 + ε - r ^ 2 := by nlinarith
    rw [edge, ite_eq_left h1]; field_simp

private theorem integrable_inside {R : Fin 3 → ℝ} (hR : ∀ i, 0 < R i) :
    Integrable fun x => inside √(radiusSq R x) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_inside hR]
  have h0 := hR 0
  have h1 := hR 1
  have h2 := hR 2
  have := Real.pi_pos
  positivity

private theorem integrable_edge {R : Fin 3 → ℝ} (hR : ∀ i, 0 < R i) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun x => edge ε √(radiusSq R x) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_edge hR hε]
  have h0 := hR 0
  have h1 := hR 1
  have h2 := hR 2
  have := Real.pi_pos
  have h3 : 0 < Real.log (1 + 1 / ε) := Real.log_pos (by
    have : 0 < 1 / ε := by positivity
    linarith)
  positivity

/-! ## D. Bounds on the trial wave -/

section bounds

variable {ε : ℝ}

private theorem smooth_sq (hg : 0 < g) (hμ : 0 < μ) (x : Fin 3 → ℝ) :
    smoothWave T g μ ε x ^ 2 = μ / g * cap ε (1 - potential T x / μ) ^ 2 := by
  rw [smoothWave, mul_pow, Real.sq_sqrt (by positivity)]

private theorem density_eq' (hμ : 0 < μ) (x : Fin 3 → ℝ) :
    density T g μ x = μ / g * max 0 (1 - potential T x / μ) := by
  rw [density_eq T hμ, Real.sq_sqrt (radiusSq_nonneg _ _), potential_eq T hμ,
    mul_div_cancel_left₀ _ hμ.ne']

/-- The trial density is nowhere above the Thomas-Fermi density. -/
theorem smooth_sq_le (hg : 0 < g) (hμ : 0 < μ) (hε : 0 < ε) (x : Fin 3 → ℝ) :
    smoothWave T g μ ε x ^ 2 ≤ density T g μ x := by
  rw [smooth_sq hg hμ, density_eq' hμ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (1 - potential T x / μ) 0 with h | h
  · rw [cap_of_nonpos h, max_eq_left h]; norm_num
  · rw [max_eq_right h]; exact cap_sq_le hε h

private theorem sqrt_radiusSq_le_one (hμ : 0 < μ) {x : Fin 3 → ℝ}
    (h : 0 ≤ 1 - potential T x / μ) : √(radiusSq (radius T μ) x) ≤ 1 := by
  rw [potential_eq T hμ, mul_div_cancel_left₀ _ hμ.ne'] at h
  exact Real.sqrt_le_one.2 (by linarith)

/-- And at most `3ε μ/g` below it, inside the cloud. -/
private theorem le_smooth_sq (hg : 0 < g) (hμ : 0 < μ) (hε : 0 < ε) (x : Fin 3 → ℝ) :
    density T g μ x - μ / g * (3 * ε) * inside √(radiusSq (radius T μ) x) ≤
      smoothWave T g μ ε x ^ 2 := by
  rw [smooth_sq hg hμ, density_eq' hμ]
  have hq : 0 < μ / g := by positivity
  rcases le_or_gt 0 (1 - potential T x / μ) with h | h
  · rw [inside, ite_eq_left (sqrt_radiusSq_le_one hμ h), max_eq_right h, mul_one, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_cap_sq hε h) hq.le
  · rw [max_eq_left h.le, cap_of_nonpos h.le]
    have h1 : 0 ≤ inside √(radiusSq (radius T μ) x) := by
      rw [inside]; split_ifs <;> norm_num
    have h2 : 0 ≤ μ / g * (3 * ε) * inside √(radiusSq (radius T μ) x) := by positivity
    norm_num
    linarith

private theorem gradSq_smooth_le (l : ℝ) (hg : 0 < g) (hμ : 0 < μ) (hε : 0 < ε) (x : Fin 3 → ℝ) :
    gradSq (fun x => ((l * smoothWave T g μ ε x : ℝ) : ℂ)) x ≤
      l ^ 2 * (8 * T.m * sumSq T / g * edge ε √(radiusSq (radius T μ) x)) := by
  have hm := T.hm
  have hW := sumSq_pos T
  rw [gradSq_smooth l hg hμ hε]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
  set r := √(radiusSq (radius T μ) x) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hV : potential T x = μ * r ^ 2 := by
    rw [hr, Real.sq_sqrt (radiusSq_nonneg _ _), potential_eq T hμ]
  have hs : 1 - potential T x / μ = 1 - r ^ 2 := by
    rw [hV, mul_div_cancel_left₀ _ hμ.ne']
  have he0 : 0 ≤ edge ε r := by
    rw [edge]
    split_ifs with h
    · have : 0 < 1 + ε - r ^ 2 := by nlinarith
      positivity
    · exact le_rfl
  rcases le_or_gt (1 - r ^ 2) 0 with h | h
  · rw [hs, capSlope_of_nonpos h]
    have : 0 ≤ 8 * T.m * sumSq T / g * edge ε r := by positivity
    simpa using this
  · have hr1 : r < 1 := by nlinarith
    have hD : 0 < 1 + ε - r ^ 2 := by linarith
    have h1 : capSlope ε (1 - r ^ 2) ^ 2 ≤ 4 / (1 + ε - r ^ 2) := by
      have h2 := capSlope_sq_le hε h.le
      rwa [show 1 - r ^ 2 + ε = 1 + ε - r ^ 2 by ring] at h2
    have h3 := sum_pow_four_le (T := T) x
    rw [hV] at h3
    have h4 : 0 ≤ ∑ i, T.ω i ^ 4 * x i ^ 2 := sum_nonneg fun i _ => by
      have := T.hω i
      positivity
    have h5 : r ^ 2 / (1 + ε - r ^ 2) ≤ edge ε r := by
      rw [edge, ite_eq_left hr1.le]
      rcases hr0.eq_or_lt with h6 | h6
      · rw [← h6]; norm_num
      · rw [div_le_div_iff₀ hD (by positivity)]
        have h7 : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1.le
        nlinarith
    rw [hs]
    calc T.m ^ 2 / (μ * g) * capSlope ε (1 - r ^ 2) ^ 2 * ∑ i, T.ω i ^ 4 * x i ^ 2
        ≤ T.m ^ 2 / (μ * g) * (4 / (1 + ε - r ^ 2)) * (sumSq T * (2 * (μ * r ^ 2) / T.m)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h3 h4 (by positivity)
      _ = 8 * T.m * sumSq T / g * (r ^ 2 / (1 + ε - r ^ 2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end bounds

/-! ## E. The upper bound -/

theorem number_pos (hg : 0 < g) (hμ : 0 < μ) : 0 < ∫ x, density T g μ x := by
  rw [integral_density T hμ]
  have h0 := radius_pos T hμ 0
  have h1 := radius_pos T hμ 1
  have h2 := radius_pos T hμ 2
  have := Real.pi_pos
  positivity

theorem energy_density_pos (hg : 0 < g) (hμ : 0 < μ) : 0 < energy T g (density T g μ) := by
  rw [energy_density T hg hμ]
  have := number_pos (T := T) hg hμ
  positivity

/-- **A trial wave** with as many atoms as the Thomas-Fermi cloud and little more energy. -/
theorem exists_trial (hg : 0 < g) (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) (hε1 : 15 / 2 * ε < 1) :
    ∃ φ, IsWave T (∫ x, density T g μ x) φ ∧ HasCompactSupport φ ∧
      gpEnergy T.m g (potential T) φ ≤ (1 + 21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Real.log (1 + 1 / ε)) /
        (1 - 15 / 2 * ε) ^ 2 * energy T g (density T g μ) := by
  have hm := T.hm
  have hW := sumSq_pos T
  have hR := radius_pos T hμ
  have hπ := Real.pi_pos
  have hh := ℏ_pos
  set w := smoothWave T g μ ε with hw
  set n := density T g μ with hn
  set P := radius T μ 0 * radius T μ 1 * radius T μ 2 with hP
  have hP0 : 0 < P := mul_pos (mul_pos (hR 0) (hR 1)) (hR 2)
  set A := ∫ x, n x with hA
  have hA0 : 0 < A := number_pos hg hμ
  have hAe : A = 8 * Real.pi / 15 * (μ / g) * P := integral_density T hμ
  -- the trial density and its integral
  have cw : Continuous w := (contDiff_smoothWave hε).continuous
  have w0 : ∀ x, μ < potential T x → w x = 0 := fun x hx => by
    rw [hw, smoothWave, cap_of_nonpos, mul_zero]
    rw [sub_nonpos, one_le_div hμ]; exact hx.le
  have iw : Integrable fun x => w x ^ 2 :=
    (cw.pow 2).integrable_of_hasCompactSupport (compact_of_zero (T := T) hμ fun x hx => by
      simp [w0 x hx])
  set J := ∫ x, w x ^ 2 with hJ
  have hJA : J ≤ A := integral_mono iw (integrable_density T hg hμ) fun x => smooth_sq_le hg hμ hε x
  have hJ1 : (1 - 15 / 2 * ε) * A ≤ J := by
    have h := integral_mono ((integrable_density T hg hμ).sub
      ((integrable_inside hR).const_mul (μ / g * (3 * ε)))) iw fun x => le_smooth_sq hg hμ hε x
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_density T hg hμ)
      ((integrable_inside hR).const_mul (μ / g * (3 * ε))), integral_const_mul,
      integral_inside hR] at h
    refine le_trans (le_of_eq ?_) h
    change _ = A - _
    rw [hAe]; ring
  have hJ0 : 0 < J := lt_of_lt_of_le (mul_pos (by linarith) hA0) hJ1
  -- normalisation
  set L := A / J with hL
  have hL1 : 1 ≤ L := (one_le_div hJ0).2 hJA
  have hL0 : 0 < L := by linarith
  have hL2 : L ≤ 1 / (1 - 15 / 2 * ε) := by
    rw [hL, div_le_div_iff₀ hJ0 (by linarith)]; linarith
  have hl : √L ^ 2 = L := Real.sq_sqrt hL0.le
  let φ : (Fin 3 → ℝ) → ℂ := fun x => ((√L * w x : ℝ) : ℂ)
  have hφ : ∀ x, ‖φ x‖ ^ 2 = L * w x ^ 2 := fun x => by
    simp only [φ]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hl]
  have cφ : ContDiff ℝ 1 φ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_smoothWave hε))
  have φ0 : ∀ x, μ < potential T x → φ x = 0 := fun x hx => by simp [φ, w0 x hx]
  have cV : Continuous (potential T) := contDiff_potential.continuous
  have i4 : Integrable fun x => (‖φ x‖ ^ 2) ^ 2 :=
    ((cφ.continuous.norm.pow 2).pow 2).integrable_of_hasCompactSupport
      (compact_of_zero (T := T) hμ fun x hx => by simp [φ0 x hx])
  have iV : Integrable fun x => potential T x * ‖φ x‖ ^ 2 :=
    (cV.mul (cφ.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (compact_of_zero (T := T) hμ fun x hx => by simp [φ0 x hx])
  have iK : Integrable (gradSq φ) := by
    have c : Continuous (gradSq φ) := continuous_finsetSum _ fun i _ =>
      ((HarmonicTrap.contDiff_partialD (m := 0) cφ (by simp)).continuous.norm.pow 2)
    refine c.integrable_of_hasCompactSupport (compact_of_zero (T := T) hμ fun x hx => ?_)
    have h1 : 1 - potential T x / μ ≤ 0 := by
      rw [sub_nonpos, one_le_div hμ]; exact hx.le
    have h2 := gradSq_smooth (T := T) (√L) hg hμ hε x
    rw [capSlope_of_nonpos h1] at h2
    exact h2.trans (by ring)
  have hwave : IsWave T A φ :=
    { contDiff := cφ
      finite :=
        { number := by simpa only [hφ] using iw.const_mul L
          kinetic := iK
          potential := iV
          interaction := by simpa only [norm_pow_four] using i4 }
      norm_eq := by
        simp only [hφ]
        rw [integral_const_mul, ← hJ, hL, div_mul_cancel₀ _ hJ0.ne'] }
  refine ⟨φ, hwave, compact_of_zero (T := T) hμ φ0, ?_⟩
  -- trap and interaction energy
  have hE1 : energy T g (fun x => ‖φ x‖ ^ 2) ≤ L ^ 2 * energy T g n := by
    have i1 : Integrable fun x => potential T x * n x + g / 2 * n x ^ 2 :=
      (integrable_potential_mul_density T hg hμ).add
        ((integrable_density_sq T hg hμ).const_mul _)
    rw [energy, energy, ← integral_const_mul]
    refine integral_mono (iV.add (i4.const_mul _)) (i1.const_mul _) fun x => ?_
    simp only [hφ]
    have h1 := smooth_sq_le (T := T) hg hμ hε x
    have h2 := potential_nonneg T x
    have h3 : 0 ≤ w x ^ 2 := sq_nonneg _
    have h4 : 0 ≤ n x := h3.trans h1
    have h5 : L ≤ L ^ 2 := by nlinarith
    have h6 : L * w x ^ 2 ≤ L ^ 2 * n x := mul_le_mul h5 h1 h3 (by positivity)
    have h7 : (L * w x ^ 2) ^ 2 ≤ L ^ 2 * n x ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h1 2) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h6 h2
    have h9 := mul_le_mul_of_nonneg_left h7 (half_pos hg).le
    linarith
  -- kinetic energy
  have hE2 : ∫ x, gradSq φ x ≤
      L * (8 * T.m * sumSq T / g * (2 * Real.pi * P * Real.log (1 + 1 / ε))) := by
    have h := integral_mono iK (((integrable_edge hR hε).const_mul
      (8 * T.m * sumSq T / g)).const_mul (√L ^ 2)) fun x => gradSq_smooth_le (√L) hg hμ hε x
    rwa [integral_const_mul, integral_const_mul, integral_edge hR hε, hl] at h
  have hlog : 0 ≤ Real.log (1 + 1 / ε) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  set Λ := Real.log (1 + 1 / ε) with hΛ
  set E := energy T g n with hE
  have hE0 : 0 < E := energy_density_pos hg hμ
  have hEe : E = 5 / 7 * μ * A := energy_density T hg hμ
  have hK : ℏ ^ 2 / (2 * T.m) * ∫ x, gradSq φ x ≤
      L * (21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Λ * E) := by
    calc _ ≤ ℏ ^ 2 / (2 * T.m) *
          (L * (8 * T.m * sumSq T / g * (2 * Real.pi * P * Λ))) :=
          mul_le_mul_of_nonneg_left hE2 (by positivity)
      _ = _ := by rw [hEe, hAe]; field_simp; ring
  have hB0 : 0 ≤ 21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Λ * E := by positivity
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ 1 / (1 - 15 / 2 * ε) ^ 2 := by
    have h := pow_le_pow_left₀ hL0.le hL2 2
    rwa [one_div, inv_pow, ← one_div] at h
  rw [gpEnergy_eq hwave]
  calc _ ≤ L ^ 2 * (21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Λ * E) + L ^ 2 * E :=
        add_le_add (hK.trans (mul_le_mul_of_nonneg_right hLL hB0)) hE1
    _ = L ^ 2 * ((1 + 21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Λ) * E) := by ring
    _ ≤ 1 / (1 - 15 / 2 * ε) ^ 2 * ((1 + 21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Λ) * E) :=
        mul_le_mul_of_nonneg_right hL3 (by positivity)
    _ = _ := by ring

/-- **Lower bound on the lowest energy.** -/
theorem gpGround_ge (hg : 0 < g) (hμ : 0 < μ) :
    energy T g (density T g μ) ≤ gpGround T g (∫ x, density T g μ x) := by
  obtain ⟨φ, hφ, -⟩ := exists_trial (T := T) hg hμ (ε := 1 / 15) (by norm_num) (by norm_num)
  refine le_csInf ⟨_, φ, hφ, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact energy_le_gpEnergy hg hμ hψ

/-- **Upper bound on the lowest energy**, for every `0 < ε < 2/15`. -/
theorem gpGround_le (hg : 0 < g) (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) (hε1 : 15 / 2 * ε < 1) :
    gpGround T g (∫ x, density T g μ x) ≤
      (1 + 21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Real.log (1 + 1 / ε)) / (1 - 15 / 2 * ε) ^ 2 *
        energy T g (density T g μ) := by
  obtain ⟨φ, hφ, -, h⟩ := exists_trial (T := T) hg hμ hε hε1
  have hb : BddBelow (gpEnergy T.m g (potential T) '' {φ | IsWave T (∫ x, density T g μ x) φ}) := by
    refine ⟨energy T g (density T g μ), ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    exact energy_le_gpEnergy hg hμ hψ
  exact (csInf_le hb ⟨φ, hφ, rfl⟩).trans h

/-- A minimiser, as in `Condensate/GrossPitaevskii`, has the lowest energy. -/
theorem gpEnergy_of_minimiser (h : IsWave T N φ) (hm : IsMinimiser T.m g (potential T) φ) :
    gpEnergy T.m g (potential T) φ = gpGround T g N := by
  have h1 : ∀ E ∈ gpEnergy T.m g (potential T) '' {φ | IsWave T N φ},
      gpEnergy T.m g (potential T) φ ≤ E := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hm ψ hψ.contDiff hψ.finite (hψ.norm_eq.trans h.norm_eq.symm)
  exact le_antisymm (le_csInf ⟨_, φ, h, rfl⟩ h1) (csInf_le ⟨_, h1⟩ ⟨φ, h, rfl⟩)

/-- **Density of a minimiser**: `½g ∫ (|φ|² - n_TF)²` is at most the excess of the upper bound. -/
theorem minimiser_density_error (hg : 0 < g) (hμ : 0 < μ) (h : IsWave T (∫ x, density T g μ x) φ)
    (hm : IsMinimiser T.m g (potential T) φ) {ε : ℝ} (hε : 0 < ε) (hε1 : 15 / 2 * ε < 1) :
    g / 2 * ∫ x, (‖φ x‖ ^ 2 - density T g μ x) ^ 2 ≤
      ((1 + 21 * (ℏ ^ 2 * sumSq T / μ ^ 2) * Real.log (1 + 1 / ε)) / (1 - 15 / 2 * ε) ^ 2 - 1) *
        energy T g (density T g μ) := by
  refine density_error hg hμ h ?_
  rw [gpEnergy_of_minimiser h hm]
  exact (gpGround_le hg hμ hε hε1).trans (le_of_eq (by ring))

/-! ## F. Many atoms -/

/-- The bound with `ε = δ = ħ²(ω₁² + ω₂² + ω₃²)/μ²`. -/
noncomputable def errorFactor (δ : ℝ) : ℝ :=
  (1 + 21 * δ * Real.log (1 + 1 / δ)) / (1 - 15 / 2 * δ) ^ 2

theorem tendsto_errorFactor : Tendsto errorFactor (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun δ : ℝ => δ * Real.log (1 + 1 / δ)) (𝓝[>] 0) (𝓝 0) := by
    -- `δ log(1 + 1/δ) = δ log(1 + δ) - δ log δ`
    have h2 : Tendsto (fun δ : ℝ => δ * Real.log (1 + δ) - δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun δ : ℝ => δ * Real.log (1 + δ)) (𝓝[>] 0) (𝓝 0) := by
        have h : ContinuousAt (fun δ : ℝ => δ * Real.log (1 + δ)) 0 :=
          continuousAt_id.mul (ContinuousAt.log (by fun_prop) (by norm_num))
        have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa using h'
      have h4 : Tendsto (fun δ : ℝ => δ * Real.log δ) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuous_mul_log.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h
      simpa using h3.sub h4
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [show 1 + 1 / δ = (1 + δ) / δ by field_simp; ring,
      Real.log_div (by positivity) hδ.ne']
    ring
  have h5 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h6 := ((h1.const_mul 21).const_add 1).div
    (((h5.const_mul (15 / 2)).const_sub 1).pow 2) (by norm_num)
  simp only [mul_zero, add_zero, sub_zero, one_pow, div_one] at h6
  refine h6.congr fun δ => ?_
  simp only [Pi.div_apply, errorFactor, mul_assoc]

variable (T) in
/-- The geometric mean `ω̄ = (ω₁ω₂ω₃)^{1/3}`. -/
noncomputable def meanFreq : ℝ := (T.ω 0 * T.ω 1 * T.ω 2) ^ ((3 : ℝ)⁻¹)

variable (T) in
/-- The oscillator length `a_ho = √(ħ/mω̄)`. -/
noncomputable def oscLength : ℝ := √(ℏ / (T.m * meanFreq T))

variable (T) in
/-- The Thomas-Fermi chemical potential `(ħω̄/2)(15 N a/a_ho)^{2/5}` of `N` atoms. -/
noncomputable def chemPot (a N : ℝ) : ℝ :=
  ℏ * meanFreq T / 2 * (15 * N * a / oscLength T) ^ ((2 : ℝ) / 5)

theorem meanFreq_pos (T : HarmonicTrap 3) : 0 < meanFreq T :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (T.hω 0) (T.hω 1)) (T.hω 2)) _

theorem oscLength_pos (T : HarmonicTrap 3) : 0 < oscLength T :=
  Real.sqrt_pos.2 (div_pos ℏ_pos (mul_pos T.hm (meanFreq_pos T)))

theorem coupling_pos {a : ℝ} (ha : 0 < a) : 0 < coupling T a := by
  have := T.hm
  have := ℏ_pos
  have := Real.pi_pos
  rw [coupling]; positivity

theorem chemPot_pos {a N : ℝ} (ha : 0 < a) (hN : 0 < N) : 0 < chemPot T a N := by
  have h1 := meanFreq_pos T
  have h2 := oscLength_pos T
  have h3 := ℏ_pos
  rw [chemPot]; positivity

/-- **This chemical potential does give `N` atoms.** -/
theorem integral_density_chemPot {a N : ℝ} (ha : 0 < a) (hN : 0 < N) :
    ∫ x, density T (coupling T a) (chemPot T a N) x = N := by
  have hμ := chemPot_pos (T := T) ha hN
  have h := chemicalPotential_eq T ha hμ
  simp only at h
  have h1 := meanFreq_pos T
  have h2 := oscLength_pos T
  have h3 := ℏ_pos
  have hM := number_pos (T := T) (g := coupling T a) (coupling_pos ha) hμ
  set M := ∫ x, density T (coupling T a) (chemPot T a N) x with hMdef
  have h' : chemPot T a N = chemPot T a M := h
  rw [chemPot, chemPot] at h'
  have h4 := mul_left_cancel₀ (by positivity) h'
  have h5 := (Real.rpow_left_inj (by positivity) (by positivity) (by norm_num)).1 h4
  field_simp at h5
  linarith

/-- `δ = 4 (ω₁² + ω₂² + ω₃²)/ω̄² · (15 N a/a_ho)^{-4/5}`. -/
theorem delta_eq {a N : ℝ} (ha : 0 < a) (hN : 0 < N) :
    ℏ ^ 2 * sumSq T / chemPot T a N ^ 2 =
      4 * sumSq T / meanFreq T ^ 2 * (15 * N * a / oscLength T) ^ (-(4 / 5) : ℝ) := by
  have h1 := meanFreq_pos T
  have h2 := oscLength_pos T
  have h3 := ℏ_pos
  have hx : 0 < 15 * N * a / oscLength T := by positivity
  have h4 : ((15 * N * a / oscLength T) ^ ((2 : ℝ) / 5)) ^ 2 =
      (15 * N * a / oscLength T) ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  rw [chemPot, mul_pow, h4, Real.rpow_neg hx.le]
  have h5 := Real.rpow_pos_of_pos hx ((4 : ℝ) / 5)
  field_simp
  ring

/-- **The Gross-Pitaevskii energy tends to the Thomas-Fermi energy.** In a fixed trap let `N` atoms
have scattering length `a > 0`, with `N a / a_ho → ∞` in any way. Then the lowest Gross-Pitaevskii
energy divided by the Thomas-Fermi energy tends to one. -/
theorem tendsto_energy_ratio {ι : Type*} {l : Filter ι} {N a : ι → ℝ} (hN : ∀ i, 0 < N i)
    (ha : ∀ i, 0 < a i) (h : Tendsto (fun i => N i * a i / oscLength T) l atTop) :
    Tendsto (fun i => gpGround T (coupling T (a i)) (N i) /
      energy T (coupling T (a i)) (density T (coupling T (a i)) (chemPot T (a i) (N i)))) l
        (𝓝 1) := by
  let δ : ι → ℝ := fun i => ℏ ^ 2 * sumSq T / chemPot T (a i) (N i) ^ 2
  have hδ0 : ∀ i, 0 < δ i := fun i => by
    have h1 := sumSq_pos T
    have h2 := chemPot_pos (T := T) (ha i) (hN i)
    have h3 := ℏ_pos
    positivity
  have hδ : Tendsto δ l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hδ0⟩
    have h1 : Tendsto (fun i => 15 * N i * a i / oscLength T) l atTop := by
      refine (h.const_mul_atTop (show (0 : ℝ) < 15 by norm_num)).congr fun i => ?_
      ring
    have h2 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 5 by norm_num)).comp h1).const_mul
      (4 * sumSq T / meanFreq T ^ 2)
    rw [mul_zero] at h2
    exact h2.congr fun i => (delta_eq (ha i) (hN i)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_errorFactor.comp hδ) (Eventually.of_forall fun i => ?_) ?_
  · have hg := coupling_pos (T := T) (ha i)
    have hμ := chemPot_pos (T := T) (ha i) (hN i)
    have h1 := gpGround_ge (T := T) hg hμ
    rw [integral_density_chemPot (ha i) (hN i)] at h1
    exact (one_le_div (energy_density_pos hg hμ)).2 h1
  · have h1 : ∀ᶠ i in l, δ i < 2 / 15 :=
      (hδ.mono_right nhdsWithin_le_nhds).eventually_lt_const (by norm_num)
    filter_upwards [h1] with i hi
    have hg := coupling_pos (T := T) (ha i)
    have hμ := chemPot_pos (T := T) (ha i) (hN i)
    have h2 := gpGround_le (T := T) hg hμ (hδ0 i) (by linarith)
    rw [integral_density_chemPot (ha i) (hN i)] at h2
    exact (div_le_iff₀ (energy_density_pos hg hμ)).2 h2

end PhyslibColdAtoms.ThomasFermi
