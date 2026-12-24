/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PhyslibColdAtoms.Trap.Levels

/-!
# Thomas-Fermi profile of a trapped condensate

## Overview

A condensate at rest has the Gross-Pitaevskii energy. For many atoms with repulsion `g > 0` the
kinetic term is small, and dropping it leaves `𝓔[n] = ∫ (V n + ½ g n²)` for the density `n ≥ 0`.
The functional without the kinetic term is the starting point of this file, for the anisotropic trap
`V = ½ m ∑ ωᵢ² xᵢ²` in space. The error made by dropping the kinetic term is bounded in
`PhyslibColdAtoms.Condensate.ThomasFermiError`.

## Key results

* `density` : `n(x) = max 0 (μ - V(x)) / g`, with `V + g n = μ` inside the cloud
  (`potential_add_density`) and edge at `radius i = √(2μ/m)/ωᵢ` along axis `i`.
* `energy_ge` : this density has the lowest energy among all with the same number of atoms, and any
  other pays at least `½ g ∫ (n - n_TF)²`; `ae_eq_of_energy_le` : so it is the only minimiser.
* `integral_density` : `N = (8π/15) (μ/g) R₁R₂R₃`.
* `chemicalPotential_eq` : with `g = 4πħ²a/m`, `μ = (ħω̄/2) (15 N a / a_ho)^{2/5}`.
* `energy_density` : `𝓔 = (5/7) μ N`, of which `3/7` is trap energy and `2/7` interaction.
-/

namespace PhyslibColdAtoms.ThomasFermi

open MeasureTheory Filter Topology Finset Constants

/-! ## A. Integrals of functions of an ellipsoidal radius -/

/-- `ρ² = ∑ (xᵢ/Rᵢ)²`. -/
noncomputable def radiusSq (R x : Fin 3 → ℝ) : ℝ := ∑ i, (x i / R i) ^ 2

theorem radiusSq_nonneg (R x : Fin 3 → ℝ) : 0 ≤ radiusSq R x := sum_nonneg fun _ _ => sq_nonneg _

/-- A function of `ρ` integrates over space to `4π R₁R₂R₃ ∫₀^∞ ρ² F(ρ) dρ`. -/
theorem integral_ellipsoid {R : Fin 3 → ℝ} (hR : ∀ i, 0 < R i) (F : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, F √(radiusSq R x) =
      4 * Real.pi * (R 0 * R 1 * R 2) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * F r := by
  -- scale each axis
  let e : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    Homeomorph.piCongrRight fun i => Homeomorph.mulLeft₀ (R i)⁻¹ (inv_ne_zero (hR i).ne')
  have he : ∀ x i, e x i = (R i)⁻¹ * x i := fun x i => rfl
  have hdet : (Matrix.diagonal fun i => (R i)⁻¹).det = (R 0 * R 1 * R 2)⁻¹ := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three, mul_inv, mul_inv]
  have hPi : 0 < R 0 * R 1 * R 2 := mul_pos (mul_pos (hR 0) (hR 1)) (hR 2)
  have hmap : Measure.map e volume = ENNReal.ofReal (R 0 * R 1 * R 2) • volume := by
    have h := Real.map_matrix_volume_pi_eq_smul_volume_pi
      (M := Matrix.diagonal fun i => (R i)⁻¹) (by rw [hdet]; exact inv_ne_zero hPi.ne')
    rw [hdet, inv_inv, abs_of_pos hPi] at h
    rw [← h]
    congr 1
    ext x i
    rw [he, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have h1 : ∫ x : Fin 3 → ℝ, F √(radiusSq R x) =
      (R 0 * R 1 * R 2) * ∫ y : Fin 3 → ℝ, F √(∑ i, y i ^ 2) := by
    have h := e.measurableEmbedding.integral_map (μ := volume) (fun y => F √(∑ i, y i ^ 2))
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hPi.le, smul_eq_mul] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [radiusSq, he, div_eq_inv_mul]
  have h2 : ∫ y : Fin 3 → ℝ, F √(∑ i, y i ^ 2) = ∫ z : EuclideanSpace ℝ (Fin 3), F ‖z‖ := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      (fun y => F √(∑ i, y i ^ 2))
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rfl
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal, (by positivity : 0 ≤ Real.pi * 4 / 3)]
  rw [h1, h2, integral_fun_norm_addHaar volume F, hball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- Radial integrals that stop at `ρ = 1`. -/
theorem integral_Ioi_eq {p q : ℝ → ℝ} (h1 : ∀ r, 1 < r → p r = 0) (h2 : ∀ r, 0 < r → r ≤ 1 → p r = q r) :
    ∫ r in Set.Ioi (0 : ℝ), p r = ∫ r in (0 : ℝ)..1, q r := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← setIntegral_congr_fun measurableSet_Ioc fun r (hr : r ∈ Set.Ioc (0 : ℝ) 1) => h2 r hr.1 hr.2]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Set.Ioc_subset_Ioi_self fun r hr => h1 r ?_
  by_contra h
  exact hr.2 ⟨hr.1, not_lt.1 h⟩

/-! ## B. The profile -/

variable (T : HarmonicTrap 3) (g μ : ℝ)

/-- The trap potential `V = ½ m ∑ ωᵢ² xᵢ²`. -/
noncomputable def potential (x : Fin 3 → ℝ) : ℝ := T.m / 2 * ∑ i, T.ω i ^ 2 * x i ^ 2

/-- The Thomas-Fermi density `max 0 (μ - V) / g`. -/
noncomputable def density (x : Fin 3 → ℝ) : ℝ := max 0 (μ - potential T x) / g

/-- Half length of the cloud along axis `i`, `Rᵢ = √(2μ/m) / ωᵢ`. -/
noncomputable def radius (i : Fin 3) : ℝ := √(2 * μ / T.m) / T.ω i

theorem potential_nonneg (x : Fin 3 → ℝ) : 0 ≤ potential T x :=
  mul_nonneg (div_nonneg T.hm.le zero_le_two)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

variable {g μ}

theorem density_nonneg (hg : 0 < g) (x : Fin 3 → ℝ) : 0 ≤ density T g μ x :=
  div_nonneg (le_max_left _ _) hg.le

/-- **Local balance**: inside the cloud trap and interaction energy add up to `μ`. -/
theorem potential_add_density (hg : 0 < g) {x : Fin 3 → ℝ} (hx : potential T x ≤ μ) :
    potential T x + g * density T g μ x = μ := by
  rw [density, max_eq_right (sub_nonneg.2 hx)]; field_simp; ring

/-- Outside the surface `V = μ` there are no atoms. -/
theorem density_eq_zero {x : Fin 3 → ℝ} (hx : μ ≤ potential T x) : density T g μ x = 0 := by
  rw [density, max_eq_left (sub_nonpos.2 hx), zero_div]

theorem radius_pos (hμ : 0 < μ) (i : Fin 3) : 0 < radius T μ i :=
  div_pos (Real.sqrt_pos.2 (div_pos (by linarith) T.hm)) (T.hω i)

/-- `V = μ ρ²`, so the edge is the ellipsoid with half axes `Rᵢ`. -/
theorem potential_eq (hμ : 0 < μ) (x : Fin 3 → ℝ) :
    potential T x = μ * radiusSq (radius T μ) x := by
  have hm := T.hm
  have h : ∀ i, (x i / radius T μ i) ^ 2 = T.m / (2 * μ) * (T.ω i ^ 2 * x i ^ 2) := by
    intro i
    have hi := (T.hω i).ne'
    rw [radius, div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [potential, radiusSq, sum_congr rfl fun i _ => h i, ← mul_sum]
  field_simp

theorem density_eq (hμ : 0 < μ) (x : Fin 3 → ℝ) :
    density T g μ x = μ / g * max 0 (1 - √(radiusSq (radius T μ) x) ^ 2) := by
  have h : max 0 (μ * (1 - radiusSq (radius T μ) x)) =
      μ * max 0 (1 - radiusSq (radius T μ) x) := by
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero]
  rw [density, potential_eq T hμ, Real.sq_sqrt (radiusSq_nonneg _ _),
    show μ - μ * radiusSq (radius T μ) x = μ * (1 - radiusSq (radius T μ) x) by ring, h]
  ring

/-- **Number of atoms**: `N = (8π/15) (μ/g) R₁R₂R₃`. -/
theorem integral_density (hμ : 0 < μ) :
    ∫ x, density T g μ x =
      8 * Real.pi / 15 * (μ / g) * (radius T μ 0 * radius T μ 1 * radius T μ 2) := by
  simp only [density_eq T hμ]
  rw [integral_ellipsoid (radius_pos T hμ) fun r => μ / g * max 0 (1 - r ^ 2),
    integral_Ioi_eq (q := fun r => μ / g * (r ^ 2 - r ^ 4))]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp),
      integral_pow, integral_pow]
    norm_num; ring
  · intro r hr; rw [max_eq_left (by nlinarith)]; ring
  · intro r h0 h1; rw [max_eq_right (by nlinarith)]; ring

/-- `∫ n² = (32π/105) (μ/g)² R₁R₂R₃`. -/
theorem integral_density_sq (hμ : 0 < μ) :
    ∫ x, density T g μ x ^ 2 =
      32 * Real.pi / 105 * (μ / g) ^ 2 * (radius T μ 0 * radius T μ 1 * radius T μ 2) := by
  simp only [density_eq T hμ]
  rw [integral_ellipsoid (radius_pos T hμ) fun r => (μ / g * max 0 (1 - r ^ 2)) ^ 2,
    integral_Ioi_eq (q := fun r => (μ / g) ^ 2 * (r ^ 2 - 2 * r ^ 4 + r ^ 6))]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by
        apply Continuous.intervalIntegrable; fun_prop) (by simp),
      intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num; ring
  · intro r hr; rw [max_eq_left (by nlinarith)]; ring
  · intro r h0 h1; rw [max_eq_right (by nlinarith)]; ring

/-- `∫ V n = (8π/35) (μ²/g) R₁R₂R₃`. -/
theorem integral_potential_mul_density (hμ : 0 < μ) :
    ∫ x, potential T x * density T g μ x =
      8 * Real.pi / 35 * (μ ^ 2 / g) * (radius T μ 0 * radius T μ 1 * radius T μ 2) := by
  have h : ∀ x, potential T x * density T g μ x =
      μ * √(radiusSq (radius T μ) x) ^ 2 *
        (μ / g * max 0 (1 - √(radiusSq (radius T μ) x) ^ 2)) := fun x => by
    rw [density_eq T hμ, potential_eq T hμ, Real.sq_sqrt (radiusSq_nonneg _ _)]
  simp only [h]
  rw [integral_ellipsoid (radius_pos T hμ) fun r => μ * r ^ 2 * (μ / g * max 0 (1 - r ^ 2)),
    integral_Ioi_eq (q := fun r => μ ^ 2 / g * (r ^ 4 - r ^ 6))]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp),
      integral_pow, integral_pow]
    norm_num; ring
  · intro r hr; rw [max_eq_left (by nlinarith)]; ring
  · intro r h0 h1; rw [max_eq_right (by nlinarith)]; ring

/-! ## C. Energy -/

/-- The energy without its kinetic term, `𝓔[n] = ∫ (V n + ½ g n²)`. -/
noncomputable def energy (g : ℝ) (n : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x, (potential T x * n x + g / 2 * n x ^ 2)

theorem integrable_density (hg : 0 < g) (hμ : 0 < μ) : Integrable (density T g μ) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_density T hμ]
  have h0 := radius_pos T hμ 0
  have h1 := radius_pos T hμ 1
  have h2 := radius_pos T hμ 2
  have := Real.pi_pos
  positivity

theorem integrable_density_sq (hg : 0 < g) (hμ : 0 < μ) :
    Integrable fun x => density T g μ x ^ 2 := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_density_sq T hμ]
  have h0 := radius_pos T hμ 0
  have h1 := radius_pos T hμ 1
  have h2 := radius_pos T hμ 2
  have := Real.pi_pos
  positivity

theorem integrable_potential_mul_density (hg : 0 < g) (hμ : 0 < μ) :
    Integrable fun x => potential T x * density T g μ x := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_potential_mul_density T hμ]
  have h0 := radius_pos T hμ 0
  have h1 := radius_pos T hμ 1
  have h2 := radius_pos T hμ 2
  have := Real.pi_pos
  positivity

/-- **Energy of the cloud**: `𝓔 = (5/7) μ N`. -/
theorem energy_density (hg : 0 < g) (hμ : 0 < μ) :
    energy T g (density T g μ) = 5 / 7 * μ * ∫ x, density T g μ x := by
  rw [energy, integral_add (integrable_potential_mul_density T hg hμ)
    ((integrable_density_sq T hg hμ).const_mul _), integral_const_mul,
    integral_potential_mul_density T hμ, integral_density_sq T hμ, integral_density T hμ]
  field_simp
  ring

/-- Trap energy is `(3/7) μ N`, interaction energy `(2/7) μ N`. -/
theorem energy_parts (hg : 0 < g) (hμ : 0 < μ) :
    ∫ x, potential T x * density T g μ x = 3 / 7 * μ * ∫ x, density T g μ x ∧
      g / 2 * ∫ x, density T g μ x ^ 2 = 2 / 7 * μ * ∫ x, density T g μ x := by
  rw [integral_potential_mul_density T hμ, integral_density_sq T hμ, integral_density T hμ]
  constructor <;> (field_simp; ring)

private theorem integrable_sub_sq {X : Type*} [MeasurableSpace X] {ν : Measure X} {n t : X → ℝ}
    (h1 : Integrable n ν) (h2 : Integrable (fun x => n x ^ 2) ν) (i1 : Integrable t ν)
    (i2 : Integrable (fun x => t x ^ 2) ν) : Integrable (fun x => (n x - t x) ^ 2) ν := by
  refine ((h2.add i2).const_mul 2).mono' ((h1.sub i1).aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (n x + t x)]

/-- Integrated form of the pointwise inequality used in `energy_ge`. -/
private theorem integral_bound {X : Type*} [MeasurableSpace X] {ν : Measure X} {V n t : X → ℝ}
    {g μ : ℝ} (h1 : Integrable n ν) (h2 : Integrable (fun x => n x ^ 2) ν)
    (hV : Integrable (fun x => V x * n x) ν) (i1 : Integrable t ν)
    (i2 : Integrable (fun x => t x ^ 2) ν) (i3 : Integrable (fun x => V x * t x) ν)
    (hN : ∫ x, n x ∂ν = ∫ x, t x ∂ν)
    (hpt : ∀ x, V x * t x + g / 2 * t x ^ 2 + (μ * (n x - t x) + g / 2 * (n x - t x) ^ 2) ≤
      V x * n x + g / 2 * n x ^ 2) :
    ∫ x, (V x * t x + g / 2 * t x ^ 2) ∂ν + g / 2 * ∫ x, (n x - t x) ^ 2 ∂ν ≤
      ∫ x, (V x * n x + g / 2 * n x ^ 2) ∂ν := by
  have iE : Integrable (fun x => V x * t x + g / 2 * t x ^ 2) ν := i3.add (i2.const_mul (g / 2))
  have iE' : Integrable (fun x => V x * n x + g / 2 * n x ^ 2) ν := hV.add (h2.const_mul (g / 2))
  have iN : Integrable (fun x => μ * (n x - t x)) ν := (h1.sub i1).const_mul μ
  have iS : Integrable (fun x => g / 2 * (n x - t x) ^ 2) ν :=
    (integrable_sub_sq h1 h2 i1 i2).const_mul (g / 2)
  have iR : Integrable (fun x => μ * (n x - t x) + g / 2 * (n x - t x) ^ 2) ν := iN.add iS
  have hz : ∫ x, μ * (n x - t x) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub h1 i1, hN, sub_self, mul_zero]
  have e2 := integral_add iN iS
  have e1 := integral_add iE iR
  have h := integral_mono (iE.add iR) iE' hpt
  rw [hz, zero_add, integral_const_mul] at e2
  rw [← e2]
  exact e1.symm.le.trans h

/-- **The Thomas-Fermi density has the lowest energy.** Let `n ≥ 0` hold the same number of atoms.
Then `𝓔[n] ≥ 𝓔[n_TF] + ½ g ∫ (n - n_TF)²`. -/
theorem energy_ge (hg : 0 < g) (hμ : 0 < μ) {n : (Fin 3 → ℝ) → ℝ} (hn : ∀ x, 0 ≤ n x)
    (h1 : Integrable n) (h2 : Integrable fun x => n x ^ 2)
    (hV : Integrable fun x => potential T x * n x) (hN : ∫ x, n x = ∫ x, density T g μ x) :
    energy T g (density T g μ) + g / 2 * ∫ x, (n x - density T g μ x) ^ 2 ≤ energy T g n := by
  refine integral_bound (μ := μ) h1 h2 hV (integrable_density T hg hμ)
    (integrable_density_sq T hg hμ) (integrable_potential_mul_density T hg hμ) hN fun x => ?_
  rcases le_total (potential T x) μ with h | h
  · have hb : potential T x = μ - g * density T g μ x := by
      linarith [potential_add_density T hg h]
    rw [hb]; apply le_of_eq; ring
  · rw [density_eq_zero T h]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (hn x)]

/-- **It is the only one**: a density with the same number of atoms and no more energy is the
Thomas-Fermi density almost everywhere. -/
theorem ae_eq_of_energy_le (hg : 0 < g) (hμ : 0 < μ) {n : (Fin 3 → ℝ) → ℝ} (hn : ∀ x, 0 ≤ n x)
    (h1 : Integrable n) (h2 : Integrable fun x => n x ^ 2)
    (hV : Integrable fun x => potential T x * n x) (hN : ∫ x, n x = ∫ x, density T g μ x)
    (hE : energy T g n ≤ energy T g (density T g μ)) : n =ᵐ[volume] density T g μ := by
  have h := energy_ge T hg hμ hn h1 h2 hV hN
  have h0 : 0 ≤ ∫ x, (n x - density T g μ x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hz : ∫ x, (n x - density T g μ x) ^ 2 = 0 := by nlinarith
  have hsq := integrable_sub_sq h1 h2 (integrable_density T hg hμ) (integrable_density_sq T hg hμ)
  have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq).1 hz
  filter_upwards [h3] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

/-! ## D. The chemical potential from the number of atoms -/

/-- Contact interaction for scattering length `a`: `g = 4πħ²a/m`. It is derived from two atoms with
a short-range potential in `Scattering/Coupling.lean` and `Scattering/PairLevels.lean`. -/
noncomputable def coupling (a : ℝ) : ℝ := 4 * Real.pi * ℏ ^ 2 * a / T.m

/-- `(2μ)⁵ = (15 N a)² ħ⁴ m (ω₁ω₂ω₃)²`, with no roots. -/
theorem chemicalPotential_pow {a : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    (2 * μ) ^ 5 = (15 * (∫ x, density T (coupling T a) μ x) * a) ^ 2 * ℏ ^ 4 * T.m *
      (T.ω 0 * T.ω 1 * T.ω 2) ^ 2 := by
  have hm := T.hm
  have h0 := T.hω 0
  have h1 := T.hω 1
  have h2 := T.hω 2
  have hh := ℏ_pos
  have hπ := Real.pi_pos
  have hs : √(2 * μ / T.m) ^ 2 = 2 * μ / T.m := Real.sq_sqrt (by positivity)
  rw [integral_density T hμ]
  simp only [radius, coupling]
  set s := √(2 * μ / T.m)
  have e : 15 * (8 * Real.pi / 15 * (μ / (4 * Real.pi * ℏ ^ 2 * a / T.m)) *
      (s / T.ω 0 * (s / T.ω 1) * (s / T.ω 2))) * a =
      2 * μ * T.m / ℏ ^ 2 * (s ^ 2 * s) / (T.ω 0 * T.ω 1 * T.ω 2) := by field_simp; ring
  have e3 : (s ^ 2 * s) ^ 2 = (2 * μ / T.m) ^ 3 := by rw [← hs]; ring
  rw [e, div_pow, mul_pow (2 * μ * T.m / ℏ ^ 2) (s ^ 2 * s), e3]
  field_simp

/-- **Chemical potential of the cloud**: `μ = (ħω̄/2) (15 N a / a_ho)^{2/5}`, where
`ω̄ = (ω₁ω₂ω₃)^{1/3}` and `a_ho = √(ħ/mω̄)`. -/
theorem chemicalPotential_eq {a : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    let ωbar := (T.ω 0 * T.ω 1 * T.ω 2) ^ ((3 : ℝ)⁻¹)
    let aho := √(ℏ / (T.m * ωbar))
    μ = ℏ * ωbar / 2 *
      (15 * (∫ x, density T (coupling T a) μ x) * a / aho) ^ ((2 : ℝ) / 5) := by
  intro w aho
  have hm := T.hm
  have hh := ℏ_pos
  have hO : 0 < T.ω 0 * T.ω 1 * T.ω 2 := mul_pos (mul_pos (T.hω 0) (T.hω 1)) (T.hω 2)
  have hw : 0 < w := Real.rpow_pos_of_pos hO _
  have hw3 : w ^ 3 = T.ω 0 * T.ω 1 * T.ω 2 := by
    have := Real.rpow_inv_natCast_pow hO.le (n := 3) (by norm_num)
    simpa [w] using this
  have hN : 0 < ∫ x, density T (coupling T a) μ x := by
    rw [integral_density T hμ, coupling]
    have h0 := radius_pos T hμ 0
    have h1 := radius_pos T hμ 1
    have h2 := radius_pos T hμ 2
    have := Real.pi_pos
    positivity
  have haho : 0 < aho := Real.sqrt_pos.2 (by positivity)
  have haho2 : aho ^ 2 = ℏ / (T.m * w) := Real.sq_sqrt (by positivity)
  have hp := chemicalPotential_pow T ha hμ
  set N := ∫ x, density T (coupling T a) μ x
  have h5 : (2 * μ / (ℏ * w)) ^ 5 = (15 * N * a / aho) ^ 2 := by
    rw [div_pow, div_pow (15 * N * a), haho2, hp, ← hw3]
    field_simp
  have hx : 0 < 15 * N * a / aho := by positivity
  have h6 : (15 * N * a / aho) ^ ((2 : ℝ) / 5) = 2 * μ / (ℏ * w) := by
    rw [show (2 : ℝ) / 5 = 2 * (5 : ℝ)⁻¹ by norm_num, Real.rpow_mul hx.le, Real.rpow_ofNat, ← h5]
    have := Real.pow_rpow_inv_natCast (show 0 ≤ 2 * μ / (ℏ * w) by positivity) (n := 5) (by norm_num)
    simpa using this
  rw [h6]
  field_simp

end PhyslibColdAtoms.ThomasFermi
