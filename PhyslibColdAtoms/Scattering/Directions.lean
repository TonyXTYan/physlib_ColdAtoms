/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import PhyslibColdAtoms.Scattering.Halo

/-!
# How the atoms spread over the halo

## Overview

The conservation laws put the atoms on a sphere, the scattering amplitude `f(n)` says where on it:
the chance to leave in a small solid angle `dΩ` around `n` is `|f(n)|² dΩ/σ`. For pure s-wave
scattering `f` is one number, so the halo is filled evenly.

## Key results

* `solidAngle`, `solidAngle_univ` : the measure `dΩ` on the sphere, with total `4π`.
* `measurePreserving_turn`, `integral_turn` : it does not change under rotations and reflections.
* `integral_inner`, `integral_inner_mul_inner` : `∫ n·e dΩ = 0` and
  `∫ (n·e)(n·e') dΩ = (4π/3) e·e'`.
* `scattered_flux` : the wave `f e^{ikr}/r` carries `|f|² ħk/m_r` through every unit of solid
  angle, that is `|f|²` times the flux of the incoming wave.
* `haloMean` : the mean over the halo of a quantity that depends on the direction;
  `haloMean_sWave`, `haloFraction_sWave` : **for s-wave scattering it is the uniform mean over the
  sphere**, whatever the potential.
* `mean_velocity`, `mean_velocity_mul`, `mean_velocity_cross` : mean velocity `V`; the same spread
  `r²/3` along every axis; and the full anticorrelation `-r₁r₂/3` between the two atoms along the
  same axis, none between different axes.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Metric
open scoped Pointwise ComplexConjugate

/-! ## A. Solid angle -/

/-- A direction in space: a unit vector. -/
noncomputable abbrev Direction := sphere (0 : Space3) 1

/-- The solid angle `dΩ`. -/
noncomputable def solidAngle : Measure Direction := (volume : Measure Space3).toSphere

instance : IsFiniteMeasure solidAngle := by unfold solidAngle; infer_instance

/-- All directions together: `4π`. -/
theorem solidAngle_univ : solidAngle.real univ = 4 * Real.pi := by
  have hv : (volume : Measure Space3).real (ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  rw [solidAngle, Measure.toSphere_real_apply_univ, hv]
  simp only [finrank_euclideanSpace_fin]
  push_cast
  ring

lemma integrable_direction {F : Type*} [NormedAddCommGroup F] {g : Direction → F}
    (hg : Continuous g) : Integrable g solidAngle :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- A rotation or reflection of space, acting on directions. -/
noncomputable def turn (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : Direction) : Direction :=
  ⟨L n, by simp⟩

@[simp] lemma coe_turn (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : Direction) : (turn L n : Space3) = L n := rfl

lemma continuous_turn (L : Space3 ≃ₗᵢ[ℝ] Space3) : Continuous (turn L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

lemma turn_injective (L : Space3 ≃ₗᵢ[ℝ] Space3) : Function.Injective (turn L) := fun _ _ h =>
  Subtype.ext (L.injective (congrArg Subtype.val h))

lemma turn_symm (L : Space3 ≃ₗᵢ[ℝ] Space3) (n : Direction) : turn L (turn L.symm n) = n :=
  Subtype.ext (by simp)

/-- **The solid angle does not change under rotations and reflections.** -/
theorem measurePreserving_turn (L : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (turn L) solidAngle solidAngle := by
  refine ⟨(continuous_turn L).measurable, Measure.ext fun s hs => ?_⟩
  have hs' := (continuous_turn L).measurable hs
  rw [Measure.map_apply (continuous_turn L).measurable hs, solidAngle, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ hs']
  congr 1
  have e : Ioo (0 : ℝ) 1 • ((↑) '' (turn L ⁻¹' s) : Set Space3) =
      L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set Space3)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨turn L n, hn, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨n, hn, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨turn L.symm n, by rwa [mem_preimage, turn_symm], rfl⟩, L.injective ?_⟩
      simpa using h
  rw [e]
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

/-- Integrals over all directions do not change under rotations and reflections. -/
theorem integral_turn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (g : Direction → F) :
    ∫ n, g (turn L n) ∂solidAngle = ∫ n, g n ∂solidAngle :=
  (measurePreserving_turn L).integral_comp
    ((continuous_turn L).isClosedEmbedding (turn_injective L)).measurableEmbedding g

/-- The same for the opposite direction. -/
theorem integral_neg_direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Direction → F) : ∫ n, g (-n) ∂solidAngle = ∫ n, g n ∂solidAngle := by
  rw [← integral_turn (LinearIsometryEquiv.neg ℝ) g]
  congr 1

lemma continuous_inner_direction (e : Space3) :
    Continuous fun n : Direction => inner ℝ (n : Space3) e :=
  (continuous_subtype_val.inner continuous_const)

lemma integrable_inner_sq (e : Space3) :
    Integrable (fun n : Direction => inner ℝ (n : Space3) e ^ 2) solidAngle :=
  integrable_direction ((continuous_inner_direction e).pow 2)

/-- A quantity that changes sign with the direction has the mean zero. -/
theorem integral_of_odd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Direction → F}
    (hg : ∀ n, g (-n) = -g n) : ∫ n, g n ∂solidAngle = 0 := by
  have h := integral_neg_direction g
  simp only [hg, integral_neg] at h
  set I := ∫ n, g n ∂solidAngle
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel I
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `∫ n·e dΩ = 0`. -/
theorem integral_inner (e : Space3) : ∫ n : Direction, inner ℝ (n : Space3) e ∂solidAngle = 0 :=
  integral_of_odd fun n => by simp

/-- `∫ (n·e)² dΩ = (4π/3)|e|²`: every axis has the same share. -/
theorem integral_inner_sq (e : Space3) :
    ∫ n : Direction, inner ℝ (n : Space3) e ^ 2 ∂solidAngle = 4 * Real.pi / 3 * ‖e‖ ^ 2 := by
  -- all unit vectors give the same number
  have h1 : ∀ e f : Space3, ‖e‖ = ‖f‖ → ∫ n : Direction, inner ℝ (n : Space3) e ^ 2 ∂solidAngle =
      ∫ n : Direction, inner ℝ (n : Space3) f ^ 2 ∂solidAngle := fun e f hef => by
    set L : Space3 ≃ₗᵢ[ℝ] Space3 := (Submodule.span ℝ {e - f})ᗮ.reflection
    have hL : L e = f := Submodule.reflection_sub hef
    rw [← integral_turn L fun n : Direction => inner ℝ (n : Space3) f ^ 2]
    simp only [coe_turn, ← hL, LinearIsometryEquiv.inner_map_map]
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h2 : ∑ i, ∫ n : Direction, inner ℝ (n : Space3) (b i) ^ 2 ∂solidAngle = 4 * Real.pi := by
    rw [← integral_finsetSum _ fun i _ => integrable_inner_sq (b i), ← solidAngle_univ]
    have : ∀ n : Direction, ∑ i, inner ℝ (n : Space3) (b i) ^ 2 = 1 := fun n => by
      have := b.sum_sq_norm_inner_left (n : Space3)
      simp only [Real.norm_eq_abs, sq_abs] at this
      rw [this]; simp
    simp only [this]
    simp
  have h3 : ∀ i, ∫ n : Direction, inner ℝ (n : Space3) (b i) ^ 2 ∂solidAngle = 4 * Real.pi / 3 := by
    intro i
    have h := fun j => h1 (b j) (b i) (by rw [b.norm_eq_one, b.norm_eq_one])
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  rw [h1 e (‖e‖ • b 0) (by rw [norm_smul, b.norm_eq_one, norm_norm, mul_one])]
  simp only [real_inner_smul_right, mul_pow]
  rw [integral_const_mul, h3]
  ring

/-- **Different axes are uncorrelated**: `∫ (n·e)(n·e') dΩ = (4π/3) e·e'`. -/
theorem integral_inner_mul_inner (e e' : Space3) :
    ∫ n : Direction, inner ℝ (n : Space3) e * inner ℝ (n : Space3) e' ∂solidAngle =
      4 * Real.pi / 3 * inner ℝ e e' := by
  have h : ∀ n : Direction, inner ℝ (n : Space3) e * inner ℝ (n : Space3) e' =
      1 / 4 * (inner ℝ (n : Space3) (e + e') ^ 2 - inner ℝ (n : Space3) (e - e') ^ 2) := fun n => by
    rw [inner_add_right, inner_sub_right]; ring
  simp only [h]
  rw [integral_const_mul, integral_sub (integrable_inner_sq _) (integrable_inner_sq _),
    integral_inner_sq, integral_inner_sq, norm_add_sq_real, norm_sub_sq_real]
  ring

/-! ## B. From the amplitude to the number of atoms -/

/-- **Flux of the scattered wave**: `(ħ/m_r) Im(ψ* ∂ᵣψ)` of `ψ = f e^{ikr}/r` is
`(ħk/m_r)|f|²/r²`. Through the area `r²dΩ` this is `|f|²dΩ` times the flux `ħk/m_r` of an incoming
wave of size one, at every distance. -/
theorem scattered_flux (ħ μ k : ℝ) (f : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ∃ d : ℂ, HasDerivAt (fun r : ℝ => f * Complex.exp (Complex.I * (k * r : ℝ)) / r) d r ∧
      ħ / μ * (conj (f * Complex.exp (Complex.I * (k * r : ℝ)) / r) * d).im =
        ħ * k / μ * (‖f‖ ^ 2 / r ^ 2) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have d1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have d2 : HasDerivAt (fun r : ℝ => Complex.I * ((k * r : ℝ) : ℂ)) (Complex.I * (k * 1)) r := by
    have := (d1.const_mul (k : ℂ)).const_mul Complex.I
    simpa using this
  refine ⟨_, ((d2.cexp.const_mul f).div d1 hr'), ?_⟩
  set z := Complex.exp (Complex.I * ((k * r : ℝ) : ℂ)) with hz
  have hzz : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz, mul_comm,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have hff : conj f * f = (‖f‖ ^ 2 : ℝ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have e : conj (f * z / r) * ((f * (z * (Complex.I * (k * 1))) * r - f * z * 1) / (r : ℂ) ^ 2) =
      ((-(‖f‖ ^ 2 / r ^ 3) : ℝ) : ℂ) + ((k * (‖f‖ ^ 2 / r ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [map_div₀, map_mul, Complex.conj_ofReal]
    push_cast at hff ⊢
    field_simp
    linear_combination (Complex.I * k * r - 1) * (conj z * z * hff + (‖f‖ : ℂ) ^ 2 * hzz)
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
  ring

/-- The total cross-section `∫ |f(n)|² dΩ` of two distinguishable atoms. -/
noncomputable def totalCrossSection (f : Direction → ℂ) : ℝ := ∫ n, ‖f n‖ ^ 2 ∂solidAngle

/-- For an amplitude that is one number, `σ = 4π|f|²`. -/
theorem totalCrossSection_const (c : ℂ) :
    totalCrossSection (fun _ => c) = 4 * Real.pi * ‖c‖ ^ 2 := by
  rw [totalCrossSection, integral_const, solidAngle_univ, smul_eq_mul]

/-- The mean over the halo, `∫ g(n)|f(n)|² dΩ / σ`, of a quantity `g` that depends on the direction
`n` of the relative velocity. -/
noncomputable def haloMean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Direction → ℂ)
    (g : Direction → F) : F := (totalCrossSection f)⁻¹ • ∫ n, ‖f n‖ ^ 2 • g n ∂solidAngle

/-- **S-wave scattering fills the halo evenly**: the mean over the halo is the mean over the sphere,
whatever the potential, the energy and the masses. -/
theorem haloMean_sWave {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℂ} (hc : c ≠ 0)
    (g : Direction → F) :
    haloMean (fun _ => c) g = (4 * Real.pi)⁻¹ • ∫ n, g n ∂solidAngle := by
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  rw [haloMean, totalCrossSection_const, integral_smul, smul_smul]
  congr 1
  field_simp

/-- The share of the atoms in a set `A` of directions is its share of the solid angle. -/
theorem haloFraction_sWave {c : ℂ} (hc : c ≠ 0) {A : Set Direction} (hA : MeasurableSet A) :
    haloMean (fun _ => c) (A.indicator fun _ => (1 : ℝ)) = solidAngle.real A / (4 * Real.pi) := by
  rw [haloMean_sWave hc, integral_indicator_const _ hA, smul_eq_mul, smul_eq_mul, mul_one,
    inv_mul_eq_div]

/-- It has no preferred direction: turning the halo changes nothing. -/
theorem haloMean_turn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℂ} (hc : c ≠ 0)
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (g : Direction → F) :
    haloMean (fun _ => c) (fun n => g (turn L n)) = haloMean (fun _ => c) g := by
  rw [haloMean_sWave hc, haloMean_sWave hc, integral_turn]

/-! ## C. Velocities in an s-wave halo -/

section Velocities

variable (m₁ m₂ : ℝ) (v₁ v₂ : Space3)

/-- Velocities of the two atoms when the relative velocity points along `n`; by
`isElastic_iff_direction` these are all the elastic collisions. -/
noncomputable def haloVelocity (n : Direction) : Space3 × Space3 :=
  (centre m₁ m₂ v₁ v₂ + haloRadius m₁ m₂ v₁ v₂ • (n : Space3),
    centre m₁ m₂ v₁ v₂ - haloRadius m₂ m₁ v₂ v₁ • (n : Space3))

variable {m₁ m₂ v₁ v₂}

theorem isElastic_haloVelocity (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hv : v₁ ≠ v₂) (n : Direction) :
    IsElastic m₁ m₂ v₁ v₂ (haloVelocity m₁ m₂ v₁ v₂ n).1 (haloVelocity m₁ m₂ v₁ v₂ n).2 :=
  (isElastic_iff_direction h₁ h₂ hv).2 ⟨n, by simp, rfl, by
    rw [haloVelocity, haloRadius, haloRadius, norm_sub_rev v₂, add_comm m₂]⟩

variable (m₁ m₂ v₁ v₂) {c : ℂ} (hc : c ≠ 0) (e e' : Space3)
include hc

/-- The mean velocity of either species in an s-wave halo is that of the centre of mass. -/
theorem mean_velocity :
    haloMean (fun _ => c) (fun n => inner ℝ (haloVelocity m₁ m₂ v₁ v₂ n).1 e) =
        inner ℝ (centre m₁ m₂ v₁ v₂) e ∧
      haloMean (fun _ => c) (fun n => inner ℝ (haloVelocity m₁ m₂ v₁ v₂ n).2 e) =
        inner ℝ (centre m₁ m₂ v₁ v₂) e := by
  have hπ := Real.pi_pos
  have i1 := integrable_direction (continuous_inner_direction e)
  constructor <;> rw [haloMean_sWave hc]
  · simp only [haloVelocity, inner_add_left, real_inner_smul_left]
    rw [integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_inner,
      integral_const, solidAngle_univ]
    simp only [smul_eq_mul]
    field_simp
    ring
  · simp only [haloVelocity, inner_sub_left, real_inner_smul_left]
    rw [integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul, integral_inner,
      integral_const, solidAngle_univ]
    simp only [smul_eq_mul]
    field_simp
    ring

/-- **The same spread along every axis**: seen from the centre of mass, components of the velocity
of species one have the mean product `(r₁²/3) e·e'`. -/
theorem mean_velocity_mul :
    haloMean (fun _ => c) (fun n =>
      inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).1 - centre m₁ m₂ v₁ v₂) e *
        inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).1 - centre m₁ m₂ v₁ v₂) e') =
      haloRadius m₁ m₂ v₁ v₂ ^ 2 / 3 * inner ℝ e e' := by
  have hπ := Real.pi_pos
  rw [haloMean_sWave hc]
  have h : ∀ n : Direction, inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).1 - centre m₁ m₂ v₁ v₂) e *
      inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).1 - centre m₁ m₂ v₁ v₂) e' =
      haloRadius m₁ m₂ v₁ v₂ ^ 2 * (inner ℝ (n : Space3) e * inner ℝ (n : Space3) e') :=
    fun n => by
      simp only [haloVelocity, add_sub_cancel_left, real_inner_smul_left]; ring
  simp only [h]
  rw [integral_const_mul, integral_inner_mul_inner, smul_eq_mul]
  field_simp

/-- **The two atoms are fully anticorrelated along the same axis**, and not at all along different
ones: the mean product of a component of atom one and one of atom two is `-(r₁r₂/3) e·e'`. -/
theorem mean_velocity_cross :
    haloMean (fun _ => c) (fun n =>
      inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).1 - centre m₁ m₂ v₁ v₂) e *
        inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).2 - centre m₁ m₂ v₁ v₂) e') =
      -(haloRadius m₁ m₂ v₁ v₂ * haloRadius m₂ m₁ v₂ v₁ / 3 * inner ℝ e e') := by
  have hπ := Real.pi_pos
  rw [haloMean_sWave hc]
  have h : ∀ n : Direction, inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).1 - centre m₁ m₂ v₁ v₂) e *
      inner ℝ ((haloVelocity m₁ m₂ v₁ v₂ n).2 - centre m₁ m₂ v₁ v₂) e' =
      -(haloRadius m₁ m₂ v₁ v₂ * haloRadius m₂ m₁ v₂ v₁) *
        (inner ℝ (n : Space3) e * inner ℝ (n : Space3) e') := fun n => by
    simp only [haloVelocity, add_sub_cancel_left, sub_sub_cancel_left, real_inner_smul_left,
      inner_neg_left]
    ring
  simp only [h]
  rw [integral_const_mul, integral_inner_mul_inner, smul_eq_mul]
  field_simp

end Velocities

end PhyslibColdAtoms.Scattering
