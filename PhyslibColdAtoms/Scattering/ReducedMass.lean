/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PhyslibColdAtoms.Scattering.PairLevels

/-!
# Two atoms of different mass

## Overview

Two atoms with masses `m₁` and `m₂` interact through `V(|x₁ - x₂|)`. In the coordinates
`X = (m₁x₁ + m₂x₂)/M` (centre of mass, `M = m₁ + m₂`) and `x = x₁ - x₂` the kinetic energy splits
into that of a free particle of mass `M` and that of one particle of the reduced mass
`m_r = m₁m₂/M`. The interaction only concerns the second.

For equal masses `m_r = m/2`. So everything in this folder that is written for two atoms of mass `m`
holds for two different atoms with `m` replaced by `2m_r`. The potential enters as
`U = 2m_r V/ħ²`, and the coupling becomes `g = 2πħ²a/m_r`.

## Key results

* `kinetic_eq`, `momentum_eq` : `p₁²/2m₁ + p₂²/2m₂ = P²/2M + p²/2m_r`.
* `laplacian_separation` : **the same for waves**, for every wave of two atoms that is twice
  differentiable, in any dimension: `Δ₁/m₁ + Δ₂/m₂ = Δ_X/M + Δ_x/m_r`.
* `schroedinger_product` : a centre-of-mass wave times a relative wave solves the equation of two
  atoms, and the energies add up.
* `ShortRange.two_species_equation` : the wave `e^{iK·X} u(r)/r` of a pair that moves with total
  momentum `ħK` has the energy `ħ²K²/2M + ħ²k²/2m_r`.
* `speciesCoupling`, `ShortRange.integral_speciesPotential_mul_pairWave`,
  `ShortRange.flux_pairWave_species`, `ShortRange.tendsto_speciesCoupling_born`,
  `ShortRange.tendsto_species_energy_sub_contact` : **the coupling is `2πħ²a/m_r`**, by the
  same two ways as for equal masses.
* `speciesCoupling_self`, `ShortRange.speciesPotential_self` : equal masses give back `4πħ²a/m` and
  the potential used before.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter Constants InnerProductSpace Laplacian
open scoped Topology

/-! ## A. The reduced mass -/

/-- The reduced mass `m₁m₂/(m₁ + m₂)`. -/
noncomputable def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

lemma reducedMass_comm (m₁ m₂ : ℝ) : reducedMass m₁ m₂ = reducedMass m₂ m₁ := by
  rw [reducedMass, reducedMass, mul_comm, add_comm]

/-- For equal masses `2m_r = m`. -/
@[simp] lemma two_mul_reducedMass_self (m : ℝ) : 2 * reducedMass m m = m := by
  rcases eq_or_ne m 0 with rfl | h
  · simp [reducedMass]
  · rw [reducedMass]; field_simp; ring

section Positive

variable {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
include h₁ h₂

lemma reducedMass_pos : 0 < reducedMass m₁ m₂ := by rw [reducedMass]; positivity

/-- `1/m_r = 1/m₁ + 1/m₂`. -/
lemma inv_reducedMass : (reducedMass m₁ m₂)⁻¹ = m₁⁻¹ + m₂⁻¹ := by
  rw [reducedMass]; field_simp; ring

/-- The reduced mass is smaller than either mass. -/
lemma reducedMass_lt_left : reducedMass m₁ m₂ < m₁ := by
  rw [reducedMass, div_lt_iff₀ (by positivity)]; nlinarith [mul_pos h₁ h₁]

/-- It is at least half of the smaller mass, with equality for equal masses. -/
lemma min_le_two_mul_reducedMass : min m₁ m₂ ≤ 2 * reducedMass m₁ m₂ := by
  rw [reducedMass, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  rcases le_total m₁ m₂ with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- A heavier partner gives a larger reduced mass. -/
lemma reducedMass_lt_of_lt {m₃ : ℝ} (h : m₂ < m₃) : reducedMass m₁ m₂ < reducedMass m₁ m₃ := by
  have h₃ := h₂.trans h
  rw [reducedMass, reducedMass, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos h₁ h₁) (sub_pos.2 h)]

end Positive

/-! ## B. Centre of mass and relative motion, classically -/

section Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centre of mass. -/
noncomputable def centre (m₁ m₂ : ℝ) (x₁ x₂ : E) : E :=
  (m₁ / (m₁ + m₂)) • x₁ + (m₂ / (m₁ + m₂)) • x₂

/-- Atom one seen from the centre of mass. -/
lemma sub_centre_left {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ : E) :
    x₁ - centre m₁ m₂ x₁ x₂ = (m₂ / (m₁ + m₂)) • (x₁ - x₂) := by
  rw [centre]
  match_scalars <;> field_simp
  ring

/-- Atom two seen from the centre of mass, on the opposite side. -/
lemma sub_centre_right {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (x₁ x₂ : E) :
    x₂ - centre m₁ m₂ x₁ x₂ = -((m₁ / (m₁ + m₂)) • (x₁ - x₂)) := by
  rw [centre]
  match_scalars <;> field_simp
  ring

/-- Exchange of two atoms of equal mass leaves the centre of mass alone. -/
lemma centre_swap (m : ℝ) (x₁ x₂ : E) : centre m m x₂ x₁ = centre m m x₁ x₂ := add_comm _ _

/-- **Kinetic energy splits**: `½m₁v₁² + ½m₂v₂² = ½MV² + ½m_r v²`. -/
theorem kinetic_eq {m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0) (v₁ v₂ : E) :
    m₁ / 2 * ‖v₁‖ ^ 2 + m₂ / 2 * ‖v₂‖ ^ 2 =
      (m₁ + m₂) / 2 * ‖centre m₁ m₂ v₁ v₂‖ ^ 2 + reducedMass m₁ m₂ / 2 * ‖v₁ - v₂‖ ^ 2 := by
  rw [centre, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    reducedMass]
  field_simp
  ring

/-- The momentum of the relative motion, `m_r(v₁ - v₂) = (m₂p₁ - m₁p₂)/M`. -/
theorem momentum_eq (m₁ m₂ : ℝ) (v₁ v₂ : E) :
    reducedMass m₁ m₂ • (v₁ - v₂) =
      (m₂ / (m₁ + m₂)) • (m₁ • v₁) - (m₁ / (m₁ + m₂)) • (m₂ • v₂) := by
  rw [reducedMass]
  match_scalars <;> ring

end Classical

/-! ## C. Functions that are twice differentiable at a point -/

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is differentiable near `x` and its derivative is differentiable at `x`. This is less than
two continuous derivatives, so it covers a radial wave at a point where the potential is only
continuous there. -/
structure TwiceDiffAt (f : E → F) (x : E) : Prop where
  near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y
  fderiv : DifferentiableAt ℝ (fderiv ℝ f) x

lemma _root_.ContDiffAt.twiceDiffAt {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    TwiceDiffAt f x where
  near := (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)
  fderiv := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

namespace TwiceDiffAt

variable {A : E →L[ℝ] G} {c : G} {Φ : G → F} {x : E}

lemma fderiv_affine (h : TwiceDiffAt Φ (A x + c)) :
    (_root_.fderiv ℝ fun y => Φ (A y + c)) =ᶠ[𝓝 x]
      fun y => (_root_.fderiv ℝ Φ (A y + c)).comp A := by
  have hc : ContinuousAt (fun y => A y + c) x := (A.continuous.add continuous_const).continuousAt
  filter_upwards [hc.eventually h.near] with y hy
  exact (hy.hasFDerivAt.comp y (A.hasFDerivAt.add_const c)).fderiv

/-- An affine change of variables keeps the property. -/
lemma affine (h : TwiceDiffAt Φ (A x + c)) : TwiceDiffAt (fun y => Φ (A y + c)) x where
  near := by
    have hc : ContinuousAt (fun y => A y + c) x := (A.continuous.add continuous_const).continuousAt
    filter_upwards [hc.eventually h.near] with y hy
    exact (hy.hasFDerivAt.comp y (A.hasFDerivAt.add_const c)).differentiableAt
  fderiv := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h.fderiv_affine
    exact ((h.fderiv.hasFDerivAt.comp x (A.hasFDerivAt.add_const c)).clm_comp
      (hasFDerivAt_const A x)).differentiableAt

/-- Second derivatives after an affine change of variables. -/
lemma fderiv_fderiv_affine (h : TwiceDiffAt Φ (A x + c)) (v w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ fun y => Φ (A y + c)) x v w =
      _root_.fderiv ℝ (_root_.fderiv ℝ Φ) (A x + c) (A v) (A w) := by
  have hd : HasFDerivAt (fun y => (_root_.fderiv ℝ Φ (A y + c)).comp A) _ x :=
    (h.fderiv.hasFDerivAt.comp x (A.hasFDerivAt.add_const c)).clm_comp (hasFDerivAt_const A x)
  rw [h.fderiv_affine.fderiv_eq, hd.fderiv]
  simp

lemma mul {f g : E → ℂ} (hf : TwiceDiffAt f x) (hg : TwiceDiffAt g x) :
    TwiceDiffAt (fun y => f y * g y) x where
  near := by filter_upwards [hf.near, hg.near] with y h1 h2 using h1.mul h2
  fderiv := by
    have e : (_root_.fderiv ℝ fun y => f y * g y) =ᶠ[𝓝 x]
        fun y => f y • _root_.fderiv ℝ g y + g y • _root_.fderiv ℝ f y := by
      filter_upwards [hf.near, hg.near] with y h1 h2
      exact (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    exact (hf.near.self_of_nhds.smul hg.fderiv).add (hg.near.self_of_nhds.smul hf.fderiv)

/-- Second derivative along a direction of a constant times a function. -/
lemma fderiv_fderiv_clm (L : F →L[ℝ] G) {f : E → F} (hf : TwiceDiffAt f x) (v w : E) :
    _root_.fderiv ℝ (_root_.fderiv ℝ fun y => L (f y)) x v w =
      L (_root_.fderiv ℝ (_root_.fderiv ℝ f) x v w) := by
  have e : (_root_.fderiv ℝ fun y => L (f y)) =ᶠ[𝓝 x] fun y => L.comp (_root_.fderiv ℝ f y) := by
    filter_upwards [hf.near] with y h1
    exact (L.hasFDerivAt.comp y h1.hasFDerivAt).fderiv
  rw [e.fderiv_eq, ((hasFDerivAt_const L x).clm_comp hf.fderiv.hasFDerivAt).fderiv]
  simp

lemma clm (L : F →L[ℝ] G) {f : E → F} (hf : TwiceDiffAt f x) :
    TwiceDiffAt (fun y => L (f y)) x where
  near := by
    filter_upwards [hf.near] with y h1 using (L.hasFDerivAt.comp y h1.hasFDerivAt).differentiableAt
  fderiv := by
    have e : (_root_.fderiv ℝ fun y => L (f y)) =ᶠ[𝓝 x] fun y => L.comp (_root_.fderiv ℝ f y) := by
      filter_upwards [hf.near] with y h1
      exact (L.hasFDerivAt.comp y h1.hasFDerivAt).fderiv
    have h2 := ((hasFDerivAt_const L x).clm_comp hf.fderiv.hasFDerivAt).differentiableAt
    exact h2.congr_of_eventuallyEq e

end TwiceDiffAt

end Calculus

/-! ## D. Centre of mass and relative motion of a wave -/

section Separation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma laplacian_eq_sum (f : E → F) (x : E) : (Δ f) x =
    ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply]

/-- A linear map can be taken out of the Laplacian. -/
lemma laplacian_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : E → F} {x : E} (hf : TwiceDiffAt f x) : (Δ fun y => L (f y)) x = L ((Δ f) x) := by
  rw [laplacian_eq_sum, laplacian_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => hf.fderiv_fderiv_clm L _ _

/-- **Centre of mass and relative motion separate**, for every wave `Φ(X, x)` of two atoms that is
twice differentiable at the point, in any dimension: the kinetic energy
`Δ₁/m₁ + Δ₂/m₂` is `Δ_X/M + Δ_x/m_r`. -/
theorem laplacian_separation {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {Φ : E × E → F} {x₁ x₂ : E}
    (hΦ : TwiceDiffAt Φ (centre m₁ m₂ x₁ x₂, x₁ - x₂)) :
    m₁⁻¹ • (Δ fun y => Φ (centre m₁ m₂ y x₂, y - x₂)) x₁ +
        m₂⁻¹ • (Δ fun y => Φ (centre m₁ m₂ x₁ y, x₁ - y)) x₂ =
      (m₁ + m₂)⁻¹ • (Δ fun X => Φ (X, x₁ - x₂)) (centre m₁ m₂ x₁ x₂) +
        (reducedMass m₁ m₂)⁻¹ • (Δ fun x => Φ (centre m₁ m₂ x₁ x₂, x)) (x₁ - x₂) := by
  set α := m₁ / (m₁ + m₂)
  set β := m₂ / (m₁ + m₂)
  set X := centre m₁ m₂ x₁ x₂ with hX
  set B := fderiv ℝ (fderiv ℝ Φ) (X, x₁ - x₂) with hB
  -- the four affine maps
  have e1 : ∀ i, fderiv ℝ (fderiv ℝ fun y => Φ (centre m₁ m₂ y x₂, y - x₂)) x₁
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      B (α • stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i)
        (α • stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i) := fun i => by
    set A : E →L[ℝ] E × E := (α • ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)
    have hp : A x₁ + (β • x₂, -x₂) = (X, x₁ - x₂) := by
      simp [A, hX, centre, α, β, sub_eq_add_neg]
    have hf : (fun y => Φ (centre m₁ m₂ y x₂, y - x₂)) = fun y => Φ (A y + (β • x₂, -x₂)) := by
      ext y; simp [A, centre, α, β, sub_eq_add_neg]
    have h : TwiceDiffAt Φ (A x₁ + (β • x₂, -x₂)) := by rw [hp]; exact hΦ
    rw [hf, h.fderiv_fderiv_affine, hp]
    simp [A, hB]
  have e2 : ∀ i, fderiv ℝ (fderiv ℝ fun y => Φ (centre m₁ m₂ x₁ y, x₁ - y)) x₂
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      B (β • stdOrthonormalBasis ℝ E i, -stdOrthonormalBasis ℝ E i)
        (β • stdOrthonormalBasis ℝ E i, -stdOrthonormalBasis ℝ E i) := fun i => by
    set A : E →L[ℝ] E × E := (β • ContinuousLinearMap.id ℝ E).prod (-ContinuousLinearMap.id ℝ E)
    have hp : A x₂ + (α • x₁, x₁) = (X, x₁ - x₂) := by
      simp [A, hX, centre, α, β, sub_eq_add_neg, add_comm]
    have hf : (fun y => Φ (centre m₁ m₂ x₁ y, x₁ - y)) = fun y => Φ (A y + (α • x₁, x₁)) := by
      ext y; simp [A, centre, α, β, sub_eq_add_neg, add_comm]
    have h : TwiceDiffAt Φ (A x₂ + (α • x₁, x₁)) := by rw [hp]; exact hΦ
    rw [hf, h.fderiv_fderiv_affine, hp]
    simp [A, hB]
  have e3 : ∀ i, fderiv ℝ (fderiv ℝ fun Y => Φ (Y, x₁ - x₂)) X
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      B (stdOrthonormalBasis ℝ E i, 0) (stdOrthonormalBasis ℝ E i, 0) := fun i => by
    set A : E →L[ℝ] E × E := ContinuousLinearMap.inl ℝ E E
    have hp : ∀ Y, A Y + (0, x₁ - x₂) = (Y, x₁ - x₂) := fun Y => by simp [A]
    have h : TwiceDiffAt Φ (A X + (0, x₁ - x₂)) := by rw [hp]; exact hΦ
    have := h.fderiv_fderiv_affine (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
    simp only [hp] at this
    exact this
  have e4 : ∀ i, fderiv ℝ (fderiv ℝ fun x => Φ (X, x)) (x₁ - x₂)
      (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) =
      B (0, stdOrthonormalBasis ℝ E i) (0, stdOrthonormalBasis ℝ E i) := fun i => by
    set A : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
    have hp : ∀ x, A x + (X, 0) = (X, x) := fun x => by simp [A]
    have h : TwiceDiffAt Φ (A (x₁ - x₂) + (X, 0)) := by rw [hp]; exact hΦ
    have := h.fderiv_fderiv_affine (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
    simp only [hp] at this
    exact this
  rw [laplacian_eq_sum, laplacian_eq_sum, laplacian_eq_sum, laplacian_eq_sum]
  simp only [e1, e2, e3, e4, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set e := stdOrthonormalBasis ℝ E i
  have d1 : ((α • e, e) : E × E) = α • (e, 0) + (0, e) := by simp
  have d2 : ((β • e, -e) : E × E) = β • (e, 0) - (0, e) := by simp
  rw [d1, d2]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_add, smul_sub]
  have hM : m₁ + m₂ ≠ 0 := by positivity
  rw [inv_reducedMass h₁ h₂]
  simp only [α, β]
  match_scalars <;> field_simp <;> ring

/-- **Product waves of two atoms.** If `χ` solves the free equation for the mass `M` at the centre
of mass, and `ψ` the equation for the reduced mass with the potential energy `V` at the relative
position, then `χ(X) ψ(x)` solves the equation of the two atoms, with the sum of the energies. -/
theorem schroedinger_product {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) {ħ V Ec Er : ℝ}
    {χ ψ : E → ℂ} {x₁ x₂ : E} (hχ : TwiceDiffAt χ (centre m₁ m₂ x₁ x₂))
    (hψ : TwiceDiffAt ψ (x₁ - x₂))
    (eχ : -(ħ ^ 2 / (2 * (m₁ + m₂)) : ℝ) * (Δ χ) (centre m₁ m₂ x₁ x₂) =
      Ec * χ (centre m₁ m₂ x₁ x₂))
    (eψ : -(ħ ^ 2 / (2 * reducedMass m₁ m₂) : ℝ) * (Δ ψ) (x₁ - x₂) + V * ψ (x₁ - x₂) =
      Er * ψ (x₁ - x₂)) :
    -(ħ ^ 2 / (2 * m₁) : ℝ) * (Δ fun y => χ (centre m₁ m₂ y x₂) * ψ (y - x₂)) x₁ -
        (ħ ^ 2 / (2 * m₂) : ℝ) * (Δ fun y => χ (centre m₁ m₂ x₁ y) * ψ (x₁ - y)) x₂ +
        V * (χ (centre m₁ m₂ x₁ x₂) * ψ (x₁ - x₂)) =
      (Ec + Er : ℝ) * (χ (centre m₁ m₂ x₁ x₂) * ψ (x₁ - x₂)) := by
  set X := centre m₁ m₂ x₁ x₂
  have hΦ : TwiceDiffAt (fun z : E × E => χ z.1 * ψ z.2) (X, x₁ - x₂) := by
    refine TwiceDiffAt.mul ?_ ?_
    · have := TwiceDiffAt.affine (A := ContinuousLinearMap.fst ℝ E E) (c := 0) (Φ := χ)
        (x := (X, x₁ - x₂)) (by simpa using hχ)
      simpa using this
    · have := TwiceDiffAt.affine (A := ContinuousLinearMap.snd ℝ E E) (c := 0) (Φ := ψ)
        (x := (X, x₁ - x₂)) (by simpa using hψ)
      simpa using this
  have h := laplacian_separation h₁ h₂ hΦ
  simp only at h
  have l1 : (Δ fun Y => χ Y * ψ (x₁ - x₂)) X = (Δ χ) X * ψ (x₁ - x₂) :=
    laplacian_clm ((ContinuousLinearMap.mul ℝ ℂ).flip (ψ (x₁ - x₂))) hχ
  have l2 : (Δ fun x => χ X * ψ x) (x₁ - x₂) = χ X * (Δ ψ) (x₁ - x₂) :=
    laplacian_clm (ContinuousLinearMap.mul ℝ ℂ (χ X)) hψ
  rw [l1, l2] at h
  simp only [Complex.real_smul] at h
  have hm := reducedMass_pos h₁ h₂
  push_cast at h eχ eψ ⊢
  have c1 : (m₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have c2 : (m₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have c3 : (m₁ + m₂ : ℂ) ≠ 0 := by exact_mod_cast (add_pos h₁ h₂).ne'
  have c4 : (reducedMass m₁ m₂ : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  linear_combination (norm := skip) (-(ħ : ℂ) ^ 2 / 2) * h + ψ (x₁ - x₂) * eχ + χ X * eψ
  field_simp
  ring

/-- A plane wave `e^{iK·X}` has the Laplacian `-|K|² e^{iK·X}`. -/
theorem laplacian_planeWave (K X : E) :
    TwiceDiffAt (fun Y => Complex.exp (Complex.I * (inner ℝ K Y : ℝ))) X ∧
      (Δ fun Y => Complex.exp (Complex.I * (inner ℝ K Y : ℝ))) X =
        -(‖K‖ ^ 2 : ℝ) * Complex.exp (Complex.I * (inner ℝ K X : ℝ)) := by
  set f : E → ℂ := fun Y => Complex.exp (Complex.I * (inner ℝ K Y : ℝ))
  set L : E →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ K))
  have hL : ∀ v, L v = Complex.I * (inner ℝ K v : ℝ) := fun v => by simp [L]
  have d1 : ∀ Y, HasFDerivAt f (f Y • L) Y := fun Y => by
    have := (L.hasFDerivAt (x := Y)).cexp
    simpa only [hL] using this
  have d2 : fderiv ℝ f = fun Y => f Y • L := funext fun Y => (d1 Y).fderiv
  have d3 : HasFDerivAt (fun Y => f Y • L) ((f X • L).smulRight L) X := (d1 X).smul_const L
  refine ⟨⟨Eventually.of_forall fun Y => (d1 Y).differentiableAt, d2 ▸ d3.differentiableAt⟩, ?_⟩
  rw [laplacian_eq_sum, d2, d3.fderiv]
  have hs : ∑ i, (inner ℝ K (stdOrthonormalBasis ℝ E i)) ^ 2 = ‖K‖ ^ 2 := by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left K]
    simp
  rw [← hs]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, hL]
  linear_combination (f X * (inner ℝ K (stdOrthonormalBasis ℝ E i) : ℂ) ^ 2) * Complex.I_sq

end Separation

/-! ## E. The radial wave of two different atoms -/

/-- A function of the distance alone is twice differentiable where its radial part is. -/
lemma twiceDiffAt_radial {f f' : ℝ → ℝ} {f'' : ℝ} {x : Space3} (hx : x ≠ 0)
    (hf : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt f (f' r) r) (hf' : HasDerivAt f' f'' ‖x‖) :
    TwiceDiffAt (fun y : Space3 => f ‖y‖) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h0 : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y : Space3 => f ‖y‖)
      ((f' ‖y‖ * ‖y‖⁻¹) • innerSL ℝ y) y := by
    filter_upwards [continuous_norm.continuousAt.eventually hf, isOpen_ne.mem_nhds hx] with y hy hy0
    rw [mul_smul]
    exact hy.comp_hasFDerivAt y (hasFDerivAt_norm hy0)
  refine ⟨h0.mono fun y hy => hy.differentiableAt, ?_⟩
  have h2 : HasDerivAt (fun r => f' r * r⁻¹) (f'' * ‖x‖⁻¹ + f' ‖x‖ * -(‖x‖ ^ 2)⁻¹) ‖x‖ :=
    hf'.mul (hasDerivAt_inv hn)
  have h3 := h2.comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have h4 := h3.smul (innerSL ℝ (E := Space3)).hasFDerivAt (x := x)
  exact h4.differentiableAt.congr_of_eventuallyEq (h0.mono fun y hy => hy.fderiv)

/-- So is `u(|x|)/|x|` for a radial wave `u`, where the potential is continuous. -/
lemma twiceDiffAt_radialWave {W u p : ℝ → ℝ} {M : ℝ} (h : IsRadialWave W u p) (hW : BoundedBy W M)
    {x : Space3} (hx : x ≠ 0) (hc : ContinuousAt W ‖x‖) :
    TwiceDiffAt (fun y : Space3 => u ‖y‖ / ‖y‖) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  refine twiceDiffAt_radial (f := fun r => u r / r)
    (f' := fun r => (p r * r - u r * 1) / r ^ 2) hx ?_
    ((((h.hasDerivAt_slope hW hc).mul (hasDerivAt_id ‖x‖)).sub
      ((h.hasDerivAt ‖x‖).mul_const 1)).div (hasDerivAt_pow 2 ‖x‖) (pow_ne_zero 2 hn))
  filter_upwards [isOpen_ne.mem_nhds hn] with r hr
  exact (h.hasDerivAt r).div (hasDerivAt_id r) hr

namespace ShortRange

variable (S : ShortRange) (m₁ m₂ : ℝ)

/-- The potential energy `V = ħ²U/(2m_r)` of two different atoms at distance `r`. -/
noncomputable def speciesPotential (r : ℝ) : ℝ := ℏ ^ 2 / (2 * reducedMass m₁ m₂) * S.U r

lemma speciesPotential_eq : S.speciesPotential m₁ m₂ = S.potential (2 * reducedMass m₁ m₂) := rfl

/-- Equal masses give back the potential of two atoms of mass `m`. -/
@[simp] lemma speciesPotential_self (m : ℝ) : S.speciesPotential m m = S.potential m := by
  rw [speciesPotential_eq, two_mul_reducedMass_self]

/-- The wave `e^{iK·X} u(r)/r` of two atoms with total momentum `ħK` and no relative angular
momentum. -/
noncomputable def speciesWave (K : Space3) (k : ℝ) (x₁ x₂ : Space3) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ K (centre m₁ m₂ x₁ x₂) : ℝ)) *
    (S.u k ‖x₁ - x₂‖ / ‖x₁ - x₂‖ : ℝ)

/-- With the centre of mass at rest this is the wave used for equal masses. -/
lemma speciesWave_zero (k : ℝ) (x₁ x₂ : Space3) :
    S.speciesWave m₁ m₂ 0 k x₁ x₂ = S.twoAtomWave k x₁ x₂ := by
  simp [speciesWave, twoAtomWave]

variable {m₁ m₂}

/-- **The Schrödinger equation of two different atoms**, at every pair of positions outside the core
where `V` is continuous:
`(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = (ħ²K²/2M + ħ²k²/2m_r)Ψ`. -/
theorem two_species_equation (h₁ : 0 < m₁) (h₂ : 0 < m₂) (K : Space3) (k : ℝ) {x₁ x₂ : Space3}
    (hx : x₁ ≠ x₂) (hc : ContinuousAt S.U ‖x₁ - x₂‖) :
    -(ℏ ^ 2 / (2 * m₁) : ℝ) * (Δ fun y => S.speciesWave m₁ m₂ K k y x₂) x₁ -
        (ℏ ^ 2 / (2 * m₂) : ℝ) * (Δ fun y => S.speciesWave m₁ m₂ K k x₁ y) x₂ +
        S.speciesPotential m₁ m₂ ‖x₁ - x₂‖ * S.speciesWave m₁ m₂ K k x₁ x₂ =
      (ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)) + ℏ ^ 2 * k ^ 2 / (2 * reducedMass m₁ m₂) : ℝ) *
        S.speciesWave m₁ m₂ K k x₁ x₂ := by
  have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hc' : ContinuousAt (S.coeff k) ‖x₁ - x₂‖ := hc.sub continuousAt_const
  have hψ := twiceDiffAt_radialWave (S.isRadialWave k) (S.coeff_boundedBy k) hx' hc'
  have hm := (reducedMass_pos h₁ h₂).ne'
  have hM := (add_pos h₁ h₂).ne'
  have hψ' : TwiceDiffAt (fun y : Space3 => ((S.u k ‖y‖ / ‖y‖ : ℝ) : ℂ)) (x₁ - x₂) :=
    hψ.clm Complex.ofRealCLM
  simp only [speciesWave]
  refine schroedinger_product (ħ := (ℏ : ℝ)) (V := S.speciesPotential m₁ m₂ ‖x₁ - x₂‖)
    (Ec := ℏ ^ 2 * ‖K‖ ^ 2 / (2 * (m₁ + m₂)))
    (Er := ℏ ^ 2 * k ^ 2 / (2 * reducedMass m₁ m₂))
    (χ := fun X : Space3 => Complex.exp (Complex.I * (inner ℝ K X : ℝ)))
    (ψ := fun y : Space3 => ((S.u k ‖y‖ / ‖y‖ : ℝ) : ℂ))
    h₁ h₂ (laplacian_planeWave K _).1 hψ' ?_ ?_
  · rw [(laplacian_planeWave K _).2, ← mul_assoc]
    congr 1
    push_cast
    ring
  · have e : (Δ fun y : Space3 => ((S.u k ‖y‖ / ‖y‖ : ℝ) : ℂ)) (x₁ - x₂) =
        ((S.coeff k ‖x₁ - x₂‖ * (S.u k ‖x₁ - x₂‖ / ‖x₁ - x₂‖) : ℝ) : ℂ) := by
      rw [← laplacian_radialWave (S.isRadialWave k) (S.coeff_boundedBy k) hx' hc']
      exact laplacian_clm Complex.ofRealCLM hψ
    rw [e]
    norm_cast
    rw [speciesPotential, coeff]
    field_simp
    ring

end ShortRange

/-! ## F. The coupling -/

/-- The coupling of two different atoms with scattering length `a`: `g = 2πħ²a/m_r`. -/
noncomputable def speciesCoupling (m₁ m₂ a : ℝ) : ℝ :=
  2 * Real.pi * ℏ ^ 2 * a / reducedMass m₁ m₂

/-- It is `4πħ²a/m` with `2m_r` in the place of `m`. -/
lemma speciesCoupling_eq (m₁ m₂ a : ℝ) :
    speciesCoupling m₁ m₂ a = 4 * Real.pi * ℏ ^ 2 * a / (2 * reducedMass m₁ m₂) := by
  rw [speciesCoupling, ← mul_div_mul_left _ _ (two_ne_zero' ℝ)]
  congr 1
  ring

/-- **Equal masses give back `4πħ²a/m`.** -/
@[simp] theorem speciesCoupling_self (m a : ℝ) :
    speciesCoupling m m a = 4 * Real.pi * ℏ ^ 2 * a / m := by
  rw [speciesCoupling_eq, two_mul_reducedMass_self]

lemma speciesCoupling_comm (m₁ m₂ a : ℝ) : speciesCoupling m₁ m₂ a = speciesCoupling m₂ m₁ a := by
  rw [speciesCoupling, speciesCoupling, reducedMass_comm]

namespace ShortRange

variable (S : ShortRange) (m₁ m₂ : ℝ)

/-- **The coupling of two different atoms, first way**: without a core, `∫ V ψ₀ d³x = 2πħ²a/m_r`,
with `ψ₀` the zero-energy wave of the relative motion that is `1` far away. -/
theorem integral_speciesPotential_mul_pairWave (hc : S.core = 0) (hp : S.p 0 S.range ≠ 0) :
    ∫ x : Space3, S.speciesPotential m₁ m₂ ‖x‖ * S.pairWave ‖x‖ =
      speciesCoupling m₁ m₂ S.scatteringLength := by
  rw [speciesCoupling_eq]
  exact S.integral_potential_mul_pairWave hc hp

/-- With or without a core, `ħ²/2m_r` times the flux of the zero-energy wave through a sphere
outside the range is the same coupling. -/
theorem flux_pairWave_species (hp : S.p 0 S.range ≠ 0) {r : ℝ} (hr : S.range < r) :
    ∃ s, HasDerivAt S.pairWave s r ∧ ℏ ^ 2 / (2 * reducedMass m₁ m₂) * (4 * Real.pi * r ^ 2 * s) =
      speciesCoupling m₁ m₂ S.scatteringLength := by
  rw [speciesCoupling_eq]
  exact S.flux_pairWave (2 * reducedMass m₁ m₂) hp hr

variable {m₁ m₂} in
/-- For repulsion the bare potential overestimates the coupling. -/
theorem speciesCoupling_le_integral (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hc : S.core = 0)
    (hU : ∀ r, 0 ≤ r → 0 ≤ S.U r) :
    speciesCoupling m₁ m₂ S.scatteringLength ≤ ∫ x : Space3, S.speciesPotential m₁ m₂ ‖x‖ := by
  rw [speciesCoupling_eq]
  exact S.coupling_le_integral (mul_pos two_pos (reducedMass_pos h₁ h₂)) hc hU

/-- Born approximation: for the weak potential `lV` the coupling divided by `l` tends to
`∫ V d³x`. -/
theorem tendsto_speciesCoupling_born (hc : S.core = 0) :
    Tendsto (fun l => speciesCoupling m₁ m₂ (S.scale l).scatteringLength / l) (𝓝[≠] 0)
      (𝓝 (∫ x : Space3, S.speciesPotential m₁ m₂ ‖x‖)) := by
  simp only [speciesCoupling_eq]
  exact S.tendsto_coupling_born (2 * reducedMass m₁ m₂) hc

/-- **The coupling of two different atoms, second way**: when the relative wave vanishes at a large
distance `L`, the s-wave levels `ħ²k²/2m_r` shift by `g|φₙ(0)|²` up to terms smaller than `1/L³`,
with `g = 2πħ²a/m_r`, hard core or not. -/
theorem tendsto_species_energy_sub_contact (hp : S.p 0 S.range ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ → ℝ} (h1 : ∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1)
    (h0 : ∀ᶠ L in atTop, S.u (k L) L = 0) :
    Tendsto (fun L => L ^ 3 * (ℏ ^ 2 * k L ^ 2 / (2 * reducedMass m₁ m₂) -
      ℏ ^ 2 * (n * Real.pi / L) ^ 2 / (2 * reducedMass m₁ m₂) -
      contactEnergy (speciesCoupling m₁ m₂ S.scatteringLength) n L)) atTop (𝓝 0) := by
  rw [speciesCoupling_eq]
  exact S.tendsto_energy_sub_contact hp (2 * reducedMass m₁ m₂) hn h1 h0

/-- No other contact term does this. -/
theorem eq_speciesCoupling_of_tendsto (hp : S.p 0 S.range ≠ 0) {g : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {k : ℝ → ℝ} (h1 : ∀ᶠ L in atTop, |k L * L - n * Real.pi| ≤ 1)
    (h0 : ∀ᶠ L in atTop, S.u (k L) L = 0)
    (hg : Tendsto (fun L => L ^ 3 * (ℏ ^ 2 * k L ^ 2 / (2 * reducedMass m₁ m₂) -
      ℏ ^ 2 * (n * Real.pi / L) ^ 2 / (2 * reducedMass m₁ m₂) - contactEnergy g n L)) atTop
      (𝓝 0)) :
    g = speciesCoupling m₁ m₂ S.scatteringLength := by
  rw [speciesCoupling_eq]
  exact S.eq_coupling_of_tendsto hp (2 * reducedMass m₁ m₂) hn h1 h0 hg

end ShortRange

end PhyslibColdAtoms.Scattering
