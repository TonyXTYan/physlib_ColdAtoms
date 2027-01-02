/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.Collisions

/-!
# Unitary evolution of a mixture at fixed particle numbers

## Overview

A finite set of modes can still hold arbitrarily many bosons. On a subspace
with fixed particle numbers the Hamiltonian becomes a finite-dimensional
operator. Its exponential solves the Schrödinger equation with the original
creation and annihilation operators. Uniqueness follows on the full space
of finite linear combinations of kets by comparing two solutions there.

## Key results

* `onSector_apply` identifies the restricted Hamiltonian with the original
  ladder polynomial on every vector in the sector.
* `unitary_evolution` and `energy_const` give unitarity and conservation of energy.
* `existsUnique_wave` gives existence and uniqueness in algebraic Fock space.
* `populations_const` shows that every solution with the given initial state
  retains the two sharp particle numbers at every real time.
* `density_phase` evaluates an example in which every boson interacts equally
  with every fermion.

## Hypotheses

The two sets of modes are finite and the one-body and two-body matrices
are time-independent and Hermitian. They include boson–boson, boson–fermion
and fermion–fermion collisions. The Schrödinger equation requires `ħ ≠ 0`.
No limit in the number of modes or extension of the unbounded operators to
the Hilbert space completion is assumed or proved.
-/

namespace PhyslibColdAtoms.Mixtures.Coefficients

open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {B F : Type*} [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F]
  (V : Coefficients B F) {n m : ℕ}

/-- Restrict the full Hamiltonian to an invariant sector. The restriction is
continuous because the sector has finite dimension. -/
def onSector (n m : ℕ) : sector B F n m →L[ℂ] sector B F n m :=
  LinearMap.toContinuousLinearMap (V.hamiltonian.restrict fun _ hx => V.preserves hx)

/-- The action in Fock space is unchanged by restricting the domain. -/
theorem onSector_apply (v : sector B F n m) :
    (V.onSector n m v : Fock B F) = V.hamiltonian v := rfl

/-- On the sector the symmetric Hamiltonian is a bounded self-adjoint operator. -/
theorem selfAdjoint (hV : V.Hermitian) (n m : ℕ) : IsSelfAdjoint (V.onSector n m) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y => V.symmetric hV x y

/-- The propagator is unitary for all times. -/
theorem unitary_evolution (hV : V.Hermitian) (n m : ℕ) (ħ t : ℝ) :
    evol ħ (V.onSector n m) t ∈ unitary (sector B F n m →L[ℂ] sector B F n m) :=
  evol_mem_unitary ħ (V.selfAdjoint hV n m) t

/-- Sector evolution viewed in the full algebraic Fock space. -/
def wave (ħ : ℝ) (v : sector B F n m) (t : ℝ) : Fock B F :=
  evol ħ (V.onSector n m) t v

/-- The wave starts at the given vector. -/
@[simp] theorem wave_zero (ħ : ℝ) (v : sector B F n m) : V.wave ħ v 0 = v := by
  simp [wave]

/-- Norm conservation in the Fock inner product. -/
theorem norm_wave (hV : V.Hermitian) (ħ : ℝ) (v : sector B F n m) (t : ℝ) :
    ‖V.wave ħ v t‖ = ‖v‖ :=
  norm_evol_apply ħ (V.selfAdjoint hV n m) t v

/-- The mean energy of a unit vector, or the unnormalised quadratic form of
any vector, is constant for the full Hamiltonian. -/
theorem energy_const (hV : V.Hermitian) (ħ : ℝ) (v : sector B F n m) (t : ℝ) :
    ⟪V.wave ħ v t, V.hamiltonian (V.wave ħ v t)⟫_ℂ = ⟪(v : Fock B F), V.hamiltonian v⟫_ℂ :=
  expectation_hamiltonian_const ħ (V.selfAdjoint hV n m) v t

/-- The time-dependent Schrödinger equation `i ħ ψ' = H ψ` in algebraic Fock
space. This condition places no restriction on the support of the solution
apart from finiteness at each time. -/
def Solves (ħ : ℝ) (ψ : ℝ → Fock B F) : Prop :=
  ∀ t, ∃ w : Fock B F, HasDerivAt ψ w t ∧ (Complex.I * ħ) • w = V.hamiltonian (ψ t)

variable {ħ : ℝ}

/-- There is no residual term in Fock space. The derivative of the sector
solution satisfies the original Schrödinger equation there. -/
theorem wave_solves (hħ : ħ ≠ 0) (v : sector B F n m) : V.Solves ħ (V.wave ħ v) := by
  intro t
  obtain ⟨hd, he⟩ := schrodinger ħ (V.onSector n m) hħ v t
  let J := (sector B F n m).subtypeL
  exact ⟨_, (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    congrArg (fun y => J y) he⟩

/-- Two differentiable solutions with the same initial vector agree even if
neither is assumed to have constant populations. Symmetry on algebraic Fock
space suffices for this argument. -/
theorem unique (hV : V.Hermitian) (hħ : ħ ≠ 0) {ψ φ : ℝ → Fock B F}
    (hψ : V.Solves ħ ψ) (hφ : V.Solves ħ φ) (h0 : ψ 0 = φ 0) : ψ = φ := by
  let d := fun t => ψ t - φ t
  have hd (t : ℝ) : HasDerivAt (fun s => ⟪d s, d s⟫_ℂ) 0 t := by
    obtain ⟨u, hdu, hu⟩ := hψ t
    obtain ⟨w, hdw, hw⟩ := hφ t
    have h : HasDerivAt d (u - w) t := hdu.fun_sub hdw
    refine (h.inner ℂ h).congr_deriv ?_
    have k : V.hamiltonian (d t) = (Complex.I * ħ) • (u - w) := by
      simp only [d, map_sub, ← hu, ← hw, smul_sub]
    have e := V.symmetric hV (d t) (d t)
    rw [k, inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, neg_mul] at e
    have hn : Complex.I * (ħ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hħ)
    apply mul_left_cancel₀ hn
    rw [mul_add, mul_zero]
    linear_combination -e
  funext t
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [d, h0, inner_self_eq_zero, sub_eq_zero] using he

/-- For every initial state in the sector there is exactly one solution of
the full equation among differentiable algebraic Fock-space curves. -/
theorem existsUnique_wave (hV : V.Hermitian) (hħ : ħ ≠ 0) (v : sector B F n m) :
    ∃! ψ : ℝ → Fock B F, ψ 0 = v ∧ V.Solves ħ ψ :=
  ⟨V.wave ħ v, ⟨V.wave_zero ħ v, V.wave_solves hħ v⟩, fun _ h =>
    V.unique hV hħ h.2 (V.wave_solves hħ v) (h.1.trans (V.wave_zero ħ v).symm)⟩

/-- Sharp particle numbers are conserved by every solution, including
solutions specified only by the full equation and the two initial numbers. -/
theorem populations_const (hV : V.Hermitian) (hħ : ħ ≠ 0) {ψ : ℝ → Fock B F}
    (hψ : V.Solves ħ ψ) (hb : bosonNumber B F (ψ 0) = (n : ℂ) • ψ 0)
    (hf : fermionNumber B F (ψ 0) = (m : ℂ) • ψ 0) (t : ℝ) :
    bosonNumber B F (ψ t) = (n : ℂ) • ψ t ∧ fermionNumber B F (ψ t) = (m : ℂ) • ψ t := by
  let v : sector B F n m := ⟨ψ 0, mem_sector_iff.mpr ⟨hb, hf⟩⟩
  have he : ψ = V.wave ħ v := V.unique hV hħ hψ (V.wave_solves hħ v) (V.wave_zero ħ v).symm
  rw [he]
  exact mem_sector_iff.mp (evol ħ (V.onSector n m) t v).property

section Example

/-- A unit energy for each boson–fermion pair, independent of both modes.
There are no other terms in this example. -/
def density (B F : Type*) [DecidableEq B] [DecidableEq F] : Coefficients B F :=
  ⟨0, 0, 0, 1, 0⟩

omit [Fintype B] [Fintype F] in
/-- The diagonal interaction satisfies all five Hermiticity conditions. -/
theorem density_hermitian : (density B F).Hermitian :=
  ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero,
    Matrix.isHermitian_one, Matrix.isHermitian_zero⟩

/-- The mixed term with the identity matrix is exactly the product of the
two total number operators. This identity holds before taking a sector. -/
theorem density_eq :
    (density B F).hamiltonian = bosonNumber B F * fermionNumber B F := by
  simp only [hamiltonian, density, block, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    zero_add, add_zero, Matrix.one_apply, ite_smul, one_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Fintype.sum_prod_type, createTwo, removeTwo,
    bosonNumber, fermionNumber]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, mul_assoc, ← mul_assoc (Fock.lower p), Fock.lower_fill, mul_assoc,
    Fock.lower_empty]

/-- The interaction gives a common phase with energy `n m` on the entire
sector, including superpositions of different occupations. -/
theorem density_phase (ħ : ℝ) (v : sector B F n m) (t : ℝ) :
    (density B F).wave ħ v t =
      Complex.exp (-(Complex.I * ↑((n : ℝ) * m) / ↑ħ) * ↑t) • (v : Fock B F) := by
  have he : (density B F).onSector n m v = (↑((n : ℝ) * m) : ℂ) • v := by
    apply Subtype.ext
    obtain ⟨hb, hf⟩ := mem_sector_iff.mp v.property
    rw [onSector_apply, density_eq, mul_apply_eq_comp, hf, map_smul, hb]
    change (m : ℂ) • (n : ℂ) • (v : Fock B F) = (↑((n : ℝ) * m) : ℂ) • (v : Fock B F)
    rw [smul_smul, mul_comm]
    push_cast
    rfl
  exact congrArg (fun y : sector B F n m => (y : Fock B F))
    (evol_apply_eigenvector ħ _ he t)

end Example

end

end PhyslibColdAtoms.Mixtures.Coefficients
