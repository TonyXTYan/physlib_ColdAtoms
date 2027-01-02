/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.Occupations

/-!
# One-body motion and two-body collisions in a Bose–Fermi mixture

## Overview

Each one-body matrix multiplies terms of the form `a†ᵢ aⱼ`. Each matrix of
collisions multiplies terms of the form `a†ᵢ c†ₖ cₗ aⱼ`. The left pair of
indices labels the outgoing modes and the right pair the incoming modes.
The same construction works for two bosons, one of each kind, or two fermions.
For identical particles the indices run over ordered pairs. Any conventional
factor of one half is included in the matrix elements.

## Key results

* `boson_collision`, `mixed_collision` and `fermion_collision` reduce the
  conservation of both particle numbers to the one-body case.
* `Coefficients.preserves` proves that even a sum of all five kinds of terms
  leaves each occupation sector invariant.
* `Coefficients.symmetric` establishes symmetry on the full algebraic Fock space.

## Hypotheses

There are finitely many modes. The matrices can be dense and complex.
Number conservation needs only the displayed operator order and equal numbers
of creation and annihilation operators for each species. Symmetry needs
Hermitian matrices. The matrix elements are inputs to this model.
-/

namespace PhyslibColdAtoms.Mixtures

open PhyslibQuantumMechanics.ManyParticles
open scoped InnerProductSpace ComplexConjugate

noncomputable section

variable {B F : Type*} [Fintype B] [DecidableEq B] [LinearOrder F]
  {n m : ℕ} {x : Fock B F}

/-- Two bosons scatter without changing either total. The term subtracted
from the product of the two moves is the contraction from the commutator. -/
theorem boson_collision (hx : x ∈ sector B F n m) (p q r s : B) :
    Fock.raise p (Fock.raise q (Fock.lower s (Fock.lower r x))) ∈ sector B F n m := by
  let M := (Fock.modes (B := B) (F := F)).bose
  have h : M.cre p (M.ann r (M.cre q (M.ann s x))) ∈ sector B F n m :=
    boson_move (boson_move hx q s) p r
  rw [M.ann_cre_apply, M.ann_ann_apply, map_add] at h
  have hc : M.cre p (if r = q then M.ann s x else 0) ∈ sector B F n m := by
    split
    · exact boson_move hx p s
    · simp
  exact (Submodule.add_mem_iff_left _ hc).mp h

/-- A boson and a fermion scatter. Commuting the boson annihilator through
the two fermion operators reduces this to two one-body moves. -/
theorem mixed_collision (hx : x ∈ sector B F n m) (p : B) (k : F) (q : B) (l : F) :
    Fock.raise p (Fock.fill k (Fock.empty l (Fock.lower q x))) ∈ sector B F n m := by
  have h := boson_move (fermion_move hx k l) p q
  have hf := LinearMap.congr_fun (Fock.lower_fill q k) (Fock.empty l x)
  have he := LinearMap.congr_fun (Fock.lower_empty q l) x
  simp only [mul_apply_eq_comp] at hf he
  rwa [hf, he] at h

/-- For two fermions the signs from normal ordering and interchanging
the two annihilation operators cancel. -/
theorem fermion_collision (hx : x ∈ sector B F n m) (i j k l : F) :
    Fock.fill i (Fock.fill j (Fock.empty l (Fock.empty k x))) ∈ sector B F n m := by
  let M := (Fock.modes (B := B) (F := F)).fermi
  have h : M.cre i (M.ann k (M.cre j (M.ann l x))) ∈ sector B F n m :=
    fermion_move (fermion_move hx j l) i k
  rw [M.ann_cre_apply, M.ann_ann_apply, map_neg, sub_neg_eq_add, map_add] at h
  have hc : M.cre i (if k = j then M.ann l x else 0) ∈ sector B F n m := by
    split
    · exact fermion_move hx i l
    · simp
  exact (Submodule.add_mem_iff_right _ hc).mp h

section Block

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Sum of transitions, with row for the final modes and column for the
initial modes. The operators act on the algebraic Fock space in applications. -/
def block [Fintype ι] (V : Matrix ι ι ℂ) (C A : ι → Module.End ℂ E) : Module.End ℂ E :=
  ∑ i, ∑ j, V i j • (C i * A j)

/-- Simultaneous creation uses the displayed order of the outgoing modes. -/
def createTwo (C : ι → Module.End ℂ E) (D : κ → Module.End ℂ E)
    (i : ι × κ) : Module.End ℂ E := C i.1 * D i.2

/-- Annihilation in the reverse operator order gives the adjoint, also
when both operators are fermionic. -/
def removeTwo (A : ι → Module.End ℂ E) (L : κ → Module.End ℂ E)
    (j : ι × κ) : Module.End ℂ E := L j.2 * A j.1

/-- A weighted sum of transitions preserves any common invariant subspace. -/
theorem block_mem [Fintype ι] (V : Matrix ι ι ℂ) {C A : ι → Module.End ℂ E}
    {S : Submodule ℂ E} {v : E} (h : ∀ i j, C i (A j v) ∈ S) : block V C A v ∈ S := by
  simp only [block, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (h i j)

/-- A Hermitian matrix of transitions gives a symmetric operator when the
creation and annihilation maps are adjoints on the common domain. -/
theorem block_symmetric [Fintype ι] {V : Matrix ι ι ℂ} (hV : V.IsHermitian)
    {C A : ι → Module.End ℂ E} (h : ∀ i x y, ⟪C i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ) :
    (block V C A).IsSymmetric := by
  intro x y
  have h' (i : ι) (u v : E) : ⟪u, C i v⟫_ℂ = ⟪A i u, v⟫_ℂ := by
    simpa using congrArg conj (h i v u)
  simp only [block, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, h, h']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show conj (V j i) = V i j from hV.apply i j]

/-- Reversing the order of adjoints pairs creation and annihilation. -/
theorem inner_createTwo {C A : ι → Module.End ℂ E} {D L : κ → Module.End ℂ E}
    (h : ∀ i x y, ⟪C i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ)
    (g : ∀ i x y, ⟪D i x, y⟫_ℂ = ⟪x, L i y⟫_ℂ) (i : ι × κ) (x y : E) :
    ⟪createTwo C D i x, y⟫_ℂ = ⟪x, removeTwo A L i y⟫_ℂ := by
  simp only [createTwo, removeTwo, mul_apply_eq_comp, h, g]

end Block

/-- One-body matrices and the three kinds of two-body matrix elements.
The last three matrices use ordered pairs of modes. -/
structure Coefficients (B F : Type*) where
  /-- One-body motion of the bosons. -/
  boson : Matrix B B ℂ
  /-- One-body motion of the fermions. -/
  fermion : Matrix F F ℂ
  /-- Two-boson scattering amplitudes. -/
  bb : Matrix (B × B) (B × B) ℂ
  /-- Scattering of a boson and a fermion. -/
  bf : Matrix (B × F) (B × F) ℂ
  /-- Two-fermion scattering amplitudes. -/
  ff : Matrix (F × F) (F × F) ℂ

namespace Coefficients

variable (V : Coefficients B F)

/-- The condition on the input matrices for a closed system. -/
structure Hermitian : Prop where
  /-- Hermitian one-boson matrix. -/
  boson : V.boson.IsHermitian
  /-- Hermitian one-fermion matrix. -/
  fermion : V.fermion.IsHermitian
  /-- Hermitian two-boson matrix. -/
  bb : V.bb.IsHermitian
  /-- Hermitian Bose–Fermi matrix. -/
  bf : V.bf.IsHermitian
  /-- Hermitian two-fermion matrix. -/
  ff : V.ff.IsHermitian

variable [Fintype F]

/-- The normal-ordered Hamiltonian on the algebraic Fock space. -/
def hamiltonian : Module.End ℂ (Fock B F) :=
  block V.boson Fock.raise Fock.lower +
  block V.fermion Fock.fill Fock.empty +
  block V.bb (createTwo Fock.raise Fock.raise) (removeTwo Fock.lower Fock.lower) +
  block V.bf (createTwo Fock.raise Fock.fill) (removeTwo Fock.lower Fock.empty) +
  block V.ff (createTwo Fock.fill Fock.fill) (removeTwo Fock.empty Fock.empty)

/-- No matrix element of the Hamiltonian takes an occupation vector out
of its sector, even if the coefficients are not Hermitian. -/
theorem preserves (hx : x ∈ sector B F n m) : V.hamiltonian x ∈ sector B F n m := by
  simp only [hamiltonian, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
  · exact block_mem _ (boson_move hx)
  · exact block_mem _ (fermion_move hx)
  · exact block_mem _ (fun i j => boson_collision hx i.1 i.2 j.1 j.2)
  · exact block_mem _ (fun i j => mixed_collision hx i.1 i.2 j.1 j.2)
  · exact block_mem _ (fun i j => fermion_collision hx i.1 i.2 j.1 j.2)

/-- The full ladder polynomial is symmetric before any restriction of
the domain. -/
theorem symmetric (hV : V.Hermitian) : V.hamiltonian.IsSymmetric := by
  unfold hamiltonian
  refine LinearMap.IsSymmetric.add (LinearMap.IsSymmetric.add (LinearMap.IsSymmetric.add
    (LinearMap.IsSymmetric.add ?_ ?_) ?_) ?_) ?_
  · exact block_symmetric hV.boson Fock.inner_raise
  · exact block_symmetric hV.fermion Fock.inner_fill
  · exact block_symmetric hV.bb (inner_createTwo Fock.inner_raise Fock.inner_raise)
  · exact block_symmetric hV.bf (inner_createTwo Fock.inner_raise Fock.inner_fill)
  · exact block_symmetric hV.ff (inner_createTwo Fock.inner_fill Fock.inner_fill)

end Coefficients

end

end PhyslibColdAtoms.Mixtures
