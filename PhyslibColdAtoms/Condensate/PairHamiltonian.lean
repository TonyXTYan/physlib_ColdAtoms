/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.LinearAlgebra.Complex.Module
import PhyslibAlpha.Mathematics.LadderSystem.Basic
import PhyslibColdAtoms.Condensate.Bogoliubov

/-!
# The pair Hamiltonian of a condensate, from the many-atom Hamiltonian

## Overview

Atoms in a box of volume `Ω` that touch with strength `g` have the Hamiltonian

  `H = ∑ₖ εₖ aₖ†aₖ + (g/2Ω) ∑_{k₁+k₂=k₃+k₄} a₁†a₂†a₃a₄`,

here for finitely many momenta. Bogoliubov replaces the operator `a₀` of the condensate by the number
`√(nΩ)` and drops what is of third and fourth order in the others. This file splits that recipe into
an exact step and an approximation, and bounds the approximation.

* **Exact.** Write `a₀ = c₀ + √(nΩ)` and `aₖ = cₖ` otherwise. The `c`'s are again bosonic operators,
  and nothing has been neglected. Measured from the chemical potential `μ = gn`, the terms of first
  order cancel, and `H - μN = -gn²Ω/2 + H₂ + g √(n/Ω) H₃ + (g/2Ω) H₄`, with `H₂`, `H₃`, `H₄` of
  second, third and fourth order in the `c`'s and free of `Ω`.
* **Approximation.** Keep `H₂`. On a fixed state the error is at most
  `g √(n/Ω) ‖H₃v‖ + (g/2Ω) ‖H₄v‖`, so it vanishes as `Ω → ∞` at fixed density.

`H₂` is a sum over pairs `k, -k` of the Hamiltonian that `Bogoliubov.diagonalise` starts from, plus
the condensate mode by itself.

## Key results

* `contact_element` : the interaction strength `g/2Ω` and the conservation of momentum, from the overlap
  of four plane waves.
* `displace` : shifting one mode by a number keeps the commutation relations.
* `hamiltonian_displace` : the exact expansion above.
* `error_le`, `tendsto_error` : the bound on the dropped terms, and its limit.
* `quadratic_eq` : `H₂` is the condensate mode plus one pair Hamiltonian for each `±k`.
* `quadratic_diagonal` : so `H₂` is a sum of independent oscillators of energy `√(ε(ε + 2gn))`.

## What is assumed

Finitely many momenta, a contact interaction, and the many-atom Hamiltonian in the form above. "A
fixed state" means fixed relative to the `c`'s: their vacuum is the coherent state `a₀v = √(nΩ)v`
(`displace_vacuum`), and the states covered are finitely many excitations on top of it. The bound
depends on the state and on the set of momenta. That the true ground state is of this kind is not
proved.
-/

namespace PhyslibColdAtoms.PairHamiltonian

open Finset Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}

/-! ## A. Shifting the condensate mode by a number -/

section Displace

variable (L : LadderSystem ℂ V d)

/-- The number `x` in place `z`, zero in the other modes. -/
noncomputable def shift (z : Fin d) (x : ℝ) (i : Fin d) : Module.End ℂ V :=
  if i = z then x • (1 : Module.End ℂ V) else 0

theorem shift_comm (z : Fin d) (x : ℝ) (i : Fin d) (y : Module.End ℂ V) :
    shift z x i * y = y * shift z x i := by
  unfold shift
  split_ifs <;> simp

/-- The commutation relations with products written out. -/
theorem a_mul_ac (i j : Fin d) :
    L.a i * L.ac j - L.ac j * L.a i = if i = j then 1 else 0 := by
  rw [← L.comm_a_ac i j, Ring.lie_def]

theorem a_mul_a (i j : Fin d) : L.a i * L.a j = L.a j * L.a i := by
  have h := L.comm_a_a i j
  rwa [Ring.lie_def, sub_eq_zero] at h

theorem ac_mul_ac (i j : Fin d) : L.ac i * L.ac j = L.ac j * L.ac i := by
  have h := L.comm_ac_ac i j
  rwa [Ring.lie_def, sub_eq_zero] at h

/-- `a_z = c_z + x`, all other modes unchanged. The commutation relations stay the same, so this is
an exact change of variables. -/
noncomputable def displace (z : Fin d) (x : ℝ) : LadderSystem ℂ V d where
  a i := L.a i + shift z x i
  ac i := L.ac i + shift z x i
  comm_a_ac i j := by
    rw [← L.comm_a_ac i j, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add]
    rw [shift_comm z x i (L.ac j), shift_comm z x j (L.a i), shift_comm z x i (shift z x j)]
    abel
  comm_a_a i j := by
    rw [← L.comm_a_a i j, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add]
    rw [shift_comm z x i (L.a j), shift_comm z x j (L.a i), shift_comm z x i (shift z x j)]
    abel
  comm_ac_ac i j := by
    rw [← L.comm_ac_ac i j, Ring.lie_def, Ring.lie_def]
    simp only [add_mul, mul_add]
    rw [shift_comm z x i (L.ac j), shift_comm z x j (L.ac i), shift_comm z x i (shift z x j)]
    abel

theorem displace_a (z : Fin d) (x : ℝ) : (displace L z x).a = L.a + shift z x := funext fun _ => rfl

theorem displace_ac (z : Fin d) (x : ℝ) : (displace L z x).ac = L.ac + shift z x := funext fun _ => rfl

/-- The vacuum of the `c`'s is the coherent state of the condensate mode: `a_z v = x v`, and no atoms
elsewhere. -/
theorem displace_vacuum (z : Fin d) (x : ℝ) {v : V} (hv : ∀ i, L.a i v = 0) (i : Fin d) :
    (displace L z x).a i v = if i = z then x • v else 0 := by
  simp only [displace, shift, LinearMap.add_apply, hv, zero_add]
  split_ifs <;> simp

end Displace

/-! ## B. The many-atom Hamiltonian -/

section Element

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The measure on `ℝ / ℤ` with total volume 1, as in `Mathlib.Analysis.Fourier.AddCircleMulti`. -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- The plane wave `Ω^{-1/2} e^{2πi k·x}` in a periodic box of volume `Ω`, with positions `x` in units
of the sides of the box. -/
noncomputable def planeWave (Ω : ℝ) (k : ι → ℤ) (x : UnitAddTorus ι) : ℂ := (√Ω : ℂ)⁻¹ * mFourier k x

/-- **Where `(g/2Ω) δ` comes from.** The contact interaction between plane waves,
`∫ φ₁*φ₂*φ₃φ₄ = δ/Ω` over the box: momentum is conserved, and every allowed collision has the same
strength. The factor `Ω` in front turns the integral over the unit box into one over the box. -/
theorem contact_element [DecidableEq ι] {Ω : ℝ} (hΩ : 0 < Ω) (k₁ k₂ k₃ k₄ : ι → ℤ) :
    (Ω : ℂ) * ∫ x, conj (planeWave Ω k₁ x) * conj (planeWave Ω k₂ x) *
        (planeWave Ω k₃ x * planeWave Ω k₄ x) =
      if k₁ + k₂ = k₃ + k₄ then (Ω : ℂ)⁻¹ else 0 := by
  have h := orthonormal_iff_ite.1 (orthonormal_mFourier (d := ι)) (k₁ + k₂) (k₃ + k₄)
  rw [ContinuousMap.inner_toLp] at h
  have hsq : ((√Ω : ℝ) : ℂ) ^ 2 = Ω := by exact_mod_cast Real.sq_sqrt hΩ.le
  have hΩ' : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΩ.ne'
  have e : ∀ x : UnitAddTorus ι, conj (planeWave Ω k₁ x) * conj (planeWave Ω k₂ x) *
      (planeWave Ω k₃ x * planeWave Ω k₄ x) =
        ((Ω : ℂ)⁻¹ * (Ω : ℂ)⁻¹) * (mFourier (k₃ + k₄) x * conj (mFourier (k₁ + k₂) x)) := fun x => by
    simp only [planeWave, mFourier_add, map_mul, map_inv₀, Complex.conj_ofReal, ← hsq]
    ring
  simp only [e]
  rw [integral_const_mul, h]
  split_ifs
  · field_simp
  · simp

end Element

/-- Finitely many momenta in an additive group `G`, among them zero, and with each its opposite. -/
structure Momenta (G : Type*) [AddCommGroup G] (d : ℕ) where
  /-- Momentum of mode `i`. -/
  p : Fin d → G
  injective : Function.Injective p
  /-- The mode at rest. -/
  zero : Fin d
  p_zero : p zero = 0
  /-- The mode with the opposite momentum. -/
  neg : Fin d → Fin d
  p_neg : ∀ i, p (neg i) = -p i

variable {G : Type*} [AddCommGroup G] [DecidableEq G] (P : Momenta G d)

namespace Momenta

variable {P}

omit [DecidableEq G]

theorem neg_neg (i : Fin d) : P.neg (P.neg i) = i :=
  P.injective (by rw [P.p_neg, P.p_neg, _root_.neg_neg])

theorem neg_zero : P.neg P.zero = P.zero :=
  P.injective (by rw [P.p_neg, P.p_zero, _root_.neg_zero])

theorem add_eq_zero_iff (i j : Fin d) : P.p i + P.p j = 0 ↔ j = P.neg i := by
  rw [← P.injective.eq_iff, P.p_neg, eq_neg_iff_add_eq_zero, add_comm]

end Momenta

/-- `∑ f₁(k₁) f₂(k₂) f₃(k₃) f₄(k₄)` over `k₁ + k₂ = k₃ + k₄`. -/
noncomputable def four (f₁ f₂ f₃ f₄ : Fin d → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ∑ k, ∑ l, if P.p i + P.p j = P.p k + P.p l then f₁ i * f₂ j * (f₃ k * f₄ l) else 0

/-- `∑ f₁(k₁) f₂(k₂) f₃(k₃)` over `k₁ = k₂ + k₃`: one atom splits in two, or two merge. -/
noncomputable def split (f₁ f₂ f₃ : Fin d → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ∑ k, if P.p i = P.p j + P.p k then f₁ i * (f₂ j * f₃ k) else 0

/-- `∑ f₁(k₁) f₂(k₂) f₃(k₃)` over `k₁ + k₂ = k₃`. -/
noncomputable def merge (f₁ f₂ f₃ : Fin d → Module.End ℂ V) : Module.End ℂ V :=
  ∑ i, ∑ j, ∑ k, if P.p i + P.p j = P.p k then f₁ i * f₂ j * f₃ k else 0

variable (L : LadderSystem ℂ V d)

/-- `H - μN`, with kinetic energies `ε`, contact strength `g` and volume `Ω`. -/
noncomputable def hamiltonian (ε : Fin d → ℝ) (g Ω μ : ℝ) : Module.End ℂ V :=
  ∑ i, (ε i - μ) • (L.ac i * L.a i) + (g / (2 * Ω)) • four P L.ac L.ac L.a L.a

/-- The terms of second order, `∑ₖ (εₖ + G) cₖ†cₖ + (G/2)(cₖc₋ₖ + cₖ†c₋ₖ†)`, with `G = gn`. -/
noncomputable def quadratic (ε : Fin d → ℝ) (G' : ℝ) : Module.End ℂ V :=
  ∑ i, ((ε i + G') • (L.ac i * L.a i) +
    (G' / 2) • (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i)))

/-- The terms of third order: an atom from the condensate joins, or one falls back into it. -/
noncomputable def cubic : Module.End ℂ V := split P L.ac L.a L.a + merge P L.ac L.ac L.a

/-! ### Bookkeeping: every term with a shift in it -/

section Terms

variable {P}
variable (f₁ f₂ f₃ f₄ f₁' : Fin d → Module.End ℂ V) (x : ℝ)

theorem four_add₁ : four P (f₁ + f₁') f₂ f₃ f₄ = four P f₁ f₂ f₃ f₄ + four P f₁' f₂ f₃ f₄ := by
  simp only [four, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Pi.add_apply, add_mul]

theorem four_add₂ : four P f₁ (f₂ + f₁') f₃ f₄ = four P f₁ f₂ f₃ f₄ + four P f₁ f₁' f₃ f₄ := by
  simp only [four, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Pi.add_apply, add_mul, mul_add]

theorem four_add₃ : four P f₁ f₂ (f₃ + f₁') f₄ = four P f₁ f₂ f₃ f₄ + four P f₁ f₂ f₁' f₄ := by
  simp only [four, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Pi.add_apply, add_mul, mul_add]

theorem four_add₄ : four P f₁ f₂ f₃ (f₄ + f₁') = four P f₁ f₂ f₃ f₄ + four P f₁ f₂ f₃ f₁' := by
  simp only [four, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Pi.add_apply, mul_add]

theorem four_add (A B S : Fin d → Module.End ℂ V) :
    four P (A + S) (A + S) (B + S) (B + S) =
      four P A A B B + four P A A B S + four P A A S B + four P A A S S +
      (four P A S B B + four P A S B S + four P A S S B + four P A S S S) +
      (four P S A B B + four P S A B S + four P S A S B + four P S A S S +
      (four P S S B B + four P S S B S + four P S S S B + four P S S S S)) := by
  rw [four_add₁, four_add₂ A, four_add₂ S, four_add₃ A A, four_add₃ A S, four_add₃ S A, four_add₃ S S,
    four_add₄ A A B, four_add₄ A A S, four_add₄ A S B, four_add₄ A S S, four_add₄ S A B,
    four_add₄ S A S, four_add₄ S S B, four_add₄ S S S]
  abel

/-- A sum over modes with a shift in it has one term. -/
theorem sum_shift (F : Fin d → Module.End ℂ V → Module.End ℂ V) (h0 : ∀ i, F i 0 = 0) (z : Fin d) :
    ∑ i, F i (shift z x i) = F z (x • 1) := by
  rw [sum_eq_single z (fun i _ hi => by rw [shift, ite_eq_right hi, h0]) (fun h => absurd (mem_univ z) h),
    shift, ite_eq_left rfl]

theorem four_shift₁ : four P (shift P.zero x) f₂ f₃ f₄ = x • split P f₂ f₃ f₄ := by
  rw [four, sum_shift x (fun i s => ∑ j, ∑ k, ∑ l,
    if P.p i + P.p j = P.p k + P.p l then s * f₂ j * (f₃ k * f₄ l) else 0) (by simp), split]
  simp only [P.p_zero, zero_add, smul_mul_assoc, one_mul, smul_sum, smul_ite, smul_zero]

theorem four_shift₂ : four P f₁ (shift P.zero x) f₃ f₄ = x • split P f₁ f₃ f₄ := by
  rw [four, split, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_shift x (fun j s => ∑ k, ∑ l,
    if P.p i + P.p j = P.p k + P.p l then f₁ i * s * (f₃ k * f₄ l) else 0) (by simp)]
  simp only [P.p_zero, add_zero, smul_mul_assoc, mul_smul_comm, mul_one, smul_sum, smul_ite, smul_zero]

theorem four_shift₃ : four P f₁ f₂ (shift P.zero x) f₄ = x • merge P f₁ f₂ f₄ := by
  rw [four, merge, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_shift x (fun k s => ∑ l,
    if P.p i + P.p j = P.p k + P.p l then f₁ i * f₂ j * (s * f₄ l) else 0) (by simp)]
  simp only [P.p_zero, zero_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_sum, smul_ite, smul_zero]

theorem four_shift₄ : four P f₁ f₂ f₃ (shift P.zero x) = x • merge P f₁ f₂ f₃ := by
  rw [four, merge, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_shift x (fun l s =>
    if P.p i + P.p j = P.p k + P.p l then f₁ i * f₂ j * (f₃ k * s) else 0) (by simp)]
  simp only [P.p_zero, add_zero, mul_smul_comm, mul_one, smul_ite, smul_zero]

theorem split_shift₁ : split P (shift P.zero x) f₂ f₃ = x • ∑ i, f₂ i * f₃ (P.neg i) := by
  rw [split, sum_shift x (fun i s => ∑ j, ∑ k,
    if P.p i = P.p j + P.p k then s * (f₂ j * f₃ k) else 0) (by simp), smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [P.p_zero, eq_comm (a := (0 : G)), Momenta.add_eq_zero_iff, sum_ite_eq', mem_univ, ite_true,
    smul_mul_assoc, one_mul]

theorem split_shift₂ : split P f₁ (shift P.zero x) f₃ = x • ∑ i, f₁ i * f₃ i := by
  rw [split, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_shift x (fun j s => ∑ k,
    if P.p i = P.p j + P.p k then f₁ i * (s * f₃ k) else 0) (by simp)]
  simp only [P.p_zero, zero_add, P.injective.eq_iff, sum_ite_eq, mem_univ, ite_true,
    smul_mul_assoc, one_mul, mul_smul_comm]

theorem split_shift₃ : split P f₁ f₂ (shift P.zero x) = x • ∑ i, f₁ i * f₂ i := by
  rw [split, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ j, (∑ k, if P.p i = P.p j + P.p k then f₁ i * (f₂ j * shift P.zero x k) else 0) =
      if i = j then x • (f₁ i * f₂ j) else 0 := fun j => by
    rw [sum_shift x (fun k s => if P.p i = P.p j + P.p k then f₁ i * (f₂ j * s) else 0) (by simp)]
    simp only [P.p_zero, add_zero, P.injective.eq_iff, mul_smul_comm, mul_one]
  simp only [h, sum_ite_eq, mem_univ, ite_true]

theorem merge_shift₁ : merge P (shift P.zero x) f₂ f₃ = x • ∑ i, f₂ i * f₃ i := by
  rw [merge, sum_shift x (fun i s => ∑ j, ∑ k,
    if P.p i + P.p j = P.p k then s * f₂ j * f₃ k else 0) (by simp), smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [P.p_zero, zero_add, P.injective.eq_iff, sum_ite_eq, mem_univ, ite_true,
    smul_mul_assoc, one_mul]

theorem merge_shift₂ : merge P f₁ (shift P.zero x) f₃ = x • ∑ i, f₁ i * f₃ i := by
  rw [merge, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_shift x (fun j s => ∑ k,
    if P.p i + P.p j = P.p k then f₁ i * s * f₃ k else 0) (by simp)]
  simp only [P.p_zero, add_zero, P.injective.eq_iff, sum_ite_eq, mem_univ, ite_true,
    smul_mul_assoc, mul_one, mul_smul_comm]

theorem merge_shift₃ : merge P f₁ f₂ (shift P.zero x) = x • ∑ i, f₁ i * f₂ (P.neg i) := by
  rw [merge, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ j, (∑ k, if P.p i + P.p j = P.p k then f₁ i * f₂ j * shift P.zero x k else 0) =
      if j = P.neg i then x • (f₁ i * f₂ j) else 0 := fun j => by
    rw [sum_shift x (fun k s => if P.p i + P.p j = P.p k then f₁ i * f₂ j * s else 0) (by simp)]
    simp only [P.p_zero, Momenta.add_eq_zero_iff, mul_smul_comm, mul_one]
  simp only [h, sum_ite_eq', mem_univ, ite_true]

omit [DecidableEq G] in
theorem sum_mul_shift : ∑ i, f₁ i * shift P.zero x i = x • f₁ P.zero := by
  rw [sum_shift x (fun i s => f₁ i * s) (by simp), mul_smul_comm, mul_one]

omit [DecidableEq G] in
theorem sum_shift_mul : ∑ i, shift P.zero x i * f₁ i = x • f₁ P.zero := by
  rw [sum_shift x (fun i s => s * f₁ i) (by simp), smul_mul_assoc, one_mul]

omit [DecidableEq G] in
theorem shift_self : (shift P.zero x P.zero : Module.End ℂ V) = x • 1 := ite_eq_left rfl

end Terms

/-! ## C. The exact expansion -/

/-- The interaction, sorted by powers of the shift. -/
theorem four_displace (x : ℝ) :
    four P (displace L P.zero x).ac (displace L P.zero x).ac (displace L P.zero x).a
        (displace L P.zero x).a =
      (x ^ 4) • (1 : Module.End ℂ V) + (2 * x ^ 3) • (L.a P.zero + L.ac P.zero) +
        (x ^ 2) • ∑ i, ((4 : ℝ) • (L.ac i * L.a i) +
          (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i))) +
        (2 * x) • cubic P L + four P L.ac L.ac L.a L.a := by
  have t1 : ∀ A B : Fin d → Module.End ℂ V, four P A A B (shift P.zero x) = x • merge P A A B :=
    fun A B => four_shift₄ _ _ _ x
  have t2 : ∀ A B : Fin d → Module.End ℂ V, four P A A (shift P.zero x) B = x • merge P A A B :=
    fun A B => four_shift₃ _ _ _ x
  have t3 : ∀ A : Fin d → Module.End ℂ V, four P A A (shift P.zero x) (shift P.zero x) =
      x • x • ∑ i, A i * A (P.neg i) := fun A => by rw [four_shift₄, merge_shift₃]
  have t4 : ∀ A B : Fin d → Module.End ℂ V, four P A (shift P.zero x) B B = x • split P A B B :=
    fun A B => four_shift₂ _ _ _ x
  have t5 : ∀ A B : Fin d → Module.End ℂ V, four P A (shift P.zero x) B (shift P.zero x) =
      x • x • ∑ i, A i * B i := fun A B => by rw [four_shift₂, split_shift₃]
  have t6 : ∀ A B : Fin d → Module.End ℂ V, four P A (shift P.zero x) (shift P.zero x) B =
      x • x • ∑ i, A i * B i := fun A B => by rw [four_shift₂, split_shift₂]
  have t7 : ∀ A : Fin d → Module.End ℂ V, four P A (shift P.zero x) (shift P.zero x) (shift P.zero x) =
      x • x • x • A P.zero := fun A => by rw [four_shift₂, split_shift₂, sum_mul_shift]
  have t8 : ∀ A B : Fin d → Module.End ℂ V, four P (shift P.zero x) A B B = x • split P A B B :=
    fun A B => four_shift₁ _ _ _ x
  have t9 : ∀ A B : Fin d → Module.End ℂ V, four P (shift P.zero x) A B (shift P.zero x) =
      x • x • ∑ i, A i * B i := fun A B => by rw [four_shift₁, split_shift₃]
  have t10 : ∀ A B : Fin d → Module.End ℂ V, four P (shift P.zero x) A (shift P.zero x) B =
      x • x • ∑ i, A i * B i := fun A B => by rw [four_shift₁, split_shift₂]
  have t11 : ∀ A : Fin d → Module.End ℂ V, four P (shift P.zero x) A (shift P.zero x) (shift P.zero x) =
      x • x • x • A P.zero := fun A => by rw [four_shift₁, split_shift₂, sum_mul_shift]
  have t12 : ∀ B : Fin d → Module.End ℂ V, four P (shift P.zero x) (shift P.zero x) B B =
      x • x • ∑ i, B i * B (P.neg i) := fun B => by rw [four_shift₁, split_shift₁]
  have t13 : ∀ B : Fin d → Module.End ℂ V, four P (shift P.zero x) (shift P.zero x) B (shift P.zero x) =
      x • x • x • B P.zero := fun B => by rw [four_shift₁, split_shift₃, sum_shift_mul]
  have t14 : ∀ B : Fin d → Module.End ℂ V, four P (shift P.zero x) (shift P.zero x) (shift P.zero x) B =
      x • x • x • B P.zero := fun B => by rw [four_shift₁, split_shift₂, sum_shift_mul]
  have t15 : four P (shift P.zero x) (shift P.zero x) (shift P.zero x) (shift P.zero x) =
      x • x • x • x • (1 : Module.End ℂ V) := by
    rw [four_shift₁, split_shift₂, sum_shift_mul, shift_self]
  rw [displace_a, displace_ac, four_add, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, cubic,
    sum_add_distrib, sum_add_distrib, ← smul_sum]
  generalize four P L.ac L.ac L.a L.a = F
  generalize merge P L.ac L.ac L.a = M
  generalize split P L.ac L.a L.a = S
  generalize ∑ i, L.ac i * L.a i = N₁
  generalize ∑ i, L.ac i * L.ac (P.neg i) = N₂
  generalize ∑ i, L.a i * L.a (P.neg i) = N₃
  generalize L.a P.zero = a
  generalize L.ac P.zero = a'
  module

/-- **The exact Hamiltonian about a condensate.** With `a₀ = c₀ + √(nΩ)` and `μ = gn`, for every
volume and with nothing dropped,
`H - μN = -gn²Ω/2 + H₂ + g √(n/Ω) H₃ + (g/2Ω) H₄`. The choice `μ = gn` is what removes the terms of
first order. -/
theorem hamiltonian_displace {ε : Fin d → ℝ} (hε : ε P.zero = 0) (g : ℝ) {n Ω : ℝ} (hn : 0 ≤ n)
    (hΩ : 0 < Ω) :
    hamiltonian P (displace L P.zero √(n * Ω)) ε g Ω (g * n) =
      (-(g * n ^ 2 * Ω / 2)) • (1 : Module.End ℂ V) + quadratic P L ε (g * n) +
        (g * √(n / Ω)) • cubic P L + (g / (2 * Ω)) • four P L.ac L.ac L.a L.a := by
  set x := √(n * Ω) with hx
  have hx2 : x ^ 2 = n * Ω := Real.sq_sqrt (by positivity)
  have hx3 : √(n / Ω) = x / Ω := by
    rw [hx, eq_div_iff hΩ.ne', ← Real.sqrt_sq hΩ.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hΩ.le]
    congr 1
    field_simp
  have h1 : ∑ i, (ε i - g * n) • ((displace L P.zero x).ac i * (displace L P.zero x).a i) =
      ∑ i, (ε i - g * n) • (L.ac i * L.a i) - (g * n * x) • (L.a P.zero + L.ac P.zero) -
        (g * n * x ^ 2) • (1 : Module.End ℂ V) := by
    have h2 : ∀ i, (ε i - g * n) • ((displace L P.zero x).ac i * (displace L P.zero x).a i) =
        (ε i - g * n) • (L.ac i * L.a i) + (ε i - g * n) • (L.ac i * shift P.zero x i +
          shift P.zero x i * L.a i + shift P.zero x i * shift P.zero x i) := fun i => by
      simp only [displace, add_mul, mul_add]
      module
    rw [sum_congr rfl fun i _ => h2 i, sum_add_distrib,
      sum_shift x (fun i s => (ε i - g * n) • (L.ac i * s + s * L.a i + s * s)) (by simp), hε]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  have h4 : quadratic P L ε (g * n) = ∑ i, (ε i - g * n) • (L.ac i * L.a i) +
      (g * n / 2) • ∑ i, ((4 : ℝ) • (L.ac i * L.a i) +
          (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i))) := by
    rw [quadratic, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    module
  rw [hamiltonian, h1, four_displace, h4, hx3]
  have e4 : g / (2 * Ω) * x ^ 4 = g * n ^ 2 * Ω / 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]; field_simp
  have e3 : g / (2 * Ω) * (2 * x ^ 3) = g * n * x := by
    rw [show x ^ 3 = x ^ 2 * x by ring, hx2]; field_simp
  have e2' : g / (2 * Ω) * (n * Ω) = g * n / 2 := by field_simp
  have e1 : g / (2 * Ω) * (2 * x) = g * (x / Ω) := by field_simp
  simp only [smul_add (g / (2 * Ω)), smul_smul, e4, e3, e2', e1, hx2]
  module

/-! ## D. What Bogoliubov drops -/

/-- The full Hamiltonian minus the constant and the terms of second order. -/
noncomputable def error (ε : Fin d → ℝ) (g n Ω : ℝ) : Module.End ℂ V :=
  hamiltonian P (displace L P.zero √(n * Ω)) ε g Ω (g * n) -
    ((-(g * n ^ 2 * Ω / 2)) • (1 : Module.End ℂ V) + quadratic P L ε (g * n))

/-- **Error of the pair Hamiltonian** on a state `v`, in any norm (or seminorm) `q`: at most
`|g| √(n/Ω) q(H₃v) + (|g|/2Ω) q(H₄v)`. -/
theorem error_le (q : Seminorm ℝ V) {ε : Fin d → ℝ} (hε : ε P.zero = 0) (g : ℝ) {n Ω : ℝ}
    (hn : 0 ≤ n) (hΩ : 0 < Ω) (v : V) :
    q (error P L ε g n Ω v) ≤ |g| * √(n / Ω) * q (cubic P L v) +
      |g| / (2 * Ω) * q (four P L.ac L.ac L.a L.a v) := by
  have h : error P L ε g n Ω v =
      (g * √(n / Ω)) • cubic P L v + (g / (2 * Ω)) • four P L.ac L.ac L.a L.a v := by
    rw [error, hamiltonian_displace P L hε g hn hΩ]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply]
    abel
  rw [h]
  refine (map_add_le_add q _ _).trans_eq ?_
  rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity : 0 < 2 * Ω)]

/-- **The pair Hamiltonian is exact for a large condensate**: at fixed density the error on any fixed
state goes to zero as the volume grows. -/
theorem tendsto_error (q : Seminorm ℝ V) {ε : Fin d → ℝ} (hε : ε P.zero = 0) (g : ℝ) {n : ℝ}
    (hn : 0 ≤ n) (v : V) :
    Tendsto (fun Ω => q (error P L ε g n Ω v)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Ω : ℝ => √(n / Ω)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds (x := n) |>.div_atTop (tendsto_id (α := ℝ) (x := atTop)))
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun Ω : ℝ => |g| / (2 * Ω)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  have h3 := ((h1.const_mul |g|).mul_const (q (cubic P L v))).add
    (h2.mul_const (q (four P L.ac L.ac L.a L.a v)))
  simp only [mul_zero, zero_mul, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => apply_nonneg q _) ?_
  filter_upwards [eventually_gt_atTop 0] with Ω hΩ using error_le P L q hε g hn hΩ v

/-! ## E. Pairs -/

/-- The Hamiltonian of the pair of modes `i`, `-i`, as in `Bogoliubov.diagonalise`. -/
noncomputable def pair (ε : Fin d → ℝ) (G' : ℝ) (i : Fin d) : Module.End ℂ V :=
  (ε i + G') • (L.ac i * L.a i + L.ac (P.neg i) * L.a (P.neg i)) +
    G' • (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i))

/-- `s` holds one momentum of each pair `±k ≠ 0`. -/
def IsHalf (s : Finset (Fin d)) : Prop :=
  P.zero ∉ s ∧ ∀ i, i ≠ P.zero → (i ∈ s ↔ P.neg i ∉ s)

omit [DecidableEq G] in
/-- When momenta can be ordered, the positive ones are such a half. -/
theorem isHalf_pos [LinearOrder G] [IsOrderedAddMonoid G] : IsHalf P {i | 0 < P.p i} := by
  refine ⟨by simp [P.p_zero], fun i hi => ?_⟩
  have h0 : P.p i ≠ 0 := fun h => hi (P.injective (h.trans P.p_zero.symm))
  simp only [mem_filter, mem_univ, true_and, P.p_neg, Left.neg_pos_iff, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h h0.symm⟩

omit [DecidableEq G] in
/-- `H₂` is the condensate mode alone, `(gn/2)((c₀ + c₀†)² - 1)`, plus one pair Hamiltonian for each
`±k`. The first part has no `cₖ` with `k ≠ 0`: it is the drift of the condensate's phase, which costs
no energy at rest. -/
theorem quadratic_eq {ε : Fin d → ℝ} (hε : ε P.zero = 0) (hε' : ∀ i, ε (P.neg i) = ε i) (G' : ℝ)
    {s : Finset (Fin d)} (hs : IsHalf P s) :
    quadratic P L ε G' =
      (G' / 2) • ((L.a P.zero + L.ac P.zero) * (L.a P.zero + L.ac P.zero) - 1) +
        ∑ i ∈ s, pair P L ε G' i := by
  set F : Fin d → Module.End ℂ V := fun i => (ε i + G') • (L.ac i * L.a i) +
    (G' / 2) • (L.a i * L.a (P.neg i) + L.ac i * L.ac (P.neg i)) with hF
  have h0 : F P.zero = (G' / 2) • ((L.a P.zero + L.ac P.zero) * (L.a P.zero + L.ac P.zero) - 1) := by
    have h := a_mul_ac L P.zero P.zero
    rw [ite_eq_left rfl, sub_eq_iff_eq_add] at h
    simp only [hF, hε, Momenta.neg_zero, add_mul, mul_add, h]
    module
  have h1 : ∀ i, F i + F (P.neg i) = pair P L ε G' i := fun i => by
    simp only [hF, hε', Momenta.neg_neg, pair, a_mul_a L (P.neg i) i, ac_mul_ac L (P.neg i) i]
    module
  have h2 : ∑ i ∈ (univ.erase P.zero).filter (· ∉ s), F i = ∑ i ∈ s, F (P.neg i) := by
    refine (sum_bij (fun i _ => P.neg i) (fun i hi => ?_) (fun i _ j _ h => ?_) (fun j hj => ?_)
      fun i _ => rfl).symm
    · have hi0 : i ≠ P.zero := fun h => hs.1 (h ▸ hi)
      have hn0 : P.neg i ≠ P.zero := fun h => hi0 (by
        rw [← Momenta.neg_neg (P := P) i, h, Momenta.neg_zero])
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨hn0, (hs.2 i hi0).1 hi⟩
    · rw [← Momenta.neg_neg (P := P) i, h, Momenta.neg_neg]
    · simp only [mem_filter, mem_erase, mem_univ, and_true] at hj
      refine ⟨P.neg j, ?_, Momenta.neg_neg j⟩
      by_contra h
      exact hj.2 ((hs.2 j hj.1).2 h)
  have h3 : (univ.erase P.zero).filter (· ∈ s) = s := by
    ext i
    simp only [mem_filter, mem_erase, mem_univ, and_true, and_iff_right_iff_imp]
    exact fun hi h => hs.1 (h ▸ hi)
  rw [quadratic, ← add_sum_erase _ _ (mem_univ P.zero), ← sum_filter_add_sum_filter_not _ (· ∈ s), h2, h3,
    ← sum_add_distrib, sum_congr rfl fun i _ => h1 i]
  exact congrArg (· + _) h0

omit [DecidableEq G] in
/-- **Bogoliubov spectrum from the many-atom Hamiltonian.** For free atoms of mass `m` with wave
numbers `k i`, the part `H₂` of `hamiltonian_displace` is the condensate mode plus independent
oscillators: each pair `±k` contributes `E(α†α + β†β) + E - ε - gn`, with `E = √(ε(ε + 2gn))` and
`α = u cₖ + v c₋ₖ†`, `β = u c₋ₖ + v cₖ†`. -/
theorem quadratic_diagonal {m G' : ℝ} (hm : 0 < m) (hG : 0 ≤ G') {k : Fin d → ℝ}
    (hk : ∀ i, k i = 0 ↔ i = P.zero) (hk' : ∀ i, k (P.neg i) = k i)
    {s : Finset (Fin d)} (hs : IsHalf P s) :
    let u i := Bogoliubov.uAmp m G' (k i)
    let v i := Bogoliubov.vAmp m G' (k i)
    let α i := u i • L.a i + v i • L.ac (P.neg i)
    let α' i := u i • L.ac i + v i • L.a (P.neg i)
    let β i := u i • L.a (P.neg i) + v i • L.ac i
    let β' i := u i • L.ac (P.neg i) + v i • L.a i
    quadratic P L (fun i => Bogoliubov.kinetic m (k i)) G' =
      (G' / 2) • ((L.a P.zero + L.ac P.zero) * (L.a P.zero + L.ac P.zero) - 1) +
        ∑ i ∈ s, (Bogoliubov.energy m G' (k i) • (α' i * α i + β' i * β i) +
          (Bogoliubov.energy m G' (k i) - (Bogoliubov.kinetic m (k i) + G')) •
            (1 : Module.End ℂ V)) := by
  intro u v α α' β β'
  have h0 : Bogoliubov.kinetic m (k P.zero) = 0 := by
    rw [(hk _).2 rfl]; simp [Bogoliubov.kinetic]
  rw [quadratic_eq P L (ε := fun i => Bogoliubov.kinetic m (k i)) h0 (fun i => by simp only [hk']) G' hs]
  refine congrArg _ (sum_congr rfl fun i hi => ?_)
  have hi0 : i ≠ P.zero := fun h => hs.1 (h ▸ hi)
  have hne : i ≠ P.neg i := fun h => (hs.2 i hi0).1 hi (h ▸ hi)
  have c1 := a_mul_ac L i i
  have c2 := a_mul_ac L (P.neg i) (P.neg i)
  have c3 := a_mul_ac L i (P.neg i)
  have c4 := a_mul_ac L (P.neg i) i
  rw [ite_eq_left rfl] at c1 c2
  rw [ite_eq_right hne, sub_eq_zero] at c3
  rw [ite_eq_right hne.symm, sub_eq_zero] at c4
  exact (Bogoliubov.diagonalise c1 c2 (a_mul_a L _ _) c3 c4.symm (ac_mul_ac L _ _) hm hG
    (fun h => hi0 ((hk i).1 h))).2.2.2.2.2

end PhyslibColdAtoms.PairHamiltonian
