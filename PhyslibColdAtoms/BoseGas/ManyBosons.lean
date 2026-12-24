/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Occupation numbers label the states of identical bosons

## Overview

`N` atoms, each in one of the levels `ι`. A state is an amplitude `c f` for every way
`f : Fin N → ι` of putting atom `k` in level `f k`. For identical bosons the amplitude does not change
when the atoms are relabelled: `c (f ∘ σ) = c f`.

Such an amplitude depends only on how many atoms sit in each level, and any function of these
occupation numbers is allowed. So there is one independent state for each set of occupation numbers
`n : ι →₀ ℕ` with `∑ nᵢ = N`, and not one for each way of distributing labelled atoms. This is what
makes the sums over states in `PhyslibColdAtoms.BoseGas.GrandCanonical` run over occupation numbers.

## Key results

* `occupation_eq_iff` : two arrangements have the same occupation numbers exactly when they differ by
  a relabelling of the atoms.
* `symmetricStates`, `byOccupation` : the symmetric amplitudes are the functions of `n`.
* `sum_energy_eq`, `byOccupation_energy` : without interactions the energy is `∑ nᵢ εᵢ`, and it acts
  on these functions by multiplication.
-/

namespace PhyslibColdAtoms

open Finset

variable {ι : Type*} {N : ℕ}

/-- Number of atoms in the state with occupation numbers `n`. -/
def totalNumber (n : ι →₀ ℕ) : ℕ := n.sum fun _ k => k

theorem totalNumber_add (n p : ι →₀ ℕ) :
    totalNumber (n + p) = totalNumber n + totalNumber p :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem totalNumber_single (i : ι) (k : ℕ) : totalNumber (Finsupp.single i k) = k :=
  Finsupp.sum_single_index rfl

/-- How many atoms the arrangement `f` puts in each level. -/
noncomputable def occupationOf (f : Fin N → ι) : ι →₀ ℕ := ∑ k, Finsupp.single (f k) 1

theorem occupationOf_apply (f : Fin N → ι) (i : ι) :
    occupationOf f i = Nat.card {k // f k = i} := by
  classical
  rw [occupationOf, Finsupp.finsetSum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]

theorem totalNumber_occupationOf (f : Fin N → ι) : totalNumber (occupationOf f) = N := by
  classical
  have h : ∀ s : Finset (Fin N), totalNumber (∑ k ∈ s, Finsupp.single (f k) 1) = #s := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [totalNumber]
    | insert a s ha ih =>
      rw [sum_insert ha, totalNumber_add, totalNumber_single, ih, card_insert_of_notMem ha,
        add_comm]
  rw [occupationOf, h, card_univ, Fintype.card_fin]

/-- **Same occupation numbers, same arrangement up to relabelling the atoms.** -/
theorem occupation_eq_iff (f g : Fin N → ι) :
    occupationOf f = occupationOf g ↔ ∃ σ : Equiv.Perm (Fin N), g ∘ σ = f := by
  constructor
  · intro h
    have e : ∀ i, Nonempty ({k // f k = i} ≃ {k // g k = i}) := fun i => by
      have h1 := DFunLike.congr_fun h i
      rw [occupationOf_apply, occupationOf_apply] at h1
      exact Finite.card_eq.1 h1
    refine ⟨Equiv.ofFiberEquiv fun i => (e i).some, funext fun k => ?_⟩
    exact Equiv.ofFiberEquiv_map _ k
  · rintro ⟨σ, rfl⟩
    rw [occupationOf, occupationOf, ← Equiv.sum_comp σ fun k => Finsupp.single (g k) 1]
    rfl

/-- Every set of occupation numbers comes from an arrangement. -/
theorem exists_occupationOf_eq : ∀ (N : ℕ) (n : ι →₀ ℕ), totalNumber n = N →
    ∃ f : Fin N → ι, occupationOf f = n := by
  intro N
  induction N with
  | zero =>
    intro n hn
    refine ⟨Fin.elim0, ?_⟩
    have h : n = 0 := by
      ext i
      by_contra hi
      have h1 : i ∈ n.support := Finsupp.mem_support_iff.2 hi
      exact hi ((sum_eq_zero_iff.1 hn) i h1)
    rw [h, occupationOf, univ_eq_empty, sum_empty]
  | succ N ih =>
    intro n hn
    have hne : n ≠ 0 := by
      rintro rfl
      simp [totalNumber] at hn
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hne
    have h1 : Finsupp.single i 1 ≤ n :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    have h2 : n - Finsupp.single i 1 + Finsupp.single i 1 = n := tsub_add_cancel_of_le h1
    obtain ⟨f, hf⟩ := ih (n - Finsupp.single i 1) (by
      have h3 := congrArg totalNumber h2
      rw [totalNumber_add, totalNumber_single, hn] at h3
      omega)
    refine ⟨Fin.cons i f, ?_⟩
    rw [occupationOf, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← occupationOf, hf, add_comm, h2]

variable (ι N) in
/-- States of `N` identical bosons: amplitudes that do not change when the atoms are relabelled. -/
def symmetricStates : Submodule ℂ ((Fin N → ι) → ℂ) where
  carrier := {c | ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → ι), c (f ∘ σ) = c f}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb σ f => by simp only [Pi.add_apply, ha σ f, hb σ f]
  smul_mem' := fun r c hc σ f => by simp only [Pi.smul_apply, hc σ f]

/-- The amplitude depends only on the occupation numbers. -/
theorem apply_eq_of_occupation_eq (c : symmetricStates ι N) {f g : Fin N → ι}
    (h : occupationOf f = occupationOf g) : c.1 f = c.1 g := by
  obtain ⟨σ, rfl⟩ := (occupation_eq_iff f g).1 h
  exact c.2 σ g

/-- An arrangement with given occupation numbers. -/
noncomputable def arrange (n : {n : ι →₀ ℕ // totalNumber n = N}) : Fin N → ι :=
  (exists_occupationOf_eq N n.1 n.2).choose

theorem occupationOf_arrange (n : {n : ι →₀ ℕ // totalNumber n = N}) :
    occupationOf (arrange n) = n.1 := (exists_occupationOf_eq N n.1 n.2).choose_spec

variable (ι N) in
/-- **One state for each set of occupation numbers.** The symmetric amplitudes of `N` atoms are
exactly the functions of the occupation numbers `n` with `∑ nᵢ = N`. -/
noncomputable def byOccupation :
    symmetricStates ι N ≃ₗ[ℂ] ({n : ι →₀ ℕ // totalNumber n = N} → ℂ) where
  toFun c n := c.1 (arrange n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨fun f => a ⟨occupationOf f, totalNumber_occupationOf f⟩, fun σ f => by
    exact congrArg a (Subtype.ext ((occupation_eq_iff (f ∘ σ) f).2 ⟨σ, rfl⟩))⟩
  left_inv c := by
    ext f
    exact apply_eq_of_occupation_eq c (occupationOf_arrange _)
  right_inv a := by
    funext n
    exact congrArg a (Subtype.ext (occupationOf_arrange n))

/-- Energy of independent atoms: `∑ₖ ε(f k) = ∑ᵢ nᵢ εᵢ`. -/
theorem sum_energy_eq (ε : ι → ℝ) (f : Fin N → ι) :
    ∑ k, ε (f k) = (occupationOf f).sum fun i n => n * ε i := by
  classical
  rw [occupationOf]
  have h : ∀ s : Finset (Fin N), ∑ k ∈ s, ε (f k) =
      (∑ k ∈ s, Finsupp.single (f k) (1 : ℕ)).sum fun i n => (n : ℝ) * ε i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, ih, Finsupp.sum_add_index' (fun _ => by simp)
        fun _ _ _ => by push_cast; ring, Finsupp.sum_single_index (by simp)]
      simp
  exact h univ

/-- The energy of independent atoms on symmetric states. -/
noncomputable def energyOp (ε : ι → ℝ) (c : symmetricStates ι N) : symmetricStates ι N :=
  ⟨fun f => ((∑ k, ε (f k) : ℝ) : ℂ) * c.1 f, fun σ f => by
    have h : ∑ k, ε ((f ∘ σ) k) = ∑ k, ε (f k) := Equiv.sum_comp σ fun k => ε (f k)
    simp only [h, c.2 σ f]⟩

/-- **The energy is `∑ᵢ nᵢ εᵢ`** on the state with occupation numbers `n`. -/
theorem byOccupation_energy (ε : ι → ℝ) (c : symmetricStates ι N)
    (n : {n : ι →₀ ℕ // totalNumber n = N}) :
    byOccupation ι N (energyOp ε c) n =
      ((n.1.sum fun i k => k * ε i : ℝ) : ℂ) * byOccupation ι N c n := by
  change ((∑ k, ε (arrange n k) : ℝ) : ℂ) * c.1 (arrange n) = _ * c.1 (arrange n)
  rw [sum_energy_eq, occupationOf_arrange]

end PhyslibColdAtoms
