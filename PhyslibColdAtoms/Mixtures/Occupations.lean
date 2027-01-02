/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.ManyParticles.FockSpace
import PhyslibQuantumMechanics.Dynamics.TimeEvolution

/-!
# Occupation sectors of a Bose–Fermi mixture

## Overview

A configuration lists the occupation of each boson mode and the set of occupied
fermion modes. With finitely many modes and fixed populations only finitely many
configurations remain. Their span inherits its scalar product from Fock space.

## Key results

* `mem_sector_iff` characterises this span by the two total number operators.
* `exists_unit` constructs a state of norm one for any allowed populations.
* `boson_move` and `fermion_move` show that moving one atom between modes
  preserves the sector.

## Hypotheses

The two species can have different mode sets. For the finite-dimensional
construction both are finite. The order of the fermion modes fixes the sign
convention for the kets. A mode can hold any number of bosons or at most one
fermion of the specified kind.
-/

namespace PhyslibColdAtoms.Mixtures

open PhyslibQuantumMechanics.ManyParticles Finset
open scoped InnerProductSpace

noncomputable section

variable (B F : Type*) [Fintype B] (n m : ℕ)

/-- A configuration with a total of `n` bosons and `m` fermions. -/
abbrev Configuration := {i : Label B F // (∑ p, i.2 p) = n ∧ i.1.card = m}

/-- The span of the occupation kets with the specified populations. -/
def sector : Submodule ℂ (Fock B F) :=
  Submodule.span ℂ (Set.range fun i : Configuration B F n m => Fock.ket i.val)

/-- A configuration is determined by a fermion subset and boson occupations
between zero and `n`. -/
instance finiteConfiguration [Fintype F] : Finite (Configuration B F n m) := by
  classical
  let encode (i : Configuration B F n m) : Finset F × (B → Fin (n + 1)) :=
    (i.val.1, fun p => ⟨i.val.2 p, Nat.lt_succ_of_le (by
      exact (single_le_sum (f := fun b => i.val.2 b) (fun _ _ => Nat.zero_le _)
        (mem_univ p)).trans i.property.1.le)⟩)
  refine Finite.of_injective encode fun i j h => Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg (fun a : Finset F × (B → Fin (n + 1)) => a.1) h
  exact Finsupp.ext fun p => congrArg (fun a => (a.2 p).val) h

/-- Fixed populations give a finite-dimensional subspace even though the full
Fock space has no upper bound on boson occupation. -/
instance sectorFiniteDimensional [Fintype F] : FiniteDimensional ℂ (sector B F n m) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Every fixed sector is complete for the Fock norm. -/
instance sectorCompleteSpace [Fintype F] : CompleteSpace (sector B F n m) :=
  FiniteDimensional.completeSpace ℂ _

variable {B F n m} {x : Fock B F}

/-- An occupation ket belongs to the sector with the corresponding totals. -/
theorem ket_mem {i : Label B F} (hb : (∑ p, i.2 p) = n) (hf : i.1.card = m) :
    Fock.ket i ∈ sector B F n m :=
  Submodule.subset_span ⟨⟨i, hb, hf⟩, rfl⟩

/-- A linear map preserves a sector if it does so on the occupation kets. -/
theorem map_mem (T : Module.End ℂ (Fock B F))
    (h : ∀ i : Label B F, (∑ p, i.2 p) = n → i.1.card = m →
      T (Fock.ket i) ∈ sector B F n m) (hx : x ∈ sector B F n m) :
    T x ∈ sector B F n m := by
  have hle : sector B F n m ≤ (sector B F n m).comap T := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
    exact h i.val i.property.1 i.property.2
  exact hle hx

variable [DecidableEq B] [LinearOrder F]

/-- A unit vector for every allowed fermion population, with all bosons in
one chosen mode. -/
theorem exists_unit [Fintype F] (p : B) (n : ℕ) (hm : m ≤ Fintype.card F) :
    ∃ x : sector B F n m, ‖x‖ = 1 := by
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset F)) (by simpa using hm :
    m ≤ (univ : Finset F).card)
  let i : Label B F := (s, Finsupp.single p n)
  exact ⟨⟨Fock.ket i, ket_mem (by simp [i, Finsupp.single_apply]) hs⟩, Fock.norm_ket i⟩

omit [LinearOrder F] in
/-- Move a boson from `q` to `p`. An empty input mode gives the zero vector. -/
theorem boson_move (hx : x ∈ sector B F n m) (p q : B) :
    Fock.raise p (Fock.lower q x) ∈ sector B F n m := by
  refine map_mem (Fock.raise p * Fock.lower q) (fun i hb hf => ?_) hx
  simp only [mul_apply_eq_comp, Fock.lower, Fock.op_ket, map_smul]
  by_cases h : i.2 q = 0
  · simp [h]
  have hq : Finsupp.single q 1 ≤ i.2 := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h)
  have hs : (∑ b, (i.2 - Finsupp.single q 1 + Finsupp.single p 1 : B →₀ ℕ) b) = n := by
    rw [← hb]
    calc
      _ = ∑ b, (i.2 - Finsupp.single q 1 + Finsupp.single q 1 : B →₀ ℕ) b := by
        simp [Finsupp.add_apply, sum_add_distrib, Finsupp.single_apply]
      _ = _ := by rw [tsub_add_cancel_of_le hq]
  rw [Fock.raise, Fock.op_ket]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ket_mem hs hf))

omit [DecidableEq B] in
/-- Move a fermion from `l` to `k`. Pauli exclusion is built into the
creation operator, including when `k = l`. -/
theorem fermion_move (hx : x ∈ sector B F n m) (k l : F) :
    Fock.fill k (Fock.empty l x) ∈ sector B F n m := by
  refine map_mem (Fock.fill k * Fock.empty l) (fun i hb hf => ?_) hx
  by_cases hl : l ∈ i.1
  · by_cases hk : k ∈ i.1.erase l
    · simp [Fock.empty, Fock.fill, hl, hk]
    simp only [mul_apply_eq_comp, Fock.empty, Fock.op_ket, ite_eq_left hl, map_smul,
      Fock.fill, ite_eq_right hk]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (ket_mem hb ?_))
    exact (card_insert_of_notMem hk).trans ((card_erase_add_one hl).trans hf)
  · simp [Fock.empty, hl]

section Numbers

variable [Fintype F]

/-- The sum of the boson number operators over all modes. -/
def bosonNumber (B F : Type*) [Fintype B] : Module.End ℂ (Fock B F) :=
  ∑ p : B, Fock.raise p * Fock.lower p

/-- The sum of the fermion number operators over all modes. -/
def fermionNumber (B F : Type*) [Fintype F] [LinearOrder F] : Module.End ℂ (Fock B F) :=
  ∑ k : F, Fock.fill k * Fock.empty k

omit [Fintype F] in
/-- Each boson contributes one to the total number on an occupation ket. -/
theorem bosonNumber_ket (i : Label B F) :
    bosonNumber B F (Fock.ket i) = ((∑ p, i.2 p : ℕ) : ℂ) • Fock.ket i := by
  rw [bosonNumber, LinearMap.sum_apply, Nat.cast_sum, sum_smul]
  exact sum_congr rfl fun p _ => Fock.hasNumbers_ket i p

omit [Fintype B] in
/-- Each occupied fermion mode contributes one to the total. -/
theorem fermionNumber_ket (i : Label B F) :
    fermionNumber B F (Fock.ket i) = (i.1.card : ℂ) • Fock.ket i := by
  have h (k : F) : (Fock.fill k * Fock.empty k : Module.End ℂ (Fock B F)) (Fock.ket i) =
      if k ∈ i.1 then Fock.ket i else 0 := by
    rw [mul_apply_eq_comp]
    split
    · exact (Fock.isFilled_ket i).number_of_mem (k := k) ‹k ∈ i.1›
    · simp [Fock.empty, ‹k ∉ i.1›]
  rw [fermionNumber, LinearMap.sum_apply]
  simp only [h, sum_ite_mem, univ_inter, sum_const, Nat.cast_smul_eq_nsmul ℂ]

omit [Fintype B] [Fintype F] [DecidableEq B] [LinearOrder F] in
/-- For a diagonal observable, a nonzero coefficient of an eigenvector must
belong to a configuration of that eigenvalue. -/
private theorem label_value (A : Module.End ℂ (Fock B F)) (d : Label B F → ℕ)
    (hA : ∀ i, A (Fock.ket i) = (d i : ℂ) • Fock.ket i)
    (h : A x = (n : ℂ) • x) {i : Label B F} (hi : i ∈ Fock.supp x) : d i = n := by
  classical
  let c : Fock B F →ₗ[ℂ] ℂ :=
    { toFun := fun v => Fock.coef v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : c.comp A = (d i : ℂ) • c := by
    refine Fock.ext_ket fun j => ?_
    rw [LinearMap.comp_apply, hA j, map_smul, LinearMap.smul_apply]
    change (d j : ℂ) * (Finsupp.single j (1 : ℂ) : Label B F →₀ ℂ) i = _
    by_cases hij : j = i
    · subst j
      rfl
    · simp [c, Fock.coef, Fock.ket, hij]
  have e := LinearMap.congr_fun hc x
  rw [LinearMap.comp_apply, h, map_smul, LinearMap.smul_apply] at e
  have hne : c x ≠ 0 := Finsupp.mem_support_iff.mp hi
  exact_mod_cast (mul_right_cancel₀ hne e.symm : (d i : ℂ) = n)

/-- Fixing both total numbers is equivalent to restricting the occupation
basis. There are no further restrictions on superpositions in the sector. -/
theorem mem_sector_iff :
    x ∈ sector B F n m ↔
      bosonNumber B F x = (n : ℂ) • x ∧ fermionNumber B F x = (m : ℂ) • x := by
  constructor
  · intro hx
    unfold sector at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [bosonNumber_ket, fermionNumber_ket, i.property.1, i.property.2]
      exact ⟨rfl, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => simp [map_add, smul_add, hx, hy]
    | smul c y _ hy =>
      simp only [map_smul, hy.1, hy.2]
      exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩
  · rintro ⟨hb, hf⟩
    have hm : Fock.op (B := B) (F := F) Fock.ket = LinearMap.id :=
      Fock.ext_ket fun i => Fock.op_ket _ i
    change (LinearMap.id (R := ℂ) x) ∈ _
    rw [← hm]
    change Finsupp.linearCombination ℂ (Fock.ket (B := B) (F := F))
      (show Label B F →₀ ℂ from x) ∈ _
    rw [Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (ket_mem ?_ ?_)
    · exact label_value _ (fun j => ∑ p, j.2 p) bosonNumber_ket hb hi
    · exact label_value _ (fun j => j.1.card) fermionNumber_ket hf hi

end Numbers

end

end PhyslibColdAtoms.Mixtures
