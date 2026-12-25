/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BeamMotion

/-!
# Two atoms in their laser beams

## Overview

Each atom of a pair has laser beams of its own. The equation of motion of both atoms together is again one of `Lasers`, with the momenta of both atoms as the variable.

## Key results

* `Both` : the momenta of two atoms, with the Euclidean norm.
* `pairLasers` : the lasers of both atoms.
* `pairLasers_flies` : the velocities of both atoms.
* `pairLasers_turns` : **the matrix of the pair is the product of the matrices of the two atoms.**

## Hypotheses

The atoms don't act on each other any more during the pulses.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-! ## A. The equation of motion of two atoms -/

variable (S₁ S₂) in
/-- The momenta of two atoms, or their places. -/
abbrev Both := WithLp 2 (S₁ × S₂)

omit [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂]
  [FiniteDimensional ℝ S₂] [BorelSpace S₂] in
lemma measurable_both : (Measurable fun κ : Both S₁ S₂ => κ.fst) ∧ Measurable fun κ : Both S₁ S₂ => κ.snd :=
  ⟨measurable_fst.comp (WithLp.measurable_ofLp 2 _), measurable_snd.comp (WithLp.measurable_ofLp 2 _)⟩

/-- **Each atom in its own beam**: the pulses of the first atom leave the state of the second one alone, and the other way round. -/
noncomputable def pairLasers (L₁ : Lasers ι₁ S₁) (L₂ : Lasers ι₂ S₂) : Lasers (ι₁ × ι₂) (Both S₁ S₂) where
  energy i κ := L₁.energy i.1 κ.fst + L₂.energy i.2 κ.snd
  strength i j s := if i.2 = j.2 then L₁.strength i.1 j.1 s else if i.1 = j.1 then L₂.strength i.2 j.2 s else 0
  profile i j v := if i.2 = j.2 then L₁.profile i.1 j.1 v.fst else L₂.profile i.2 j.2 v.snd

omit [MeasurableSpace S₁] [BorelSpace S₁] [FiniteDimensional ℝ S₁] [InnerProductSpace ℝ S₁] [Fintype ι₁] [DecidableEq ι₁] in
lemma Lasers.Regular.mono {L : Lasers ι₁ S₁} {A B A' B' : ℝ} (h : L.Regular A B) (hA : A ≤ A') (hB : B ≤ B') : L.Regular A' B' :=
  ⟨h.energy, h.profile, fun i j s => (h.strength_le i j s).trans hA, fun i j v => (h.profile_le i j v).trans hB⟩

section Pair

variable {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂}

omit [MeasurableSpace S₁] [BorelSpace S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₂] [BorelSpace S₂] [FiniteDimensional ℝ S₂] [InnerProductSpace ℝ S₁]
  [InnerProductSpace ℝ S₂] [Fintype ι₁] [Fintype ι₂] in
lemma pairLasers_regular {A B : ℝ} (hA : 0 ≤ A) (h₁ : L₁.Regular A B) (h₂ : L₂.Regular A B) : (pairLasers L₁ L₂).Regular A B := by
  have c1 : Continuous fun κ : Both S₁ S₂ => κ.fst := by fun_prop
  have c2 : Continuous fun κ : Both S₁ S₂ => κ.snd := by fun_prop
  refine ⟨fun i => ((h₁.energy i.1).comp c1).add ((h₂.energy i.2).comp c2), fun i j => ?_, fun i j s => ?_, fun i j v => ?_⟩
  · by_cases h : i.2 = j.2
    · simp only [pairLasers, ite_eq_left h]; exact (h₁.profile _ _).comp c1
    · simp only [pairLasers, ite_eq_right h]; exact (h₂.profile _ _).comp c2
  · simp only [pairLasers]
    split_ifs
    · exact h₁.strength_le _ _ _
    · exact h₂.strength_le _ _ _
    · simpa using hA
  · simp only [pairLasers]
    split_ifs
    · exact h₁.profile_le _ _ _
    · exact h₂.profile_le _ _ _

omit [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] [FiniteDimensional ℝ S₁] [FiniteDimensional ℝ S₂] [BorelSpace S₁] [BorelSpace S₂] in
lemma pairLasers_flies [DecidableEq ι₁] [DecidableEq ι₂] {v₁ : ι₁ → S₁ → S₁} {v₂ : ι₂ → S₂ → S₂} (h₁ : L₁.Flies v₁) (h₂ : L₂.Flies v₂) :
    (pairLasers L₁ L₂).Flies fun i κ => WithLp.toLp 2 (v₁ i.1 κ.fst, v₂ i.2 κ.snd) := by
  obtain ⟨R₁, hR₁⟩ := h₁.slope
  obtain ⟨R₂, hR₂⟩ := h₂.slope
  refine ⟨fun i => ?_, fun i η => R₁ i.1 η.fst + R₂ i.2 η.snd, fun i η κ ε => ?_⟩
  · obtain ⟨m1, m2⟩ := measurable_both (S₁ := S₁) (S₂ := S₂)
    exact (WithLp.measurable_toLp 2 _).comp (((h₁.meas i.1).comp m1).prodMk ((h₂.meas i.2).comp m2))
  · have a := hR₁ i.1 η.fst κ.fst ε
    have b := hR₂ i.2 η.snd κ.snd ε
    have i1 : ⟪η, WithLp.toLp 2 (v₁ i.1 κ.fst, v₂ i.2 κ.snd)⟫_ℝ = ⟪η.fst, v₁ i.1 κ.fst⟫_ℝ + ⟪η.snd, v₂ i.2 κ.snd⟫_ℝ := WithLp.prod_inner_apply _ _
    simp only [pairLasers, i1, WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd]
    linear_combination a + b

omit [NormedAddCommGroup S₁] [BorelSpace S₁] [NormedAddCommGroup S₂] [BorelSpace S₂] [InnerProductSpace ℝ S₁] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₁]
  [FiniteDimensional ℝ S₂] in
/-- **Two atoms at known places turn one by one**: the matrix of the pair is the product of the two matrices. -/
theorem pairLasers_turns {u₁ : S₁ → S₁} {u₂ : S₂ → S₂} {σ₀ σ₁ : ℝ} {W₁ : ℝ → S₁ → Matrix ι₁ ι₁ ℂ} {W₂ : ℝ → S₂ → Matrix ι₂ ι₂ ℂ} (h₁ : L₁.Turns u₁ σ₀ σ₁ W₁)
    (h₂ : L₂.Turns u₂ σ₀ σ₁ W₂) (z₁ : ∀ i s, L₁.strength i i s = 0) (z₂ : ∀ i s, L₂.strength i i s = 0) :
    (pairLasers L₁ L₂).Turns (fun κ => WithLp.toLp 2 (u₁ κ.fst, u₂ κ.snd)) σ₀ σ₁ fun s κ => Matrix.of fun i j => W₁ s κ.fst i.1 j.1 * W₂ s κ.snd i.2 j.2 := by
  refine ⟨fun s i j => ?_, ?_, fun κ i j => ?_, fun s hs κ i j => ?_⟩
  · obtain ⟨m1, m2⟩ := measurable_both (S₁ := S₁) (S₂ := S₂)
    exact ((h₁.meas s i.1 j.1).comp m1).mul ((h₂.meas s i.2 j.2).comp m2)
  · obtain ⟨C₁, hC₁⟩ := h₁.bdd
    obtain ⟨C₂, hC₂⟩ := h₂.bdd
    refine ⟨|C₁| * |C₂|, fun s hs κ i j => ?_⟩
    rw [Matrix.of_apply, norm_mul]
    exact mul_le_mul ((hC₁ s hs _ _ _).trans (le_abs_self _)) ((hC₂ s hs _ _ _).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  · exact (h₁.cont κ.fst i.1 j.1).mul (h₂.cont κ.snd i.2 j.2)
  · refine ((h₁.deriv s hs κ.fst i.1 j.1).mul (h₂.deriv s hs κ.snd i.2 j.2)).congr_deriv ?_
    obtain ⟨T₁, hT₁⟩ : ∃ T : ι₁ → ℂ, T = fun k => L₁.strength i.1 k s * (L₁.profile i.1 k (u₁ κ.fst) * ph (s * (L₁.energy i.1 κ.fst - L₁.energy k κ.fst))) * W₁ s κ.fst k j.1 := ⟨_, rfl⟩
    obtain ⟨T₂, hT₂⟩ : ∃ T : ι₂ → ℂ, T = fun k => L₂.strength i.2 k s * (L₂.profile i.2 k (u₂ κ.snd) * ph (s * (L₂.energy i.2 κ.snd - L₂.energy k κ.snd))) * W₂ s κ.snd k j.2 := ⟨_, rfl⟩
    have f1 : (WithLp.toLp 2 (u₁ κ.fst, u₂ κ.snd) : Both S₁ S₂).fst = u₁ κ.fst := rfl
    have f2 : (WithLp.toLp 2 (u₁ κ.fst, u₂ κ.snd) : Both S₁ S₂).snd = u₂ κ.snd := rfl
    have e : ∀ k : ι₁ × ι₂, (pairLasers L₁ L₂).strength i k s * ((pairLasers L₁ L₂).profile i k (WithLp.toLp 2 (u₁ κ.fst, u₂ κ.snd)) *
        ph (s * ((pairLasers L₁ L₂).energy i κ - (pairLasers L₁ L₂).energy k κ))) * (W₁ s κ.fst k.1 j.1 * W₂ s κ.snd k.2 j.2) =
        (if i.2 = k.2 then T₁ k.1 * W₂ s κ.snd i.2 j.2 else 0) + if i.1 = k.1 then W₁ s κ.fst i.1 j.1 * T₂ k.2 else 0 := fun ⟨k, l⟩ => by
      simp only [pairLasers]
      by_cases a : i.2 = l <;> by_cases b : i.1 = k
      · subst a; subst b; simp [hT₁, hT₂, z₁, z₂]
      · subst a
        have q : L₁.energy i.1 κ.fst + L₂.energy i.2 κ.snd - (L₁.energy k κ.fst + L₂.energy i.2 κ.snd) = L₁.energy i.1 κ.fst - L₁.energy k κ.fst := by ring
        simp only [ite_eq_right b, ite_true, add_zero, hT₁, q, f1]; ring
      · subst b
        have q : L₁.energy i.1 κ.fst + L₂.energy i.2 κ.snd - (L₁.energy i.1 κ.fst + L₂.energy l κ.snd) = L₂.energy i.2 κ.snd - L₂.energy l κ.snd := by ring
        simp only [ite_eq_right a, ite_true, zero_add, hT₂, q, f2]; ring
      · simp only [ite_eq_right a, ite_eq_right b, zero_mul, add_zero]
    simp only [Matrix.of_apply]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun (x : ι₁) (y : ι₂) => if i.1 = x then W₁ s κ.fst i.1 j.1 * T₂ y else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Finset.mul_sum, hT₁, hT₂]
    ring

end Pair

end PhyslibColdAtoms.Scattering
