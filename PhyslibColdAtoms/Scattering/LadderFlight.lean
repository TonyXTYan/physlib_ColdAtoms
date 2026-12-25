/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LadderAtom

/-!
# The flight of a pair through two pulses on the ladders

## Overview

The equation of motion of the two atoms of a pair, when each pulse reaches all rungs, and how the two states of each atom sit among the others.

## Key results

* `LadderFlight` : **the equation of motion of a pair on the ladders**, from the start of the mirror pulses to the end of the splitting pulses.
* `quiet_restrict` : with quiet lasers the two states obey the equation of motion of the two states alone.

## Hypotheses

Those of `PairFlight` in `AtomPlaces`, with any finite set of further rungs for each atom in place of two states only.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The two states among the others -/

section Extend

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂]

/-- The amplitudes of a pair in the two states of each atom, and zero in all others. -/
noncomputable def extend (f : Fin 2 × Fin 2 → Packet S) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : Packet S := j.1.elim (fun a => j.2.elim (fun b => f (a, b)) 0) 0

/-- The states of a pair as rungs. -/
def rung₂ (i : Fin 2 × Fin 2) : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) := (.inl i.1, .inl i.2)

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma extend_cases (f : Fin 2 × Fin 2 → Packet S) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : (∃ i, j = rung₂ i ∧ extend f j = f i) ∨ ((∀ i, j ≠ rung₂ i) ∧ extend f j = 0) := by
  obtain ⟨a | q, b | q'⟩ := j
  · exact .inl ⟨(a, b), rfl, rfl⟩
  · exact .inr ⟨fun i h => by simp [rung₂] at h, rfl⟩
  · exact .inr ⟨fun i h => by simp [rung₂] at h, rfl⟩
  · exact .inr ⟨fun i h => by simp [rung₂] at h, rfl⟩

/-- A sum over all states of the amplitudes of two states. -/
lemma sum_extend_le {f : Fin 2 × Fin 2 → Packet S} {w : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ} {W : ℝ} (hw : ∀ i, w (rung₂ i) ≤ W) (hW : 0 ≤ W) : ∑ j, w j * ‖extend f j‖ ≤ 4 * ‖f‖ * W := by
  have e : ∑ j, w j * ‖extend f j‖ = ∑ i, w (rung₂ i) * ‖f i‖ := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type]
    simp [extend, rung₂]
  rw [e]
  calc _ ≤ ∑ _i : Fin 2 × Fin 2, W * ‖f‖ := Finset.sum_le_sum fun i _ => mul_le_mul (hw i) (norm_le_pi_norm f i) (norm_nonneg _) hW
    _ = _ := by simp; ring

/-- A multiplication that is small wherever there are atoms. -/
lemma norm_mult_le_on {m : S → ℂ} (hm : Tame m) {D : Set S} {C : ℝ} (hC : ∀ κ ∈ D, ‖m κ‖ ≤ C) {f : Packet S} (hf : ∀ᵐ κ, κ ∉ D → f κ = 0) : ‖mult m f‖ ≤ C * ‖f‖ := by
  refine norm_packet_le_of_ae ?_
  filter_upwards [coeFn_mult hm f, hf] with κ h1 h2
  rw [h1, norm_mul]
  by_cases h : κ ∈ D
  · exact mul_le_mul_of_nonneg_right (hC κ h) (norm_nonneg _)
  · rw [h2 h]; simp

lemma mult_off {m : S → ℂ} (hm : Tame m) {D : Set S} {f : Packet S} (hf : ∀ᵐ κ, κ ∉ D → f κ = 0) : ∀ᵐ κ, κ ∉ D → mult m f κ = 0 := by
  filter_upwards [coeFn_mult hm f, hf] with κ h1 h2 h
  rw [h1, h2 h, mul_zero]

end Extend

/-! ## B. The flight -/

section Flight

variable {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ)

/-- **The two atoms of a pair fly through their pulses, and each pulse reaches all rungs of their ladders.** As in `PairFlight`, `a` are the amplitudes during the mirror pulses and `b` those during the
splitting pulses. -/
structure LadderFlight (t σ ρ₀ ρ₁' φ₁ φ₂ : ℝ) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop where
  mirror : (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Moves t 0 σ a
  split : (pairLasers (A₁.splitLadder r₁ φ₁) (A₂.splitLadder r₂ φ₂)).Moves (2 * t) ρ₀ ρ₁' b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (a σ n)

/-- The two states of quiet lasers obey the equation of motion of the two states alone. -/
lemma quiet_restrict {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {L₁ : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ : Lasers (Fin 2 ⊕ ρ₂) S₂} {T s₀ s₁ : ℝ}
    {a : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)} (h : (pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a) : (pairLasers L₁.two L₂.two).Moves T s₀ s₁ fun s i => a s (rung₂ i) := by
  refine ⟨continuousOn_pi.2 fun i => continuousOn_pi.1 h.cont (rung₂ i), fun s hs => hasDerivWithinAt_pi.2 fun i => ?_⟩
  refine (hasDerivWithinAt_pi.1 (h.deriv s hs) (rung₂ i)).congr_deriv ?_
  simp only [Lasers.push]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  have z1 : ∀ x : ρ₁, ∀ y, (pairLasers L₁.quiet L₂.quiet).strength (rung₂ i) (.inr x, y) s = 0 := fun x y => by simp [pairLasers, Lasers.quiet, rung₂]
  have z2 : ∀ x, ∀ y : ρ₂, (pairLasers L₁.quiet L₂.quiet).strength (rung₂ i) (x, .inr y) s = 0 := fun x y => by simp [pairLasers, Lasers.quiet, rung₂]
  simp only [z1, z2, zero_smul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have e1 : (pairLasers L₁.quiet L₂.quiet).strength (rung₂ i) (.inl x, .inl y) s = (pairLasers L₁.two L₂.two).strength i (x, y) s := by
    simp [pairLasers, Lasers.quiet, Lasers.two, rung₂]
  have e2 : (pairLasers L₁.quiet L₂.quiet).profile (rung₂ i) (.inl x, .inl y) = (pairLasers L₁.two L₂.two).profile i (x, y) := by
    simp [pairLasers, Lasers.quiet, Lasers.two, rung₂]
  rw [e1, e2]; rfl

end Flight

end PhyslibColdAtoms.Scattering
