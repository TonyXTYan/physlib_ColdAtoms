/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.Contact

/-!
# Finite-time scattering in a Bose–Fermi mixture

## Overview

Take a diagonal free Hamiltonian and switch on the mixed contact interaction.
The two occupation kets connected by an allowed transfer have a free energy
difference equal to the energy gained by the two moving particles. The squared
first-order amplitude has the squared sinc line shape at that detuning.
The error estimate uses the norm of the whole contact interaction on the
fixed-population sector, including couplings to all other configurations.

## Key results

* `free_ket` proves the free energy of an occupation ket.
* `energy_gap` cancels the contributions from all spectator particles.
* `transition_bound` gives the leading probability and its absolute error
  for the exact evolution at any nonnegative time.

## Hypotheses

The mode sets are finite. The free mode energies and the real coupling
are given and time independent. The box volume and Planck constant are
positive. Both species change mode, the two incoming particles are present
and the fermion destination is vacant. The result concerns a single
transition in a finite box. It makes no assumption of a continuum of energies.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open scoped InnerProductSpace Real

noncomputable section

variable {B F : Type*} [DecidableEq B] [LinearOrder F] (εB : B → ℝ) (εF : F → ℝ)

/-- The free one-body Hamiltonian with the assigned energies in each species. -/
def free : Coefficients B F :=
  ⟨Matrix.diagonal (fun p => (εB p : ℂ)), Matrix.diagonal (fun k => (εF k : ℂ)), 0, 0, 0⟩

/-- Real one-body energies give Hermitian coefficient matrices. -/
theorem free_hermitian : (free εB εF).Hermitian := by
  refine ⟨Matrix.isHermitian_diagonal_iff.mpr ?_, Matrix.isHermitian_diagonal_iff.mpr ?_,
    Matrix.isHermitian_zero, Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩ <;>
    simp [isSelfAdjoint_iff]

variable [Fintype B] {p q : B} {k l : F}

/-- Sum of the one-particle energies, counted with the occupations in the ket. -/
def energy (i : Label B F) : ℝ :=
  (∑ p, εB p * i.2 p) + ∑ k ∈ i.1, εF k

omit [LinearOrder F] in
private theorem add_boson_energy (n : B →₀ ℕ) (q : B) :
    (∑ b, εB b * ((n + Finsupp.single q 1 : B →₀ ℕ) b)) =
      (∑ b, εB b * n b) + εB q := by
  simp [mul_add, Finset.sum_add_distrib, Finsupp.single_apply]

/-- Every spectator's energy cancels from the gap between the two kets. The
fermion destination must be vacant after removal, which allows `k = l`. -/
theorem energy_gap (i : Label B F) (q : B) (hp : i.2 p ≠ 0)
    (hk : k ∈ i.1) (hl : l ∉ i.1.erase k) :
    energy εB εF (Fock.collisionLabel i p q k l) - energy εB εF i =
      εB q + εF l - (εB p + εF k) := by
  have hle : Finsupp.single p 1 ≤ i.2 :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hp)
  have hb := add_boson_energy εB (i.2 - Finsupp.single p 1) p
  rw [tsub_add_cancel_of_le hle] at hb
  simp only [energy, Fock.collisionLabel, add_boson_energy, Finset.sum_insert hl,
    hb, ← Finset.sum_erase_add _ εF hk]
  ring

variable [Fintype F]

/-- The occupation kets are eigenvectors of the full free Hamiltonian. -/
theorem free_ket (i : Label B F) :
    (free εB εF).hamiltonian (Fock.ket i) = (energy εB εF i : ℂ) • Fock.ket i := by
  have hb (p : B) : Fock.raise p (Fock.lower p (Fock.ket i)) = (i.2 p : ℂ) • Fock.ket i :=
    Fock.hasNumbers_ket i p
  have hf (k : F) : Fock.fill k (Fock.empty k (Fock.ket i)) =
      if k ∈ i.1 then Fock.ket i else 0 := by
    split
    · exact (Fock.isFilled_ket i).number_of_mem (k := k) ‹k ∈ i.1›
    · simp [Fock.empty, ‹k ∉ i.1›]
  simp only [Coefficients.hamiltonian, free, block, Matrix.diagonal_apply,
    Matrix.zero_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const_zero, add_zero, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, hb, hf, smul_ite, smul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]
  simp [energy, smul_smul, Finset.sum_smul, add_smul]

/-- An occupation ket in the sector of its two total particle numbers. -/
def incoming (i : Label B F) : sector B F (∑ b, i.2 b) i.1.card :=
  ⟨Fock.ket i, ket_mem rfl rfl⟩

omit [Fintype F] in
/-- The outgoing occupation ket belongs to the same sector as the incoming ket.
The transfer is assumed allowed, independently of the interaction strength. -/
theorem outgoing_mem (i : Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
    (hk : k ∈ i.1) (hl : l ∉ i.1) :
    Fock.ket (Fock.collisionLabel i p q k l) ∈ sector B F (∑ b, i.2 b) i.1.card := by
  have hkl : k ≠ l := fun e => hl (e ▸ hk)
  have h : Fock.modes.collision p q k l (Fock.ket i) ∈ sector B F (∑ b, i.2 b) i.1.card :=
    mixed_collision (incoming i).property q l p k
  have hne := (Fock.modes.collision_ne_zero_iff (Fock.hasNumbers_ket i) (Fock.isFilled_ket i)
    (by intro h; simpa [h] using Fock.norm_ket i) hpq hkl).mpr ⟨hp, hk, hl⟩
  rw [Fock.collision_ket i hpq hkl] at h hne
  exact (Submodule.smul_mem_iff _ (left_ne_zero_of_smul hne)).mp h

/-- The outgoing occupation ket in the same sector as the incoming ket. -/
def outgoing (i : Label B F) (hpq : p ≠ q) (hp : i.2 p ≠ 0)
    (hk : k ∈ i.1) (hl : l ∉ i.1) : sector B F (∑ b, i.2 b) i.1.card :=
  ⟨Fock.ket (Fock.collisionLabel i p q k l), outgoing_mem i hpq hp hk hl⟩

/-- Restriction to the sector preserves the free eigenvalue of an occupation ket. -/
theorem sector_eigen {n m : ℕ} (x : sector B F n m) (i : Label B F)
    (hx : (x : Fock B F) = Fock.ket i) :
    (free εB εF).onSector n m x = (energy εB εF i : ℂ) • x := by
  apply Subtype.ext
  rw [Coefficients.onSector_apply, Submodule.coe_smul_of_tower, hx, free_ket]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (P : B → ι → ℤ) (K : F → ι → ℤ) (g : ℝ) {Ω ħ t : ℝ}

/-- **Finite-time contact scattering.** For an allowed occupation transfer the
squared first-order amplitude is `w (t/ħ)² sinc²(Δt/(2ħ))`, even at zero detuning.
The error estimate compares it to the exact transition probability on the whole
sector. It can be large when `t ‖V‖ / ħ` is large. -/
theorem transition_bound (hΩ : 0 < Ω) (hħ : 0 < ħ) (ht : 0 ≤ t) (i : Label B F)
    (hpq : p ≠ q) (hp : i.2 p ≠ 0) (hk : k ∈ i.1) (hl : l ∉ i.1) :
    let H₀ := (free εB εF).onSector (∑ b, i.2 b) i.1.card
    let V := (interaction P K g Ω).onSector (∑ b, i.2 b) i.1.card
    let x := incoming i
    let y := outgoing i hpq hp hk hl
    let Δ := εB q + εF l - (εB p + εF k)
    let w := if P q + K l = P p + K k then (g / Ω) ^ 2 * (i.2 p : ℝ) * (1 + i.2 q) else 0
    let P₁ := Transitions.firstProbability ħ t Δ w
    let δ := (t * ‖V‖ / ħ) ^ 2 / 2
    ‖Transitions.firstAmplitude ħ H₀ V x y t‖ ^ 2 = P₁ ∧
      |‖⟪y, evol ħ (H₀ + V) t x⟫_ℂ‖ ^ 2 - P₁| ≤ δ * (2 * √P₁ + δ) := by
  let j := Fock.collisionLabel i p q k l
  let x := incoming i
  let y := outgoing i hpq hp hk hl
  have hH := (free εB εF).selfAdjoint (free_hermitian εB εF) (∑ b, i.2 b) i.1.card
  have hV := (interaction P K g Ω).selfAdjoint (hermitian P K g hΩ) (∑ b, i.2 b) i.1.card
  have hx := sector_eigen εB εF x i rfl
  have hy := sector_eigen εB εF y j rfl
  have horth : ⟪y, x⟫_ℂ = 0 := by
    change ⟪Fock.ket j, Fock.ket i⟫_ℂ = 0
    apply (Fock.isFilled_ket j).inner_eq_zero_of_mem (Fock.isFilled_ket i)
      (Finset.mem_insert_self _ _) hl
  have hw : ‖⟪y, (interaction P K g Ω).onSector (∑ b, i.2 b) i.1.card x⟫_ℂ‖ ^ 2 =
      if P q + K l = P p + K k then (g / Ω) ^ 2 * (i.2 p : ℝ) * (1 + i.2 q) else 0 :=
    normSq_matrix P K g hΩ i hpq hp hk hl
  have hΔ : energy εB εF j - energy εB εF i = εB q + εF l - (εB p + εF k) :=
    energy_gap εB εF i q hp hk (fun h => hl (Finset.mem_of_mem_erase h))
  have herr := Transitions.transition_error_le hħ hH hV hx hy
    (show ‖x‖ = 1 from Fock.norm_ket i) (show ‖y‖ = 1 from Fock.norm_ket j) horth ht
  rw [hw, hΔ] at herr
  exact ⟨by rw [Transitions.firstOrder_norm_sq hH hx hy, hw, hΔ], herr⟩

end

end PhyslibColdAtoms.Mixtures.Contact
