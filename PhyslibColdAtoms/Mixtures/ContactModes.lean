/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactNorm

/-!
# Free energy modes excited by a contact interaction

## Overview

For one incident pair, each transfer adds a lattice vector to the momentum
label of one atom and subtracts it from that of the other. The contact
interaction produces an equal amplitude in every such mode. The kinetic
energy of the centre of mass stays fixed, so each mode's energy gap is
the change in relative kinetic energy.

These orthonormal modes have the same total momentum. The interaction
restricted to their span has rank at most one. Each matrix element is
g/L³, so a second application sends every component of the first sum to
the same vector. The phases accumulated between the two applications
can therefore be added as complex amplitudes before taking a norm.

## Key results

* `transferGap_eq` identifies the relative energy gap with the change in
  the sum of the two one-particle energies.
* `contact_modes_rankOne` gives orthonormal free modes on whose span
  the interaction has constant matrix elements.
* `contact_modes_common` gives the common vector after a second interaction
  and computes its norm.
* `contact_modes` decomposes the perturbed state in the original sector
  and gives the energy and second interaction norm of each component.

## Hypotheses

The two masses and box side are positive. There is one atom of each
species, with diagonal free energies and real contact coupling. The
transfer set is finite. The incident mode is counted exactly once,
and several modes may have the same energy.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Scattering Real
open scoped InnerProductSpace
open PhyslibQuantumMechanics.ManyParticles
open Bogoliubov (kinetic)

noncomputable section

variable {m₁ m₂ L : ℝ}

/-- Change in relative kinetic energy for a transfer of q lattice steps
at wave-vector spacing h, with incoming relative wave vector K. -/
def transferGap (μ : ℝ) (K : Space3) (h : ℝ) (q : Fin 3 → ℤ) : ℝ :=
  kinetic μ ‖K + BoxSum.point h q‖ - kinetic μ ‖K‖

/-- The incident mode has zero energy gap. -/
@[simp] theorem transferGap_zero (μ : ℝ) (K : Space3) (h : ℝ) :
    transferGap μ K h 0 = 0 := by
  have hz : BoxSum.point h (0 : Fin 3 → ℤ) = 0 := by ext i; simp [BoxSum.point]
  rw [transferGap, hz, add_zero, sub_self]

/-- **Energy of a transfer.** The relative energy gap equals the total
change in the kinetic energies of the two atoms, including at q = 0. -/
theorem transferGap_eq (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (p i q : Fin 3 → ℤ) :
    transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) q =
      boxEnergy m₁ L (p + q) + boxEnergy m₂ L (i - q) -
        (boxEnergy m₁ L p + boxEnergy m₂ L i) := by
  have hm : p + q + (i - q) = p + i := by abel
  have hs := relative_shift h₁ h₂ hL hm
  rw [add_sub_cancel_left] at hs
  rw [transferGap, relative_gap h₁ h₂ L hm, ← hs, norm_relativeVector h₁ h₂,
    norm_relativeVector h₁ h₂]

private lemma energy_matched {d : ℕ} (εB εF : Fin d → ℝ) (j : Fin d) :
    energy εB εF ({j}, Finsupp.single j 1) = εB j + εF j := by
  simp [energy, Finsupp.single_apply]

/-- **Contact interaction on the orthonormal transfer modes.** The
incident ket and each mode have the same image under V, namely g/L³
times the sum of these modes. The norm of this vector is √d |g/L³|,
where d counts the incident mode once. -/
theorem contact_modes_rankOne (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let A := insert (0 : Fin 3 → ℤ) S
    let P := fun j => p + labelAt S j
    let K := fun j => i - labelAt S j
    let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
    let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let x := incoming n
    let e := energy εB εF n
    ∃ w : A → ↥(sector (Fin A.card) (Fin A.card) (∑ j, n.2 j) n.1.card),
      Orthonormal ℂ w ∧
      (∀ q, H₀ (w q) = ((e + transferGap (reducedMass m₁ m₂)
        (relativeVector m₁ m₂ L p i) (2 * π / L) q.val : ℝ) : ℂ) • w q) ∧
      V x = ((g / L ^ 3 : ℝ) : ℂ) • ∑ q, w q ∧
      (∀ q, V (w q) = V x) ∧ ‖V x‖ = √(A.card : ℝ) * |g / L ^ 3| := by
  intro A P K a n εB εF H₀ V x e
  let y : Fin A.card → ↥(sector (Fin A.card) (Fin A.card) (∑ j, n.2 j) n.1.card) :=
    fun j => ⟨Fock.ket ({j}, Finsupp.single j 1),
      ket_mem (by simp [n, Finsupp.single_apply]) (by simp [n])⟩
  have hP : Function.Injective P := fun _ _ h =>
    A.equivFin.symm.injective (Subtype.ext (add_left_cancel h))
  have hd : ∀ j k, P j + K j = P k + K k := by
    intro j k
    unfold P K
    abel
  refine ⟨fun q => y (A.equivFin q), ?_, ?_, ?_, ?_,
    norm_onPair_ket P K g (pow_pos hL 3) hP hd a⟩
  · rw [orthonormal_iff_ite]
    intro u v
    change ⟪Fock.ket ({A.equivFin u}, Finsupp.single (A.equivFin u) 1),
      Fock.ket ({A.equivFin v}, Finsupp.single (A.equivFin v) 1)⟫_ℂ = _
    rw [Fock.inner_ket]
    by_cases hu : u = v <;> simp [hu]
  · intro q
    have he : energy εB εF ({A.equivFin q}, Finsupp.single (A.equivFin q) 1) =
        e + transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) q.val := by
      unfold e n
      rw [energy_matched, energy_matched, transferGap_eq h₁ h₂ hL]
      simp [εB, εF, P, K, a, A, labelAt]
    rw [show H₀ (y (A.equivFin q)) = _ from
      sector_eigen εB εF (y (A.equivFin q)) ({A.equivFin q}, Finsupp.single (A.equivFin q) 1) rfl,
      he]
  · rw [Equiv.sum_comp]
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, Submodule.coe_sum]
    exact interaction_matched_ket P K g (pow_pos hL 3) hP hd a
  · intro q
    apply Subtype.ext
    exact (interaction_matched_ket P K g (pow_pos hL 3) hP hd (A.equivFin q)).trans
      (interaction_matched_ket P K g (pow_pos hL 3) hP hd a).symm

/-- **Common image of the excited modes.** Write Vx as a sum of free
eigenvectors indexed by transfer. Applying V to each summand gives the
same vector, of norm √d (g/L³)², where d counts the labels including zero.
The eigenvalues may coincide. -/
theorem contact_modes_common (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let A := insert (0 : Fin 3 → ℤ) S
    let P := fun j => p + labelAt S j
    let K := fun j => i - labelAt S j
    let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
    let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let x := incoming n
    let e := energy εB εF n
    ∃ (w : A → ↥(sector (Fin A.card) (Fin A.card) (∑ j, n.2 j) n.1.card))
      (z : ↥(sector (Fin A.card) (Fin A.card) (∑ j, n.2 j) n.1.card)),
      V x = ∑ q, w q ∧
      (∀ q, H₀ (w q) = ((e + transferGap (reducedMass m₁ m₂)
        (relativeVector m₁ m₂ L p i) (2 * π / L) q.val : ℝ) : ℂ) • w q) ∧
      (∀ q, V (w q) = z) ∧ ‖z‖ = √(A.card : ℝ) * (g / L ^ 3) ^ 2 := by
  intro A P K a n εB εF H₀ V x e
  obtain ⟨w, _, he, hw, hv, hz⟩ := contact_modes_rankOne h₁ h₂ hL g p i S
  refine ⟨fun q => ((g / L ^ 3 : ℝ) : ℂ) • w q, ((g / L ^ 3 : ℝ) : ℂ) • V x,
    ?_, ?_, ?_, ?_⟩
  · rw [← Finset.smul_sum]
    exact hw
  · intro q
    rw [map_smul, he, smul_comm]
  · intro q
    rw [map_smul, hv]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hz, mul_left_comm, ← sq, sq_abs]

/-- **Free modes in the interaction applied to one incident ket.** Each
component has the free energy of the incoming pair plus its transfer gap.
Applying the interaction to any one component gives norm √d (g/L³)²,
where d counts all the transfer labels including zero. -/
theorem contact_modes (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let A := insert (0 : Fin 3 → ℤ) S
    let P := fun j => p + labelAt S j
    let K := fun j => i - labelAt S j
    let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
    let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
    let εB := fun j => boxEnergy m₁ L (P j)
    let εF := fun j => boxEnergy m₂ L (K j)
    let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
    let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
    let x := incoming n
    let e := energy εB εF n
    ∃ w : A → ↥(sector (Fin A.card) (Fin A.card) (∑ j, n.2 j) n.1.card),
      V x = ∑ q, w q ∧
      (∀ q, H₀ (w q) = ((e + transferGap (reducedMass m₁ m₂)
        (relativeVector m₁ m₂ L p i) (2 * π / L) q.val : ℝ) : ℂ) • w q) ∧
      ∀ q, ‖V (w q)‖ = √(A.card : ℝ) * (g / L ^ 3) ^ 2 := by
  intro A P K a n εB εF H₀ V x e
  obtain ⟨w, z, hw, he, hv, hz⟩ := contact_modes_common h₁ h₂ hL g p i S
  exact ⟨w, hw, he, fun q => (congrArg norm (hv q)).trans hz⟩

end

end PhyslibColdAtoms.Mixtures.Contact
