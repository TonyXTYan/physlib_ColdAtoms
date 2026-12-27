/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CoherentWeight
import PhyslibQuantumMechanics.Dynamics.CoherentRemainder

/-!
# A coherent error estimate for a contact pair

## Overview

Let d count the distinct transfers, including the incident site once.
For the one-pair contact interaction each of the d components after
the first interaction has the same image under a second application.
This common vector has norm √d (g/L³)². The full residual at each time
is therefore controlled by a single complex sum over the transfers.

The error after the first Dyson correction is bounded by the product
of t/ħ, the mean norm of this sum and the norm of the common vector.
At positive time with nonzero coupling, a single nonzero gap suffices
for a strict improvement over separate phase bounds. This comparison
also applies when the mode with zero transfer is omitted from the list
of observed transitions.

## Key results

* `pairStateError_le_coherent` bounds the error of the state.
* `coherentRemainder_le_phase` and `coherentRemainder_lt_phase_iff`
  compare the two bounds for any finite set of labels.
* `coherentCost_lt_of_covers` gives strict improvement for sets
  covering at least the first lattice step.
* `coefficient_coherent_error_le` transfers the estimate to the rate.
* `coherentCost_factor` separates the site count and the coherent weight.

## Hypotheses

One atom of each species occupies a plane wave in a periodic box with
positive masses and side L, free kinetic energies and real contact
coupling g. The state bound takes nonnegative time. The scaled rate
uses positive time and nonzero coupling scale ε. A smaller upper bound
does not establish a lower bound on the error of the approximation.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Real Scattering
open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open Transitions (phaseIntegral)

noncomputable section

variable {m₁ m₂ L t g ε Q : ℝ}

/-- Error bound retaining interference between transfers. The incident
label is included in the sum even if S omits zero. -/
def coherentRemainder (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let A := insert (0 : Fin 3 → ℤ) S
  t / ℏ * (coherentWeight (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
    (2 * π / L) t A * (√(A.card : ℝ) * (g / L ^ 3) ^ 2))

/-- **Coherent bound on the whole state.** All intermediate transfers
return to the same vector under the second contact interaction. -/
theorem pairStateError_le_coherent (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    pairStateError m₁ m₂ L g t p i S ≤ coherentRemainder m₁ m₂ L g t p i S := by
  let A := insert (0 : Fin 3 → ℤ) S
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
  let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let e := energy εB εF n
  let Δ := transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L)
  have hH := (free εB εF).selfAdjoint (free_hermitian εB εF) (∑ j, n.2 j) n.1.card
  have hV := (interaction P K g (L ^ 3)).selfAdjoint
    (hermitian P K g (pow_pos hL 3)) (∑ j, n.2 j) n.1.card
  obtain ⟨w, z, hw, he, hv, hz⟩ := contact_modes_common h₁ h₂ hL g p i S
  have hr := Transitions.interaction_error_common_le ℏ_pos hH hV
    (sector_eigen εB εF (incoming n) n rfl) (energy := fun q : A => e + Δ q.val) he hw hv ht
  refine hr.trans_eq ?_
  have hs (s : ℝ) : (∑ q : A, phaseIntegral ℏ s (e - (e + Δ q.val))) =
      ∑ q ∈ A, phaseIntegral ℏ s (-Δ q) := by
    simp only [sub_add_cancel_left]
    exact Finset.sum_attach A (fun q => phaseIntegral ℏ s (-Δ q))
  change (∫ s in (0 : ℝ)..t, ‖∑ q : A, phaseIntegral ℏ s (e - (e + Δ q.val))‖) * ‖z‖ / ℏ = _
  simp_rw [hs, hz]
  change _ = t / ℏ * (((∫ s in (0 : ℝ)..t, ‖∑ q ∈ A, phaseIntegral ℏ s (-Δ q)‖) / t) *
    (√(A.card : ℝ) * (g / L ^ 3) ^ 2))
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp
  · have := ℏ_pos
    field_simp
    exact mul_right_comm _ _ _

/-- The comparison holds at all nonnegative times, including zero. -/
theorem coherentRemainder_le_phase (m₁ m₂ L g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    coherentRemainder m₁ m₂ L g t p i S ≤ phaseRemainder m₁ m₂ L g t p i S := by
  unfold coherentRemainder phaseRemainder
  dsimp only
  have := ℏ_pos
  grw [coherentWeight_le_phaseSum _ _ _ ht]

/-- **Strict improvement at every positive time.** Only the case where
all retained transfers are resonant gives equality for nonzero g. -/
theorem coherentRemainder_lt_phase_iff (m₁ m₂ : ℝ) (hL : 0 < L) (hg : g ≠ 0)
    (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    coherentRemainder m₁ m₂ L g t p i S < phaseRemainder m₁ m₂ L g t p i S ↔
      ∃ q ∈ S, transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) q ≠ 0 := by
  let A := insert (0 : Fin 3 → ℤ) S
  have hd : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  unfold coherentRemainder phaseRemainder
  dsimp only
  rw [mul_lt_mul_iff_right₀ (div_pos ht ℏ_pos),
    mul_lt_mul_iff_left₀ (by positivity : 0 < √(A.card : ℝ) * (g / L ^ 3) ^ 2),
    coherentWeight_lt_phaseSum_iff _ _ _ ht (Finset.mem_insert_self ..)]
  simp only [Finset.exists_mem_insert, transferGap_zero, ne_eq, not_true_eq_false, false_or]

/-- The phase weights are independent of the coupling, so the state
bound scales quadratically with the real coupling scale ε. -/
theorem coherentRemainder_scale (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    coherentRemainder m₁ m₂ L (ε * g) t p i S =
      ε ^ 2 * coherentRemainder m₁ m₂ L g t p i S := by
  unfold coherentRemainder
  dsimp only
  ring

/-- Error of the state at the actual coupling εg in terms of the
estimate at reference coupling g. -/
theorem pairStateError_scaled_le_coherent (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (g ε : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * coherentRemainder m₁ m₂ L g t p i S :=
  (pairStateError_le_coherent h₁ h₂ hL (ε * g) ht p i S).trans_eq
    (coherentRemainder_scale m₁ m₂ L g t ε p i S)

/-- **A strict reduction of the squared error bound.** At every
positive time the first lattice step suffices. Both the scale and
the reference coupling must be nonzero. -/
theorem coherentCost_lt_of_covers (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (hg : g ≠ 0) (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
    {S : Finset (Fin 3 → ℤ)} (hQ : 2 * π / L ≤ Q) (hS : Covers (2 * π / L) Q S) :
    perturbationCost L t ε (coherentRemainder m₁ m₂ L g t p i S) <
      perturbationCost L t ε (phaseRemainder m₁ m₂ L g t p i S) := by
  have hμ := reducedMass_pos h₁ h₂
  obtain ⟨q, hq, hp⟩ := exists_pos_transferGap_of_covers (K := relativeVector m₁ m₂ L p i)
    hμ (div_pos two_pi_pos hL) hQ hS
  have hd := (coherentRemainder_lt_phase_iff m₁ m₂ hL hg ht p i S).mpr ⟨q, hq, hp.ne'⟩
  have hz := le_trans (by unfold pairStateError; dsimp only; exact norm_nonneg _)
    (pairStateError_le_coherent h₁ h₂ hL g ht.le p i S)
  rw [perturbationCost, perturbationCost, mul_pow ε, mul_pow ε]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hd hz (by decide : 2 ≠ 0)) (sq_pos_of_ne_zero hε)) (by positivity)

/-- **Finite error in the scaled coefficient.** The coherent bound
controls both the squared remainder and its interference with the
leading amplitudes. -/
theorem coefficient_coherent_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let F := L ^ 3 * finiteRate m₁ m₂ L g t p i S
    let B := perturbationCost L t ε (coherentRemainder m₁ m₂ L g t p i S)
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤ 2 * √(F * B) + B :=
  coefficient_error_of_state h₁ h₂ hL g hε ht p i S
    (pairStateError_scaled_le_coherent h₁ h₂ hL g ε ht.le p i S)

/-- **Factoring the cost.** For any comparison scale Q, the density
of transfer labels enters linearly and the coherent weight per unit
volume enters quadratically. -/
theorem coherentCost_factor (m₁ m₂ : ℝ) (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let A := insert (0 : Fin 3 → ℤ) S
    let W := coherentWeight (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) t A
    perturbationCost L t ε (coherentRemainder m₁ m₂ L g t p i S) =
      ε ^ 2 * t * Q ^ 3 * (g ^ 4 / ℏ ^ 2 * ((A.card : ℝ) / (L * Q) ^ 3) * (W / L ^ 3) ^ 2) := by
  intro A W
  change L ^ 3 / t * (ε * (t / ℏ * (W * (√(A.card : ℝ) * (g / L ^ 3) ^ 2)))) ^ 2 = _
  have := ℏ_pos
  field_simp
  ring_nf
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

end

end PhyslibColdAtoms.Mixtures.Contact
