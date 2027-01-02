/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.ContactModes
import PhyslibColdAtoms.Mixtures.ScaledRemainder
import PhyslibQuantumMechanics.Dynamics.OscillatoryRemainder

/-!
# Energy gaps in the contact remainder

## Overview

Each component of the contact interaction applied to the incident ket
picks up a phase under free evolution. Integrating that phase first
limits the weight of a transfer with energy gap Δ to the smaller of
t/(2ħ) and 2/|Δ|. At zero gap we keep the resonant weight t/(2ħ).

There are d terms, counting the incident label once. A second application
of the interaction to any one of these components gives the same norm
√d (g/L³)². This leaves a sum of scalar weights. Using the time bound
on every weight recovers the estimate for the incoming plane wave.

## Key results

* `pairStateError_le_phase` bounds the state error by the weighted sum.
* `phaseRemainder_le_incoming` compares it with the bound ignoring the gaps.
* `phaseRemainder_lt_incoming_iff` characterises strict improvement.
* `coefficient_phase_error_le` bounds the error in the scaled collision rate.
* `phaseCost_factor` separates the number of sites and the sum of weights.

## Hypotheses

The two masses and the side of the periodic box are positive. Use one
plane wave of each species, diagonal kinetic energies and real mixed
contact coupling. The transfer set is finite and may omit zero. The
state estimate includes t = 0. The scaled rate takes t positive and
coupling εg with ε nonzero.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Constants Real Scattering
open PhyslibQuantumMechanics.ManyParticles PhyslibQuantumMechanics.Dynamics
open Transitions (phaseBound phaseBound_le_time phaseBound_nonneg)

noncomputable section

variable {m₁ m₂ L t : ℝ}

/-- Sum of the bounds on the time-averaged integrated phases, with the
factor 1/ħ included. The set A specifies precisely which sites to count. -/
def phaseSum (μ : ℝ) (K : Space3) (h t : ℝ) (A : Finset (Fin 3 → ℤ)) : ℝ :=
  ∑ q ∈ A, phaseBound ℏ (t / 2) (transferGap μ K h q)

/-- The phase weights are nonnegative at nonnegative observation time. -/
theorem phaseSum_nonneg (μ : ℝ) (K : Space3) (h : ℝ) (ht : 0 ≤ t)
    (A : Finset (Fin 3 → ℤ)) : 0 ≤ phaseSum μ K h t A :=
  Finset.sum_nonneg fun _ _ => phaseBound_nonneg ℏ_pos (by positivity) _

/-- Treating all transfers as resonant gives a bound proportional
to the number of modes. -/
theorem phaseSum_le_time (μ : ℝ) (K : Space3) (h t : ℝ) (A : Finset (Fin 3 → ℤ)) :
    phaseSum μ K h t A ≤ A.card * (t / 2 / ℏ) := by
  simpa only [phaseSum, nsmul_eq_mul] using Finset.sum_le_card_nsmul A
    (fun q => phaseBound ℏ (t / 2) (transferGap μ K h q)) (t / 2 / ℏ)
    (fun _ _ => phaseBound_le_time _ _ _)

/-- Remainder bound retaining the oscillation of each mode. The
incident mode contributes its zero-gap term even if S omits zero. -/
def phaseRemainder (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let A := insert (0 : Fin 3 → ℤ) S
  t / ℏ * (phaseSum (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i)
    (2 * π / L) t A * (√(A.card : ℝ) * (g / L ^ 3) ^ 2))

/-- **Remainder in the one-pair state.** Free evolution resolves the
individual transfers before the second application of the interaction. -/
theorem pairStateError_le_phase (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (g : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    pairStateError m₁ m₂ L g t p i S ≤ phaseRemainder m₁ m₂ L g t p i S := by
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
  obtain ⟨w, hw, he, hv⟩ := contact_modes h₁ h₂ hL g p i S
  have hr := Transitions.interaction_error_modes_le ℏ_pos hH hV
    (sector_eigen εB εF (incoming n) n rfl) (energy := fun q : A => e + Δ q.val) he hw ht
  refine hr.trans_eq ?_
  change t / ℏ * (∑ q : A, phaseBound ℏ (t / 2) (e + Δ q.val - e) *
    ‖(interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card (w q)‖) = _
  change ∀ q : A, ‖(interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card (w q)‖ =
    √(A.card : ℝ) * (g / L ^ 3) ^ 2 at hv
  simp only [add_sub_cancel_left, hv]
  rw [← Finset.sum_mul]
  have hs := Finset.sum_attach A (fun q => phaseBound ℏ (t / 2) (Δ q))
  rw [show (∑ q : A, phaseBound ℏ (t / 2) (Δ q.val)) = _ from hs]
  rfl

private lemma resonant_sum_eq (hL : 0 < L) (g t : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    let A := insert (0 : Fin 3 → ℤ) S
    t / ℏ * (A.card * (t / 2 / ℏ) * (√(A.card : ℝ) * (g / L ^ 3) ^ 2)) =
      incomingRemainder L g t p i S := by
  intro A
  have hd : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  rw [incomingRemainder, pairRemainder_eq hL, eq_div_iff (by positivity : 0 < √(A.card : ℝ)).ne']
  simp only [div_pow, mul_pow, sq_abs]
  unfold A at *
  ring_nf
  rw [Real.sq_sqrt hd.le]
  ring

/-- **Comparison for every finite transfer set.** Keeping the energy gaps
never increases the incoming-state remainder estimate. -/
theorem phaseRemainder_le_incoming (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ) (ht : 0 ≤ t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    phaseRemainder m₁ m₂ L g t p i S ≤ incomingRemainder L g t p i S := by
  have := ℏ_pos
  unfold phaseRemainder
  dsimp only
  grw [phaseSum_le_time]
  exact (resonant_sum_eq hL g t p i S).le

private lemma phaseBound_eq_time_iff (t Δ : ℝ) :
    phaseBound ℏ (t / 2) Δ = t / 2 / ℏ ↔ |Δ| * t ≤ 4 * ℏ := by
  have := ℏ_pos
  by_cases h : Δ = 0
  · simp [h, show 0 ≤ 4 * (ℏ : ℝ) by positivity]
  rw [phaseBound, ite_eq_right h, min_eq_left_iff, div_le_div_iff₀ ℏ_pos (abs_pos.mpr h)]
  constructor <;> intro he <;> linarith

/-- **When the estimate improves strictly.** For nonzero coupling and
positive time, one transfer satisfying |Δ|t > 4ħ is necessary and sufficient
for a strictly smaller remainder bound. This compares bounds only. -/
theorem phaseRemainder_lt_incoming_iff (m₁ m₂ : ℝ) (hL : 0 < L) {g : ℝ} (hg : g ≠ 0)
    (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    phaseRemainder m₁ m₂ L g t p i S < incomingRemainder L g t p i S ↔
      ∃ q ∈ S, 4 * ℏ < |transferGap (reducedMass m₁ m₂)
        (relativeVector m₁ m₂ L p i) (2 * π / L) q| * t := by
  let A := insert (0 : Fin 3 → ℤ) S
  let Δ := transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L)
  have hd : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  have := ℏ_pos
  have hs : phaseSum (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) t A =
      A.card * (t / 2 / ℏ) ↔ ∀ q ∈ A, |Δ q| * t ≤ 4 * ℏ := by
    rw [show (A.card : ℝ) * (t / 2 / ℏ) = ∑ _q ∈ A, t / 2 / ℏ by
      rw [Finset.sum_const, nsmul_eq_mul]]
    unfold phaseSum
    rw [Finset.sum_eq_sum_iff_of_le (fun _ _ => phaseBound_le_time _ _ _)]
    simp only [phaseBound_eq_time_iff, Δ]
  rw [lt_iff_le_and_ne, and_iff_right (phaseRemainder_le_incoming m₁ m₂ hL g ht.le p i S)]
  rw [← resonant_sum_eq hL g t p i S, Ne, phaseRemainder]
  rw [mul_right_inj' (by positivity : (0 : ℝ) < t / ℏ).ne',
    mul_left_inj' (by positivity : 0 < √(A.card : ℝ) * (g / L ^ 3) ^ 2).ne', hs]
  have hz : Δ 0 = 0 := transferGap_zero _ _ _
  simp only [A, Finset.forall_mem_insert, hz, abs_zero, zero_mul,
    show 0 ≤ 4 * (ℏ : ℝ) by positivity, true_and, not_forall, not_le, exists_prop]
  rfl

/-- The energy gaps are independent of the interaction strength. -/
theorem phaseRemainder_scale (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    phaseRemainder m₁ m₂ L (ε * g) t p i S = ε ^ 2 * phaseRemainder m₁ m₂ L g t p i S := by
  unfold phaseRemainder
  dsimp only
  ring

/-- A change in the sign of the scale leaves the state bound unchanged. -/
theorem pairStateError_scaled_le_phase (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (g ε : ℝ) (ht : 0 ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * phaseRemainder m₁ m₂ L g t p i S :=
  (pairStateError_le_phase h₁ h₂ hL (ε * g) ht p i S).trans_eq
    (phaseRemainder_scale m₁ m₂ L g t ε p i S)

/-- **Error in the scaled collision coefficient.** At reference coupling
g the weighted sum determines the cost B of the squared state error. -/
theorem coefficient_phase_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let F := L ^ 3 * finiteRate m₁ m₂ L g t p i S
    let B := perturbationCost L t ε (phaseRemainder m₁ m₂ L g t p i S)
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤ 2 * √(F * B) + B :=
  coefficient_error_of_state h₁ h₂ hL g hε ht p i S
    (pairStateError_scaled_le_phase h₁ h₂ hL g ε ht.le p i S)

/-- **Dependence on the mode count and integrated phases.** The cost
uses the first power of the number of sites per (LQ)³ and the square
of the phase sum per unit volume, for any positive comparison scale Q. -/
theorem phaseCost_factor (m₁ m₂ : ℝ) {Q : ℝ} (hL : 0 < L) (ht : 0 < t) (hQ : 0 < Q)
    (g ε : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let A := insert (0 : Fin 3 → ℤ) S
    let W := phaseSum (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) t A
    perturbationCost L t ε (phaseRemainder m₁ m₂ L g t p i S) =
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
