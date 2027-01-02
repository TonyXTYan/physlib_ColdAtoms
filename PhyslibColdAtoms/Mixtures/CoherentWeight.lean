/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.PhaseRemainder
import PhyslibColdAtoms.Mixtures.TransferWindow
import PhyslibQuantumMechanics.Dynamics.PhaseInterference

/-!
# Interference in a sum over momentum transfers

## Overview

In a contact collision every free mode excited by the incoming pair
has the same image under a second application of the interaction.
The complex amplitudes therefore add. Average the norm of this sum
over the observation interval. The free propagation of each mode
reverses the sign of the energy gap in its integrated phase.

The incident label contributes at zero gap. Any mode with nonzero gap
makes the average strictly smaller than the sum of the individual
averages, even at arbitrarily short positive times. A set covering
the first lattice shell always includes such a mode.

## Key results

* `coherentWeight` averages the norm of the complex sum.
* `coherentWeight_le_phaseSum` compares it with the separate phase bounds.
* `coherentWeight_lt_phaseSum_iff` characterises strict improvement
  when the incident label is included.
* `coherentWeight_lt_of_covers` gives strict improvement by coverage alone.

## Hypotheses

The set of labels is finite. The strict comparison requires positive
time. The geometric criterion assumes positive reduced mass and spacing
and includes all nonzero transfers through at least one lattice step.
All comparisons concern error estimates.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Real Scattering
open PhyslibQuantumMechanics.Dynamics.Transitions

noncomputable section

variable {μ h t Q : ℝ} {K : Space3} {A S : Finset (Fin 3 → ℤ)}

/-- **Mean coherent weight.** Sum the return amplitudes at each time
before taking a norm. At time zero the weight is defined to be zero. -/
def coherentWeight (μ : ℝ) (K : Space3) (h t : ℝ) (A : Finset (Fin 3 → ℤ)) : ℝ :=
  (∫ s in (0 : ℝ)..t, ‖∑ q ∈ A, phaseIntegral ℏ s (-transferGap μ K h q)‖) / t

/-- The averaged weight is nonnegative. -/
theorem coherentWeight_nonneg (μ : ℝ) (K : Space3) (h : ℝ) (ht : 0 ≤ t)
    (A : Finset (Fin 3 → ℤ)) : 0 ≤ coherentWeight μ K h t A :=
  div_nonneg (intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _) ht

private lemma sum_integrals_le (μ : ℝ) (K : Space3) (h : ℝ) (ht : 0 ≤ t)
    (A : Finset (Fin 3 → ℤ)) :
    (∑ q : A, ∫ s in (0 : ℝ)..t, ‖phaseIntegral ℏ s (-transferGap μ K h q.val)‖) ≤
      t * phaseSum μ K h t A := by
  unfold phaseSum
  rw [← Finset.sum_attach A (fun q => phaseBound ℏ (t / 2) (transferGap μ K h q)),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => by
    simpa only [phaseBound_neg] using
      integral_norm_phaseIntegral_le ℏ_pos ht (-transferGap μ K h q.val)

private lemma coherentWeight_attach (μ : ℝ) (K : Space3) (h t : ℝ) (A : Finset (Fin 3 → ℤ)) :
    coherentWeight μ K h t A =
      (∫ s in (0 : ℝ)..t, ‖∑ q : A, phaseIntegral ℏ s (-transferGap μ K h q.val)‖) / t := by
  unfold coherentWeight
  congr 1
  refine intervalIntegral.integral_congr fun s _ => congrArg norm ?_
  exact (Finset.sum_attach A (fun q => phaseIntegral ℏ s (-transferGap μ K h q))).symm

/-- **Comparison at finite time.** The coherent sum never costs more
than the sum of the individual midpoint bounds. -/
theorem coherentWeight_le_phaseSum (μ : ℝ) (K : Space3) (h : ℝ) (ht : 0 ≤ t)
    (A : Finset (Fin 3 → ℤ)) :
    coherentWeight μ K h t A ≤ phaseSum μ K h t A := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simpa only [coherentWeight, div_zero] using phaseSum_nonneg μ K h le_rfl A
  rw [coherentWeight_attach, div_le_iff₀ ht, mul_comm]
  exact (integral_norm_sum_phaseIntegral_le ℏ ht.le
    (fun q : A => -transferGap μ K h q.val)).trans (sum_integrals_le μ K h ht.le A)

/-- **Resonance is the only equality case in the presence of the
incident mode.** A nonzero gap forces strict interference even if
the separate midpoint bound still uses t/(2ħ) on every mode. -/
theorem coherentWeight_lt_phaseSum_iff (μ : ℝ) (K : Space3) (h : ℝ) (ht : 0 < t)
    (hz : (0 : Fin 3 → ℤ) ∈ A) :
    coherentWeight μ K h t A < phaseSum μ K h t A ↔
      ∃ q ∈ A, transferGap μ K h q ≠ 0 := by
  rw [coherentWeight_attach, div_lt_iff₀ ht, mul_comm]
  constructor
  · intro hlt
    by_contra! hall
    have hs : phaseSum μ K h t A = A.card * (t / 2 / ℏ) := by
      unfold phaseSum
      rw [Finset.sum_congr rfl (g := fun _ => t / 2 / ℏ)
        (fun q hq => by rw [hall q hq, phaseBound_zero]), Finset.sum_const, nsmul_eq_mul]
    have he : (∫ s in (0 : ℝ)..t, ‖∑ q : A, phaseIntegral ℏ s (-transferGap μ K h q.val)‖) =
        (A.card : ℝ) * (t ^ 2 / 2 / ℏ) := by
      calc
        _ = ∫ s in (0 : ℝ)..t, (A.card : ℝ) * (s / ℏ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le ht.le] at hs
          simp only [fun q : A => hall q.val q.property, neg_zero, Finset.sum_const,
            nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, norm_mul, Complex.norm_natCast,
            norm_phaseIntegral ℏ_pos hs.1, zero_mul, zero_div, Real.sinc_zero, abs_one, mul_one]
        _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id]; ring
    rw [he, hs] at hlt
    exact hlt.ne (by ring)
  · rintro ⟨q, hq, hne⟩
    refine lt_of_lt_of_le ?_ (sum_integrals_le μ K h ht.le A)
    rw [integral_norm_sum_phaseIntegral_lt_iff ℏ_pos ht
      (fun q : A => -transferGap μ K h q.val)]
    exact ⟨⟨q, hq⟩, ⟨0, hz⟩, by simpa using hne⟩

/-- Covering all transfers through the first lattice step guarantees
strict improvement at every positive time and every incident momentum. -/
theorem coherentWeight_lt_of_covers (hμ : 0 < μ) (K : Space3) (hh : 0 < h)
    (ht : 0 < t) (hQ : h ≤ Q) (hS : Covers h Q S) :
    coherentWeight μ K h t (insert 0 S) < phaseSum μ K h t (insert 0 S) := by
  obtain ⟨q, hq, hpos⟩ := exists_pos_transferGap_of_covers (K := K) hμ hh hQ hS
  exact (coherentWeight_lt_phaseSum_iff μ K h ht (Finset.mem_insert_self ..)).mpr
    ⟨q, Finset.mem_insert_of_mem hq, hpos.ne'⟩

end

end PhyslibColdAtoms.Mixtures.Contact
