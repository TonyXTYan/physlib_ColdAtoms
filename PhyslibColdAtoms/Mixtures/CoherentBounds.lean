/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.CoherentLower
import PhyslibColdAtoms.Mixtures.PhaseEstimate
import PhyslibColdAtoms.Mixtures.PhaseRate

/-!
# Growth of the coherent sum in periodic boxes

## Overview

The modes in a fixed cube containing all resonances have a total phase
weight per unit volume bounded by a constant times log t. This follows
by integrating the leading probabilities from log t to t. Outside the
cube the gaps are positive. An inverse-square sum bounds the remaining
weight by a term linear in the cut-off Q.

There is also a lower bound. The real projection of the amplitudes
outside the fixed cube has one sign. The modes of a smaller cube
inside the cut-off already contribute at least a positive constant
times Q, apart from the possible loss in the resonant region. Together
these estimates bound the coherent weight per unit volume between
b Q − C log t and E Q + C log t with b positive.

## Key results

* `coherentWeight_volume_le` uses a finite rate bound on a time interval.
* `eventually_coherentWeight_bounds` gives both sides for growing boxes.

## Hypotheses

One atom of each species has free kinetic energy in a periodic box.
The masses and box scales are positive. For the finite upper estimate
the leading rate at unit reference coupling times the volume is bounded
on [r,t] and the radius R is at least four times the relative wave number.
For the two-sided result let side L, time t and cut-off Q grow with
t²/L tending to zero and a limiting relative speed. Cover all nonzero
transfers through Q and bound the site count including zero per (LQ)³.
No lower bound on the true error is claimed.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open scoped Topology

variable {m₁ m₂ D : ℝ}

/-- **Finite upper bound.** A bound B on the leading coefficient at
unit reference coupling from time r to time t controls the inner cube.
The bound D on the site count per (LQ)³ controls additional sites. -/
theorem coherentWeight_volume_le {L t r Q R B : ℝ} {S : Finset (Fin 3 → ℤ)}
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (hr : 0 < r) (hrt : r ≤ t)
    (hQ : 0 < Q) (hR : 0 < R) (p i : Fin 3 → ℤ)
    (hK : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R)
    (hD : ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤ D)
    (hF : ∀ s ∈ Set.Icc r t, L ^ 3 * finiteRate m₁ m₂ L 1 s p i S ≤ B) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    coherentWeight μ K (2 * π / L) t (insert 0 S) / L ^ 3 ≤
      (R / π + 3 / L) ^ 3 * (2 * r / ℏ) +
      8 * ℏ * ((B + t / (L ^ 3 * ℏ ^ 2)) * log (t / r)) +
      Q * (8 * μ / ℏ ^ 2 * (26 * (1 + 2 * π / (L * Q)) / (2 * π) ^ 3 + D)) := by
  intro μ K
  let A := insert (0 : Fin 3 → ℤ) S
  let N := cutoffCube (2 * π / L) R
  have := ℏ_pos
  refine (div_le_div_of_nonneg_right
    (coherentWeight_le_phaseSum μ K _ (hr.trans_le hrt).le A) (pow_pos hL 3).le).trans ?_
  refine (phaseSum_volume_split_le (reducedMass_pos h₁ h₂) hL t hQ hR hK hD).trans
    (add_le_add ?_ le_rfl)
  refine (phaseSum_le_of_finiteRate h₁ h₂ hL hr hrt p i
    (show A ∩ N ⊆ A from Finset.inter_subset_left) hF).trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (show A ∩ N ⊆ N from Finset.inter_subset_right)))
    (pow_pos hL 3).le).trans (cutoffCube_volume_le hL hR)

variable {L t Q : ℕ → ℝ} {v : ℝ} {p i : ℕ → Fin 3 → ℤ} {S : ℕ → Finset (Fin 3 → ℤ)}

/-- **Two-sided estimate on the coherent sum per unit volume.** The
constants can be chosen independently of the box. The upper bound is
useful at any relative growth rates of t and Q. The lower bound forces
linear growth in Q when log t / Q tends to zero. -/
theorem eventually_coherentWeight_bounds (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hcount : ∀ᶠ n in atTop,
      ((insert (0 : Fin 3 → ℤ) (S n)).card : ℝ) / (L n * Q n) ^ 3 ≤ D) :
    ∃ b C E : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      let K := relativeVector m₁ m₂ (L n) (p n) (i n)
      let W := coherentWeight (reducedMass m₁ m₂) K (2 * π / L n) (t n) (insert 0 (S n)) / L n ^ 3
      b * Q n - C * log (t n) ≤ W ∧ 0 ≤ W ∧ W ≤ C * log (t n) + E * Q n := by
  let μ := reducedMass m₁ m₂
  let K := fun n => relativeVector m₁ m₂ (L n) (p n) (i n)
  let k := μ * v / ℏ
  have hk : Tendsto (fun n => ‖K n‖) atTop (𝓝 k) := by
    simp only [K, norm_relativeVector h₁ h₂, relative, RelativeStates.incoming]
    exact (hv.const_mul μ).div_const _
  let R := 4 * |k| + 1
  have hr : 0 < R := by unfold R; positivity
  have hrad : ∀ᶠ n in atTop, 4 * ‖K n‖ ≤ R :=
    (hk.const_mul 4).eventually (ge_mem_nhds (by unfold R; linarith [le_abs_self k]))
  have hμ : 0 < μ := reducedMass_pos h₁ h₂
  obtain ⟨C, hn⟩ := eventually_phaseSum_near_le h₁ h₂ hL ht hQ hmesh hv hS hr
  obtain ⟨b, hb, hlo⟩ := eventually_coherentWeight_volume_lower hμ hr hL ht hQ hrad hS
  let E := 8 * μ / ℏ ^ 2 * (26 * (1 + 2 * π) / (2 * π) ^ 3 + D)
  refine ⟨b, C, E, hb, ?_⟩
  filter_upwards [hL.eventually (eventually_gt_atTop 0), ht.eventually (eventually_gt_atTop 0),
    hQ.eventually (eventually_gt_atTop 0), (hL.atTop_mul_atTop₀ hQ).eventually (eventually_ge_atTop 1),
    hrad, hcount, hn, hlo] with n hl htn hqn hlq hkn hd hnear hlower
  let A := insert (0 : Fin 3 → ℤ) (S n)
  let h := 2 * π / L n
  refine ⟨sub_le_iff_le_add.mpr (hlower.trans (add_le_add le_rfl hnear)),
    div_nonneg (coherentWeight_nonneg _ _ _ htn.le _) (pow_pos hl 3).le, ?_⟩
  refine (div_le_div_of_nonneg_right (coherentWeight_le_phaseSum μ (K n) h htn.le A)
    (pow_pos hl 3).le).trans ?_
  refine (phaseSum_volume_split_le hμ hl (t n) hqn hr hkn hd).trans (add_le_add hnear ?_)
  have := ℏ_pos
  rw [mul_comm E]
  unfold E
  have hq := div_le_self two_pi_pos.le hlq
  gcongr

end PhyslibColdAtoms.Mixtures.Contact
