/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.UniformRate
import PhyslibColdAtoms.Mixtures.PhaseRemainder
import PhyslibColdAtoms.Scattering.TransferShells
import PhyslibQuantumMechanics.Dynamics.PhaseAverage

/-!
# The phase sum for bounded momentum transfers

## Overview

A transfer with energy gap close to zero may carry a phase weight
proportional to the observation time t. The leading rate limits the
number of transfers that can remain close to resonance. To see this,
use reference coupling one and add the incident mode back to the
probability sum. Its contribution is exactly (t/ħ)² for a unit matrix
element.

A uniform bound on the leading coefficient from time r to t now
controls the sum of phase weights. In any fixed cube of transfers,
the number of modes per unit volume is bounded. Taking r = log t
shows that the sum of their weights per unit volume grows at most
logarithmically, including when the limiting relative speed is zero.

## Key results

* `sum_firstProbability_eq` restores the incident mode to the leading sum.
* `phaseSum_le_of_finiteRate` turns a bound on the leading coefficient
  throughout an interval into a phase sum estimate.
* `eventually_phaseSum_near_le` gives logarithmic growth for a fixed cube.

## Hypotheses

Use one incident pair with positive masses and free kinetic energies
in a periodic box. The limit takes the box side L, time t and cut-off
Q to infinity with t²/L tending to zero and relative speed converging.
Eventually the transfer set covers all nonzero transfers through Q.
The smaller cube has any fixed positive radius R. No spacing between
energy levels is assumed.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Filter Real Scattering Scattering.RelativeStates
open PhyslibQuantumMechanics.Dynamics.Transitions
open scoped Topology

variable {m₁ m₂ : ℝ}

section Finite

variable {L t r B : ℝ} {A S : Finset (Fin 3 → ℤ)}

/-- **Probability sum including the incident mode.** For reference
coupling one the contact matrix element is 1/L³. Multiplying by L⁶
restores the unit matrix element. The zero transfer adds (t/ħ)²
whether or not it was listed in S. -/
theorem sum_firstProbability_eq (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (ht : 0 < t)
    (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    ∑ q ∈ insert (0 : Fin 3 → ℤ) S, firstProbability ℏ t (transferGap μ K (2 * π / L) q) 1 =
      (t / ℏ) ^ 2 + L ^ 3 * t * (L ^ 3 * finiteRate m₁ m₂ L 1 t p i S) := by
  intro μ K
  let F := transfer (probability μ K 1 t) (2 * π / L)
  have hz : F 0 = 0 := by simp [F, transfer]
  have hrate : L ^ 3 * t * (L ^ 3 * finiteRate m₁ m₂ L 1 t p i S) = ∑ q ∈ S, F q := by
    rw [finiteRate_eq h₁ h₂ hL 1 ht.le]
    simp_rw [transfer_volume _ _ 1 t L]
    rw [← Finset.mul_sum]
    unfold F μ K
    field_simp
  rw [hrate, ← Finset.sum_insert_zero hz]
  have h0 := Finset.mem_insert_self (0 : Fin 3 → ℤ) S
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ F h0,
    transferGap_zero, firstProbability_zero_gap, one_mul, hz, zero_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q hq => ?_)
  unfold F
  rw [transfer, ite_eq_right (Finset.mem_erase.mp hq).1, probability_eq, one_pow]
  rfl

/-- **Finite bound from a time interval.** Suppose the leading rate
at reference coupling one, multiplied by the volume, is bounded by B
from r to t. The estimate holds for any subset of the retained modes
including or excluding the incident mode. -/
theorem phaseSum_le_of_finiteRate (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (hr : 0 < r) (hrt : r ≤ t) (p i : Fin 3 → ℤ) (hA : A ⊆ insert (0 : Fin 3 → ℤ) S)
    (hF : ∀ s ∈ Set.Icc r t, L ^ 3 * finiteRate m₁ m₂ L 1 s p i S ≤ B) :
    phaseSum (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L) t A / L ^ 3 ≤
      (A.card : ℝ) / L ^ 3 * (2 * r / ℏ) +
        8 * ℏ * ((B + t / (L ^ 3 * ℏ ^ 2)) * Real.log (t / r)) := by
  let Δ := transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L)
  have := ℏ_pos
  have ht := hr.trans_le hrt
  let M := L ^ 3 * (B + t / (L ^ 3 * ℏ ^ 2))
  have hM (s : ℝ) (hs : s ∈ Set.Icc r t) : ∑ q ∈ A, firstProbability ℏ s (Δ q) 1 ≤ M * s := by
    have hs' := hr.trans_le hs.1
    refine (Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => by
      unfold firstProbability; positivity).trans ?_
    rw [sum_firstProbability_eq h₁ h₂ hL hs']
    calc
      _ ≤ t * s / ℏ ^ 2 + L ^ 3 * s * B := by
        rw [div_pow, sq s]
        exact add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs.2 hs'.le) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (hF s hs) (by positivity))
      _ = _ := by unfold M; field_simp; ring
  refine (div_le_div_of_nonneg_right
    (le_trans ?_ (sum_phaseBound_le_of_rate A Δ ℏ_pos hr hrt hM)) (pow_pos hL 3).le).trans_eq ?_
  · exact Finset.sum_le_sum fun q _ => phaseBound_mono ℏ_pos (Δ q) (half_le_self ht.le)
  · unfold M
    field_simp

end Finite

variable {v R : ℝ} {L t Q : ℕ → ℝ} {p i : ℕ → Fin 3 → ℤ}

/-- **Logarithmic phase sum per unit volume.** Retain the sites of
any fixed rounded cube that belong to the transfer set, with the
incident site included once. The estimate allows additional sites
at arbitrary distance and puts no restriction on their number. -/
theorem eventually_phaseSum_near_le (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop atTop) (hQ : Tendsto Q atTop atTop)
    (hmesh : Tendsto (fun n => t n ^ 2 / L n) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖velocity m₁ (L n) (p n) - velocity m₂ (L n) (i n)‖) atTop (𝓝 v))
    {S : ℕ → Finset (Fin 3 → ℤ)} (hS : ∀ᶠ n in atTop, Covers (2 * π / L n) (Q n) (S n))
    (hR : 0 < R) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      phaseSum (reducedMass m₁ m₂) (relativeVector m₁ m₂ (L n) (p n) (i n)) (2 * π / L n)
        (t n) ((insert (0 : Fin 3 → ℤ) (S n)) ∩ cutoffCube (2 * π / L n) R) / L n ^ 3 ≤
        C * Real.log (t n) := by
  have := ℏ_pos
  let a := reducedMass m₁ m₂ / (2 * π * ℏ ^ 2)
  have hμ := reducedMass_pos h₁ h₂
  have hg : speciesCoupling m₁ m₂ a = 1 := by unfold speciesCoupling a; field_simp
  let B := 4 * π * a ^ 2 * v + 1
  have hF := eventually_finiteRate_le h₁ h₂ a hL ht hQ hmesh hv hS
  dsimp only at hF
  rw [hg] at hF
  let D := (R / π + 3) ^ 3
  refine ⟨D * (2 / ℏ) + 8 * ℏ * (|B| + 1 / ℏ ^ 2), ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, ht.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1, hmesh.eventually_lt_const zero_lt_one,
    hF] with n hl hn hr hm hf
  change 1 ≤ Real.log (t n) at hr
  have hl' := zero_lt_one.trans_le hl
  have hn' := zero_lt_one.trans_le hn
  have hr' := zero_lt_one.trans_le hr
  have hrt := Real.log_le_self hn'.le
  let A := insert (0 : Fin 3 → ℤ) (S n) ∩ cutoffCube (2 * π / L n) R
  have hd : (A.card : ℝ) / L n ^ 3 ≤ D := by
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card Finset.inter_subset_right)) (pow_pos hl' 3).le).trans
      ((cutoffCube_volume_le hl' hR).trans ?_)
    unfold D
    gcongr
    exact div_le_self (by norm_num) hl
  have htl : t n ≤ L n ^ 3 := by
    have h := (div_lt_one hl').mp hm
    exact (le_self_pow₀ hn (by decide : 2 ≠ 0)).trans
      (h.le.trans (le_self_pow₀ hl (by decide : 3 ≠ 0)))
  have hb : t n / (L n ^ 3 * ℏ ^ 2) ≤ 1 / ℏ ^ 2 := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr htl) (sq_nonneg _)
  have hlog : Real.log (t n / Real.log (t n)) ≤ Real.log (t n) :=
    Real.log_le_log (div_pos hn' hr') (div_le_self hn'.le hr)
  have hlog' := Real.log_nonneg ((one_le_div hr').mpr hrt)
  refine (phaseSum_le_of_finiteRate h₁ h₂ hl' hr' hrt (p n) (i n) (A := A)
    Finset.inter_subset_left hf).trans ?_
  change _ / _ * _ + 8 * ℏ * ((B + _) * _) ≤ _
  grw [hd, hb, le_abs_self B, hlog]
  exact le_of_eq (by ring)

end PhyslibColdAtoms.Mixtures.Contact
