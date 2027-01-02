/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Mixtures.RateError

/-!
# Controlling the weak-coupling error as the system grows

## Overview

An estimate at fixed volume and time need not remain small as the box,
the set of modes and the observation time grow. The interaction norm in
the bound on the first-order approximation may itself grow.

At coupling εg the state error is bounded by ε²δ, where δ is the bound
computed at g. The squared state error contributes at most
B = L³(εδ)²/t to the rate after multiplication by the volume and division
by ε². Interference with the leading term costs at most 2√(FB), where
F is the leading rate times the volume. Along a sequence for which F
converges, it therefore suffices to show that B tends to zero. A single
incoming plane wave admits a state remainder smaller by a factor of √d
than the full norm bound, where d counts the transfers including zero.

## Key results

* `coefficient_error_of_state`, `coefficient_target_of_state` and
  `tendsto_exactRate_of_state` accept any estimate on the state error.
* `coefficient_incoming_error_le`, `coefficient_incoming_target_le` and
  `tendsto_exactRate_of_incomingCost` use the action on the incoming ket.
* `coefficient_error_le` bounds the error by 2√(FB) + B for one finite system.
* `coefficient_target_le` combines this with a bound on the leading error.
* `tendsto_exactRate_of_cost` gives the exact coefficient the same limit as
  the leading coefficient whenever the perturbation cost tends to zero.

## Hypotheses

Each system contains one atom of each species with fixed positive masses.
The contact matrix element is εg/L³ with g fixed. The side length and time
must eventually be positive and ε must eventually be nonzero. The two limits
for the leading coefficient and the perturbation cost are hypotheses.
Convergence of ε to zero alone would give no control over the other factors
in the cost.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open Filter Real
open scoped Topology

noncomputable section

variable {m₁ m₂ L t : ℝ}

/-- A state error bounded by ε²δ contributes at most this amount through
its squared norm after scaling the rate by L³/ε². -/
def perturbationCost (L t ε δ : ℝ) : ℝ := L ^ 3 / t * (ε * δ) ^ 2

/-- The cost of the incoming ket estimate is at most the cost computed
from the full operator norm for both factors of the interaction. -/
theorem incomingCost_le (hL : 0 < L) (ht : 0 < t) (g ε : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    perturbationCost L t ε (incomingRemainder L g t p i S) ≤
      perturbationCost L t ε (pairRemainder L g t p i S) := by
  have hi : 0 ≤ incomingRemainder L g t p i S := by
    unfold incomingRemainder pairRemainder
    dsimp only
    positivity
  unfold perturbationCost
  rw [mul_pow ε, mul_pow ε]
  gcongr
  exact incomingRemainder_le L g t p i S

/-- **From the state to the collision coefficient.** Any upper bound ε²δ
on the error in the state yields an estimate in terms of the leading
coefficient F and the cost B of the squared remainder. -/
theorem coefficient_error_of_state (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    {δ : ℝ} (hδ : pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * δ) :
    let F := L ^ 3 * finiteRate m₁ m₂ L g t p i S
    let B := perturbationCost L t ε δ
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤ 2 * √(F * B) + B := by
  intro F B
  let f := finiteRate m₁ m₂ L g t p i S
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_right
    (le_trans (by unfold pairStateError; dsimp only; exact norm_nonneg _) hδ) (sq_pos_of_ne_zero hε)
  have he : F * B = (L ^ 3 / t * (ε * δ)) ^ 2 * (t * f) := by
    change L ^ 3 * f * (L ^ 3 / t * (ε * δ) ^ 2) = _
    field_simp
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < L ^ 3 / t),
    abs_mul, abs_of_nonneg hd]
  unfold F
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hL 3)]
  refine (mul_le_mul_of_nonneg_left
    (scaled_exactRate_error_of_state h₁ h₂ hL g hε ht p i S hδ) (pow_pos hL 3).le).trans_eq ?_
  unfold scaledRateError B perturbationCost f
  ring

/-- **Error for one incoming ket.** Interference contributes at most
2√(FB) and the squared error at most B, with the smaller remainder
computed from the action of the interaction on the incident state. -/
theorem coefficient_incoming_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let F := L ^ 3 * finiteRate m₁ m₂ L g t p i S
    let B := perturbationCost L t ε (incomingRemainder L g t p i S)
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤ 2 * √(F * B) + B :=
  coefficient_error_of_state h₁ h₂ hL g hε ht p i S
    ((pairStateError_le_incoming m₁ m₂ hL (ε * g) ht p i S).trans_eq
      (incomingRemainder_scale L g t ε p i S))

/-- **Error in the collision coefficient.** At nonzero coupling scale ε, the
cost B controls both the interference with the leading outgoing amplitudes
and the squared remainder. The leading coefficient F may vanish. -/
theorem coefficient_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
    let F := L ^ 3 * finiteRate m₁ m₂ L g t p i S
    let B := perturbationCost L t ε (pairRemainder L g t p i S)
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤ 2 * √(F * B) + B := by
  have hF := mul_nonneg (pow_pos hL 3).le (finiteRate_nonneg h₁ h₂ hL g ht p i S)
  have hb := incomingCost_le hL ht g ε p i S
  refine (coefficient_incoming_error_le h₁ h₂ hL g hε ht p i S).trans ?_
  gcongr

/-- Use bounds on the state error, the leading discrepancy from a
target A and the cost of the squared remainder. -/
theorem coefficient_target_of_state (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    {δ : ℝ} (hδ : pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * δ)
    {A E B : ℝ} (hf : |L ^ 3 * finiteRate m₁ m₂ L g t p i S - A| ≤ E)
    (hb : perturbationCost L t ε δ ≤ B) :
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  let F := L ^ 3 * finiteRate m₁ m₂ L g t p i S
  have hF : F ≤ A + E := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (abs_le.mp hf).2
  have hp : 0 ≤ A + E := (mul_nonneg (pow_pos hL 3).le
    (finiteRate_nonneg h₁ h₂ hL g ht p i S)).trans hF
  refine (abs_sub_le _ F A).trans (add_le_add ?_ hf)
  refine (coefficient_error_of_state h₁ h₂ hL g hε ht p i S hδ).trans (add_le_add ?_ hb)
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (mul_le_mul hF hb (by unfold perturbationCost; positivity) hp)) zero_le_two

/-- Combine a leading error bound E with any upper bound B on the cost
for the incoming plane wave. The resulting bound uses no finite sum. -/
theorem coefficient_incoming_target_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    {A E B : ℝ} (hf : |L ^ 3 * finiteRate m₁ m₂ L g t p i S - A| ≤ E)
    (hb : perturbationCost L t ε (incomingRemainder L g t p i S) ≤ B) :
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E :=
  coefficient_target_of_state h₁ h₂ hL g hε ht p i S
    ((pairStateError_le_incoming m₁ m₂ hL (ε * g) ht p i S).trans_eq
      (incomingRemainder_scale L g t ε p i S)) hf hb

/-- A bound of E on the leading error against a target A and a bound of B
on the perturbation cost give a bound for the exact coefficient without
evaluating the leading finite sum. -/
theorem coefficient_target_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ)
    {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    {A E B : ℝ} (hf : |L ^ 3 * finiteRate m₁ m₂ L g t p i S - A| ≤ E)
    (hb : perturbationCost L t ε (pairRemainder L g t p i S) ≤ B) :
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E :=
  coefficient_incoming_target_le h₁ h₂ hL g hε ht p i S hf
    ((incomingCost_le hL ht g ε p i S).trans hb)

/-- **Joint limit from a state error estimate.** If the leading coefficient
converges, any sequence of bounds ε²δ with vanishing perturbation cost
gives the same limit for the scaled exact coefficient. -/
theorem tendsto_exactRate_of_state (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
    (L t ε : ℕ → ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ)) {A : ℝ}
    (he : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0)
    (hf : Tendsto (fun n => L n ^ 3 * finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      atTop (𝓝 A))
    {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, pairStateError m₁ m₂ (L n) (ε n * g) (t n)
      (p n) (i n) (S n) ≤ ε n ^ 2 * δ n)
    (hb : Tendsto (fun n => perturbationCost (L n) (t n) (ε n) (δ n)) atTop (𝓝 0)) :
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2)) atTop (𝓝 A) := by
  have herr := ((hf.mul hb).sqrt.const_mul 2).add hb
  rw [mul_zero, sqrt_zero, mul_zero, add_zero] at herr
  refine hf.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr)
  filter_upwards [he, hδ] with n hn hd
  rw [dist_comm, Real.dist_eq]
  exact coefficient_error_of_state h₁ h₂ hn.1 g hn.2.2 hn.2.1 (p n) (i n) (S n) hd

/-- **Transfer of a limit for a single incident ket.** The leading limit
and vanishing cost suffice even when the bound using two operator norms
grows. The incident labels and transfer sets may vary with the system. -/
theorem tendsto_exactRate_of_incomingCost (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
    (L t ε : ℕ → ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ)) {A : ℝ}
    (he : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0)
    (hf : Tendsto (fun n => L n ^ 3 * finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      atTop (𝓝 A))
    (hb : Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (incomingRemainder (L n) g (t n) (p n) (i n) (S n))) atTop (𝓝 0)) :
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2)) atTop (𝓝 A) := by
  refine tendsto_exactRate_of_state h₁ h₂ g L t ε p i S he hf
    (δ := fun n => incomingRemainder (L n) g (t n) (p n) (i n) (S n)) ?_ hb
  filter_upwards [he] with n hn
  rw [← incomingRemainder_scale]
  exact pairStateError_le_incoming m₁ m₂ hn.1 _ hn.2.1 _ _ _

/-- **Transfer of a limit along finite systems.** The box, time, incident
labels and transfer set may all vary. If the leading coefficient converges
and the perturbation cost tends to zero, the exact coefficient at coupling
εg has the same limit after division by ε². Only eventual positivity of
side length and time and eventual nonvanishing of ε are required. -/
theorem tendsto_exactRate_of_cost (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g : ℝ)
    (L t ε : ℕ → ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ)) {A : ℝ}
    (he : ∀ᶠ n in atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0)
    (hf : Tendsto (fun n => L n ^ 3 * finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      atTop (𝓝 A))
    (hb : Tendsto (fun n => perturbationCost (L n) (t n) (ε n)
      (pairRemainder (L n) g (t n) (p n) (i n) (S n))) atTop (𝓝 0)) :
    Tendsto (fun n => L n ^ 3 *
      (exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) / ε n ^ 2)) atTop (𝓝 A) := by
  refine tendsto_exactRate_of_incomingCost h₁ h₂ g L t ε p i S he hf (squeeze_zero' ?_ ?_ hb)
  · filter_upwards [he] with n hn
    exact mul_nonneg (div_nonneg (pow_pos hn.1 3).le hn.2.1.le) (sq_nonneg _)
  · exact he.mono fun n hn => incomingCost_le hn.1 hn.2.1 g (ε n) (p n) (i n) (S n)

end
end PhyslibColdAtoms.Mixtures.Contact
