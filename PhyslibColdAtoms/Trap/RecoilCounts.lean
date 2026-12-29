/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.DopplerLimit

/-!
# Recoil when the number of scattered photons fluctuates

## Overview

At the centre of six equal beams the axial kick has mean zero.
A fluctuating number of these kicks gives the same axial variance
per unit time for any count law with the same mean rate, provided
the kick directions have no conditional covariance. In a single
travelling wave each absorption pushes in the same direction. The
count variance then contributes to the momentum variance.

## Key results

* `conditional_second` sums over all pairs of kicks, including the
  diagonal terms.
* `sum_second` averages over the number of photons.
* `balanced_variance` recovers the diffusion formula for six beams
  without a Poisson assumption on the number of events.
* `balanced_second` needs only a finite mean, even when the count
  distribution has no finite variance.
* `one_beam_variance` exhibits the count-noise term for directed kicks.

## Hypotheses

Each cycle includes absorption and isotropic spontaneous emission.
Conditional on n events, each axial kick has mean m and variance v,
and distinct kicks have zero covariance. Freeze the rates and the
distribution of directions during the interval. The calculation
allows arbitrary count statistics with the indicated finite moments.
-/

namespace PhyslibColdAtoms.Doppler.Recoil
open Finset
noncomputable section

/-- Raw second moment of the sum of n kicks. -/
def second (m v : ℝ) (n : ℕ) : ℝ :=
  n * (v + m ^ 2) + n * ((n : ℝ) - 1) * m ^ 2

/-- If the conditional second moments have this diagonal and common
off-diagonal, their sum is the second moment of the total impulse. -/
theorem conditional_second {n : ℕ} (m v : ℝ) (moment : Fin n → Fin n → ℝ)
    (hm : ∀ i j, moment i j = m ^ 2 + if i = j then v else 0) :
    ∑ i, ∑ j, moment i j = second m v n := by
  simp [hm, sum_add_distrib, second]
  ring

/-- Impulse variance for count mean μ and second factorial moment F. -/
def variance (m v μ F : ℝ) := μ * v + (F + μ - μ ^ 2) * m ^ 2

variable {P : ℕ → ℝ} {μ F : ℝ}

/-- Mean impulse, allowing an arbitrary distribution of the event count. -/
theorem sum_mean (m : ℝ) (hμ : HasSum (fun n => P n * n) μ) :
    HasSum (fun n => P n * (n * m)) (μ * m) :=
  (hμ.mul_right m).congr_fun (fun _ => (mul_assoc _ _ _).symm)

/-- Average the conditional second moments before subtracting the squared mean. -/
theorem sum_second (m v : ℝ) (hμ : HasSum (fun n => P n * n) μ)
    (hF : HasSum (fun n => P n * (n * ((n : ℝ) - 1))) F) :
    HasSum (fun n => P n * second m v n) (variance m v μ F + (μ * m) ^ 2) := by
  rw [show variance m v μ F + (μ * m) ^ 2 = μ * (v + m ^ 2) + F * m ^ 2 by
    unfold variance; ring]
  apply ((hμ.mul_right _).add (hF.mul_right _)).congr_fun
  intro n
  unfold second
  ring

/-- Axial second moment of a single kick at the centre of six equal beams. -/
def balanced (q : ℝ) := (kick q 1 0 + kick q (-1) 0 + 4 * kick q 0 0) / 6

/-- For zero mean recoil, absorption and emission each contribute one third of q². -/
theorem balanced_eq (q : ℝ) : balanced q = 2 / 3 * q ^ 2 := by
  simp only [balanced, kick_eq]
  ring

/-- Here q = ħk. The mean axial kick vanishes, so only the expected count
enters. F may describe either enhanced or suppressed count fluctuations. -/
theorem balanced_variance (ħ k Γ Δ s T F : ℝ) :
    variance 0 (balanced (ħ * k)) (6 * restRate Γ Δ s * T) F =
      diffusion ħ k Γ Δ s * T := by
  rw [variance, balanced_eq, diffusion_eq]
  ring

/-- Summing the balanced second moment only requires a finite mean count.
The squared impulse has finite expectation even for counts of infinite variance. -/
theorem balanced_second (ħ k Γ Δ s T : ℝ)
    (hμ : HasSum (fun n => P n * n) (6 * restRate Γ Δ s * T)) :
    HasSum (fun n => P n * second 0 (balanced (ħ * k)) n)
      (diffusion ħ k Γ Δ s * T) := by
  rw [← balanced_variance ħ k Γ Δ s T 0]
  simpa [second, variance, mul_assoc] using hμ.mul_right (balanced (ħ * k))

/-- In a single beam the mean is q and emission supplies the conditional
variance q²/3. The remaining contribution is q² times the count variance. -/
theorem one_beam_variance (q μ F : ℝ) :
    variance q (kick q 1 0 - q ^ 2) μ F =
      q ^ 2 * (μ / 3 + (F + μ - μ ^ 2)) := by
  rw [variance, kick_eq]
  ring

end
end PhyslibColdAtoms.Doppler.Recoil
