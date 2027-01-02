/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.CoherentLimit
import PhyslibColdAtoms.Mixtures.SpectralBudget
import PhyslibColdAtoms.Mixtures.SpectralPair

/-!
# Squared state error in the scaled collision rate

## Overview

For a pair of particles in a periodic box let E be the norm of the
error after the first Dyson correction at coupling εg. The quantity
L³E²/(tε²) measures its contribution to the scaled rate before adding
the interference with the first correction.

The estimate using all shifts gives a bound quadratic in ε for this
cost at fixed time. With a fixed energy interval it suffices to control
the phase sum per unit volume on that interval. The additional term
then decays like 1/t when the squared phase sum at the shorter time is
bounded per unit volume.

## Key results

* `pairErrorCost_le_spectral` applies the estimate for all shifts.
* `pairErrorCost_le_window` uses a bounded interval of shifts.
* `spectral_totalRate_le` includes interference and the errors due to
  truncation, lattice spacing and finite time.

## Hypotheses

The masses, side L and time t are positive. The scale ε is nonzero.
Both bounds use the indicated phase sums for the finite set including
zero and a smallness condition on the intercept times |εg|. Only the
first requires a separate site count. For the comparison with 4πa²v,
use g = 2πℏ²a/μ and cover all nonzero transfers through Q.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Real Scattering Scattering.RelativeStates
open PhyslibQuantumMechanics.Dynamics.Transitions (phaseBound)

variable {m₁ m₂ L t Q g ε C M N D τ : ℝ} {S : Finset (Fin 3 → ℤ)}

/-- The actual squared state error in units of the scaled rate.
Its relation to the rate discrepancy includes an interference term. -/
noncomputable def pairErrorCost (m₁ m₂ L g t ε : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) : ℝ :=
  L ^ 3 / (t * ε ^ 2) * pairStateError m₁ m₂ L (ε * g) t p i S ^ 2

/-- Scale the state error by ε² to use the general remainder estimate. -/
theorem pairErrorCost_eq (m₁ m₂ L g t : ℝ) (hε : ε ≠ 0) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) :
    pairErrorCost m₁ m₂ L g t ε p i S =
      perturbationCost L t ε (pairStateError m₁ m₂ L (ε * g) t p i S / ε ^ 2) := by
  unfold pairErrorCost perturbationCost
  rw [← div_div]
  field_simp

/-- **All shifts.** A bound affine in the absolute energy shift gives
a cost proportional to ε² at fixed L, t and Q. The constants M and D
bound the normalised squared phase sum and site count respectively. -/
theorem pairErrorCost_le_spectral (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (hε : ε ≠ 0) (ht : 0 < t) (hQ : 0 < Q) (p i : Fin 3 → ℤ) (hC : 0 ≤ C)
    (hs : |ε * g| * (C * (Q + log t)) ≤ 1 / 2)
    (hd : ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤ D) :
    let A := insert (0 : Fin 3 → ℤ) S
    let Δ := transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L)
    (∑ q ∈ A, phaseBound ℏ t (Δ q) ^ 2) / (L ^ 3 * t) ≤ M →
    (∀ y : ℝ, (∑ q ∈ A, phaseBound ℏ t (y - Δ q)) / L ^ 3 ≤
      C * (Q + log t) + C * (√(t / Q) + t / L) * |y|) →
    pairErrorCost m₁ m₂ L g t ε p i S ≤ spectralCostBound L t Q ε g M C D := by
  intro A Δ hm hp
  have he := (pairStateError_spectral_sq_le h₁ h₂ hL ht p i S hs).1
    _ (by positivity : 0 ≤ C * (√(t / Q) + t / L)) hp
  have hu := (div_le_iff₀ (by positivity : 0 < L ^ 3 * t)).mp hm
  have hv : (A.card : ℝ) ≤ D * (L * Q) ^ 3 := (div_le_iff₀ (by positivity)).mp hd
  unfold pairErrorCost
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L ^ 3 / (t * ε ^ 2))).trans ?_
  dsimp only [A, Δ] at hu hv ⊢
  grw [hu, hv]
  unfold spectralCostBound
  apply le_of_eq
  field_simp

/-- **Bounded interval of shifts.** The squared sum at τ controls the
part of the error outside the interval. Its coefficient is independent
of the number of sites and of the coupling scale. -/
theorem pairErrorCost_le_window (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L)
    (hε : ε ≠ 0) (hτ : 0 < τ) (ht : τ ≤ t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
    (hs : |ε * g| * C ≤ 1 / 2) :
    let A := insert (0 : Fin 3 → ℤ) S
    let Δ := transferGap (reducedMass m₁ m₂) (relativeVector m₁ m₂ L p i) (2 * π / L)
    (∑ q ∈ A, phaseBound ℏ t (Δ q) ^ 2) / (L ^ 3 * t) ≤ M →
    (∑ q ∈ A, phaseBound ℏ τ (Δ q) ^ 2) / L ^ 3 ≤ N →
    (∀ y : ℝ, |y| ≤ 2 * ℏ / τ → (∑ q ∈ A, phaseBound ℏ t (y - Δ q)) / L ^ 3 ≤ C) →
    pairErrorCost m₁ m₂ L g t ε p i S ≤
      36 * (ε * C) ^ 2 * g ^ 4 * M + 121 * g ^ 2 * N / t := by
  intro A Δ hm hn hp
  have ht₀ := hτ.trans_le ht
  have he := (pairStateError_spectral_sq_le h₁ h₂ hL ht₀ p i S hs).2 τ hτ ht hp
  have hu := (div_le_iff₀ (by positivity : 0 < L ^ 3 * t)).mp hm
  have hv := (div_le_iff₀ (pow_pos hL 3)).mp hn
  unfold pairErrorCost
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L ^ 3 / (t * ε ^ 2))).trans ?_
  dsimp only [A, Δ] at hu hv ⊢
  grw [hu, hv]
  rw [mul_pow |ε * g|, sq_abs]
  apply le_of_eq
  field_simp

/-- **Total error at finite volume and time.** Either estimate on the
squared state error can be used for B. The term with the square root
accounts for interference with the leading amplitude. -/
theorem spectral_totalRate_le {R B : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hL : 0 < L) (a : ℝ) (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
    (hQ : 2 * (2 * π / L) ≤ Q) (hKQ : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ Q)
    (hS : Covers (2 * π / L) Q S) (hR : 2 * (2 * π / L) ≤ R)
    (hKR : 4 * ‖relativeVector m₁ m₂ L p i‖ ≤ R - 2 * π / L)
    (hb : pairErrorCost m₁ m₂ L (speciesCoupling m₁ m₂ a) t ε p i S ≤ B) :
    let μ := reducedMass m₁ m₂
    let K := relativeVector m₁ m₂ L p i
    let g := speciesCoupling m₁ m₂ a
    let A := 4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖
    let E := cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t
    |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
      2 * √((A + E) * B) + B + E := by
  rw [pairErrorCost_eq _ _ _ _ _ hε] at hb
  refine coefficient_target_of_state h₁ h₂ hL _ hε ht p i S ?_
    (leadingRate_error_le h₁ h₂ hL a ht p i hQ hKQ hS hR hKR) hb
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε)]

end PhyslibColdAtoms.Mixtures.Contact
