/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PhyslibColdAtoms.Mixtures.SpectralBounds
import PhyslibColdAtoms.Mixtures.SpectralCost

/-!
# A uniform error bound for the exact collision coefficient

## Overview

For an incident pair of relative speed v, compare the scaled rate
from the exact evolution with 4πa²v. The difference is bounded by
a constant times

  t²/L + 1/√t + |ε|(Q + log t).

The constant is independent of the observation time, the size of the
box, the incoming labels and the set of transfers. This estimate
allows the incident speed to vary without converging. It compares
the rate to the coefficient at the speed in the same box.

## Key results

* `exists_leadingErrors_le` bounds the spatial and time terms.
* `exists_pairErrorCost_le` bounds the squared error in units of the rate.
* `exists_spectralRate_error_le` includes the state error and its
  interference with the first correction.

## Hypotheses

Fix positive masses, a real scattering length, an upper bound on
relative speed and a bound on the site count per (LQ)³. Cover all
nonzero transfers through Q. The cut-off is sufficiently large,
2π/L ≤ 1, t ≥ 1, t ≥ ℏ and t²/L ≤ 1. The scale ε is nonzero with
|ε|(Q + log t) sufficiently small. The constants in the estimate
are existential and need not be optimal.
-/

namespace PhyslibColdAtoms.Mixtures.Contact

open BoxSum Constants Real Scattering Scattering.RelativeStates

/-- **Spatial and time errors.** For a fixed integration radius R,
the three terms of the leading estimate are controlled by t²/L and
1/√t. Application to a rate requires the geometric conditions of
`leadingRate_error_le`. -/
theorem exists_leadingErrors_le {μ R : ℝ} (hμ : 0 < μ) (g : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L t Q : ℝ} {K : Space3}, 0 < L → 2 * π / L ≤ 1 →
      1 ≤ t → 1 ≤ Q → ‖K‖ ≤ R →
      cutoffError μ g t Q + latticeError μ K g t (2 * π / L) R + timeError μ g t ≤
        C * (t ^ 2 / L + 1 / √t) := by
  have := ℏ_pos
  have hf := tailConstant_nonneg μ g
  have hd := density_pos hμ zero_lt_one zero_lt_one
  let a := 1 / (2 * π) ^ 3
  let b := 81 * π * tailConstant μ g / 2
  let c := 4 * π / 3 * R ^ 3 * g ^ 2 / (2 * μ * ℏ) * (2 * π)
  let d := 2 * π * g ^ 2 / ℏ ^ 2
  let f := 68 * π * tailConstant μ g / R
  let j := 12 * (density μ 1 1 * g ^ 2) / ℏ * √(2 * ℏ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd' : 0 ≤ d := by unfold d; positivity
  have hf' : 0 ≤ f := by unfold f; positivity
  have hj : 0 ≤ j := by unfold j; positivity
  refine ⟨1 + a * (b + (c * (R + (R + 1)) + d + f)) + j, by positivity, ?_⟩
  intro L t Q K hl hh ht hq hk
  have ht₀ := zero_lt_one.trans_le ht
  have hq₀ := zero_lt_one.trans_le hq
  let h := 2 * π / L
  let x := t ^ 2 / L
  let z := x + 1 / √t
  have hx : 0 ≤ x := by unfold x; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hxz : x ≤ z := le_add_of_nonneg_right (by positivity)
  have hsz : 1 / √t ≤ z := le_add_of_nonneg_left hx
  have htz : 1 / t ≤ z := (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (Real.sqrt_le_iff.mpr ⟨ht₀.le, le_self_pow₀ ht (by decide : (2 : ℕ) ≠ 0)⟩)).trans hsz
  have he : cutoffError μ g t Q + latticeError μ K g t h R + timeError μ g t =
      a * (b / Q * (1 / t) + (c * (‖K‖ + (R + h)) * x +
        d * h ^ 2 * (1 / t) * x + f * (1 / t))) + j * (1 / √t) := by
    unfold cutoffError latticeError kernelSlope timeError a b c d f j h x
    rw [Real.sqrt_div' _ ht₀.le]
    field_simp
  have hh₀ : 0 < h := div_pos two_pi_pos hl
  have hh₂ : h ^ 2 ≤ 1 := pow_le_one₀ hh₀.le hh
  have hdx : d * h ^ 2 * (1 / t) ≤ d :=
    (mul_le_of_le_one_right (by positivity) (div_le_self zero_le_one ht)).trans (mul_le_of_le_one_right hd' hh₂)
  rw [he]
  calc
    _ ≤ a * (b * z + (c * (R + (R + 1)) * z + d * z + f * z)) + j * z := by
      have hbq := div_le_self hb hq
      change h ≤ 1 at hh
      gcongr
    _ ≤ _ := by change _ ≤ _ * z; linarith only [hz]

variable {m₁ m₂ : ℝ}

/-- **A uniform estimate before adding the leading term.** The time
need only be bounded by the side, and coverage of a ball is unnecessary.
The constants are uniform over incident wave numbers bounded by R. -/
theorem exists_pairErrorCost_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (g R D : ℝ) :
    ∃ b B : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < B ∧
      ∀ {L t Q ε : ℝ} {p i : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)},
      0 < L → 2 * π / L ≤ 1 → 1 ≤ t → ℏ ≤ t → t ≤ L → 1 ≤ Q →
      ‖relativeVector m₁ m₂ L p i‖ ≤ R →
      ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤ D →
      ε ≠ 0 → |ε| * (Q + log t) ≤ b →
      pairErrorCost m₁ m₂ L g t ε p i S ≤ B * (|ε| * (Q + log t) + 1 / √t) ^ 2 := by
  have := ℏ_pos
  have hμ := reducedMass_pos h₁ h₂
  obtain ⟨M, hm, hu⟩ := exists_phaseSquare_uniform_le hμ R zero_lt_one
  obtain ⟨C, hc, hw⟩ := exists_shiftedPhase_window_le hμ R D
    (show (0 : ℝ) ≤ 2 * ℏ / ℏ by positivity)
  let b := 1 / 2 / (|g| * C + 1)
  have hb : b ≤ 1 := (div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (le_add_of_nonneg_left (by positivity : 0 ≤ |g| * C))).trans (by norm_num)
  let U := 36 * C ^ 2 * g ^ 4 * M
  let V := 121 * g ^ 2 * (M * ℏ)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨b, 1 + U + V, by unfold b; positivity, hb, by positivity, ?_⟩
  intro L t Q ε p i S hl hh ht ht' htL hq hk hd he hs
  let A := insert (0 : Fin 3 → ℤ) S
  let x := |ε| * (Q + log t)
  have ht₀ := zero_lt_one.trans_le ht
  have hx : 0 ≤ x := mul_nonneg (abs_nonneg _) (add_nonneg (zero_le_one.trans hq) (log_nonneg ht))
  have hs' : |ε * g| * (C * (Q + log t)) ≤ 1 / 2 := by
    calc
      _ = x * (|g| * C) := by rw [abs_mul]; unfold x; ring
      _ ≤ x * (|g| * C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx
      _ ≤ _ := (le_div_iff₀ (by positivity : 0 < |g| * C + 1)).mp hs
  have hn := hu hl hh le_rfl (show (ℏ : ℝ) ≤ 1 * L by simpa using ht'.trans htL) hk A
  rw [← div_div, div_le_iff₀ ℏ_pos] at hn
  refine (pairErrorCost_le_window h₁ h₂ hl he ℏ_pos ht' p i S hs'
    (hu hl hh ht' (by simpa using htL) hk A) hn
    (hw hl hh ht hq ((div_le_one hl).mpr htL) hk hd)).trans ?_
  have hu' : 36 * (ε * (C * (Q + log t))) ^ 2 * g ^ 4 * M = U * x ^ 2 := by
    unfold U x
    rw [mul_pow |ε|, sq_abs]
    ring
  rw [hu', show 121 * g ^ 2 * (M * ℏ) / t = V * (1 / √t) ^ 2 by
    rw [div_pow, sq_sqrt ht₀.le, one_pow, ← mul_div_assoc, mul_one]]
  rw [add_mul, add_mul, one_mul]
  change U * x ^ 2 + V * (1 / √t) ^ 2 ≤ _ + U * (x + 1 / √t) ^ 2 + V * (x + 1 / √t) ^ 2
  refine add_le_add (le_add_of_nonneg_of_le (sq_nonneg _) ?_) ?_
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  · gcongr
    exact le_add_of_nonneg_left hx

private lemma combine_errors {A E U B F x y z : ℝ}
    (hA : A ≤ U) (hE : E ≤ F * (x + y)) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hx' : x ≤ 1) (hy' : y ≤ 1) (hz' : z ≤ 1) :
    2 * √((A + E) * (B * (z + y) ^ 2)) + B * (z + y) ^ 2 + E ≤
      (2 * √((U + 2 * F) * B) + 2 * B + F) * (x + y + z) := by
  have ha : A + E ≤ U + 2 * F :=
    add_le_add hA (hE.trans (by rw [mul_comm 2]; gcongr; linarith))
  have hzy : z + y ≤ x + y + z := by linarith
  have hr : √((A + E) * (B * (z + y) ^ 2)) ≤ √((U + 2 * F) * B) * (x + y + z) := by
    rw [← mul_assoc, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact mul_le_mul (sqrt_le_sqrt (mul_le_mul_of_nonneg_right ha hB)) hzy
      (by positivity) (by positivity)
  have hb : B * (z + y) ^ 2 ≤ 2 * B * (x + y + z) := by
    rw [mul_comm 2, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith : z + y ≤ 2) hzy (by positivity) zero_le_two) hB
  have he : E ≤ F * (x + y + z) := hE.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hz) hF)
  linarith only [hr, hb, he]

/-- **Uniform error against the coefficient at the actual speed.**
The minimum cut-off R, smallness threshold b and constant C depend
only on the two masses, the scattering length, the speed bound V and
the count bound D. There is no lower bound on the relative speed. -/
theorem exists_spectralRate_error_le (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
    {V : ℝ} (hV : 0 ≤ V) (D : ℝ) :
    let g := speciesCoupling m₁ m₂ a
    ∃ R b C : ℝ, 0 < R ∧ 0 < b ∧ 0 < C ∧
      ∀ {L t Q ε : ℝ} {p i : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)},
      0 < L → 2 * π / L ≤ 1 → 1 ≤ t → ℏ ≤ t → t ^ 2 / L ≤ 1 → R ≤ Q →
      ‖velocity m₁ L p - velocity m₂ L i‖ ≤ V → Covers (2 * π / L) Q S →
      ((insert (0 : Fin 3 → ℤ) S).card : ℝ) / (L * Q) ^ 3 ≤ D →
      ε ≠ 0 → |ε| * (Q + log t) ≤ b →
      |L ^ 3 * (exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) -
        4 * π * a ^ 2 * ‖velocity m₁ L p - velocity m₂ L i‖| ≤
        C * (t ^ 2 / L + 1 / √t + |ε| * (Q + log t)) := by
  intro g
  let μ := reducedMass m₁ m₂
  let k := μ * V / ℏ
  let R := 4 * k + 2
  let U := 4 * π * a ^ 2 * V
  have := ℏ_pos
  have hμ : 0 < μ := reducedMass_pos h₁ h₂
  have hk : 0 ≤ k := by unfold k; positivity
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨b, B, hb, hb', hB, hcost⟩ := exists_pairErrorCost_le h₁ h₂ g k D
  obtain ⟨F, hF, hlead⟩ := exists_leadingErrors_le hμ g hr
  refine ⟨R, b, 2 * √((U + 2 * F) * B) + 2 * B + F, hr, hb, by positivity, ?_⟩
  intro L t Q ε p i S hl hh ht ht' hm hq hv hs hd he hw
  let K := relativeVector m₁ m₂ L p i
  have hK : ‖K‖ ≤ k := by
    unfold K
    rw [norm_relativeVector h₁ h₂, relative, RelativeStates.incoming]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hμ.le) ℏ_nonneg
  have hK' : ‖K‖ ≤ R := by unfold R; linarith
  have hR : 2 * (2 * π / L) ≤ R := by unfold R; linarith
  have hQ : 1 ≤ Q := by unfold R at hq; linarith
  have htL := (le_self_pow₀ ht (by decide : (2 : ℕ) ≠ 0)).trans ((div_le_one hl).mp hm)
  have hc := hcost hl hh ht ht' htL hQ hK hd he hw
  have ht₀ := zero_lt_one.trans_le ht
  refine (spectral_totalRate_le h₁ h₂ hl a he ht₀ p i (hR.trans hq)
    (by change 4 * ‖K‖ ≤ Q; unfold R at hq; linarith) hs hR
    (by change 4 * ‖K‖ ≤ R - _; unfold R; linarith) hc).trans ?_
  have hlog := log_nonneg ht
  have hQ₀ := zero_lt_one.trans_le hQ
  exact combine_errors (mul_le_mul_of_nonneg_left hv (by positivity)) (hlead hl hh ht hQ hK')
    hF.le hB.le (by positivity) (by positivity) (by positivity) hm
    (div_le_self zero_le_one (by simpa using Real.sqrt_le_sqrt ht)) (hw.trans hb')

end PhyslibColdAtoms.Mixtures.Contact
