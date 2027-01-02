/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.CircuitEvidence
import PhyslibQuantumMechanics.Nonlocality.FineBoxes

/-!
# Calibration error for complete records

Distance is total variation on the sixteen joint setting and outcome
cells. It includes changes of setting weights as well as output errors.
A bound on any one conditional output table alone is insufficient.

* `game_le` bounds the change in win probability with constant one.
* `sharp` shows that 7/200 is the largest universal radius taking a
  floor of 81% to 31/40. Even uniform no-signalling examples suffice.
-/

namespace PhyslibBellTests.RecordVariation

open PhyslibQuantumMechanics CHSH MeasureTheory

noncomputable section

/-- Sixteen joint masses for an ideal uniform choice of settings and
a possibly imperfect conditional output table. -/
def law (P : Fine.Table) (z : Record) : ℝ := P z.1.1 z.1.2 z.2.1 z.2.2 / 4

/-- Total variation between two discrete laws of complete records. -/
def tv (p q : Record → ℝ) : ℝ := (∑ z, |p z - q z|) / 2

/-- Expected value of a record statistic. -/
def mean (p f : Record → ℝ) : ℝ := ∑ z, p z * f z

variable {P Q : Fine.Table}

theorem mass (h : Fine.Valid P) : ∑ z, law P z = 1 := by
  simp only [Fintype.sum_prod_type, law, ← Finset.sum_div, h.2]
  norm_num

theorem wins (h : Fine.Valid P) : mean (law P) score = Settings.uniform.game P := by
  rw [← h.records_score, integral_fintype Integrable.of_finite]
  simp only [mean, Fintype.sum_prod_type, law, h.records_atom, smul_eq_mul]

/-- Centring the win indicator at 1/2 gives the exact factor of 1/2
in the sum of absolute differences. -/
theorem game_le {p q : Record → ℝ} (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1) :
    |mean p score - mean q score| ≤ tv p q := by
  have he : mean p score - mean q score =
      ∑ z, (p z - q z) * (score z - 1/2) := by
    simp only [mean, mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hq]
    ring
  rw [he, tv, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  have ha : |score z - 1/2| = 1/2 := by unfold score; split <;> norm_num
  rw [ha]
  ring_nf
  exact le_rfl

/-- Keeping the original setting distribution does not force any
improvement. A reduction by d in wins can cost exactly d in variation. -/
theorem attained {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.81) :
    ∃ P Q : Fine.Table, Fine.Valid P ∧ Fine.Valid Q ∧
      Fine.NoSignalling P ∧ Fine.NoSignalling Q ∧
      Settings.uniform.game P = 0.81 ∧ Settings.uniform.game Q = 0.81 - d ∧
      tv (law P) (law Q) = d := by
  let P := Fine.isotropic 0.62
  let Q := Fine.isotropic (0.62 - 2*d)
  have hp : Fine.Valid P := (Fine.isotropic_valid_iff _).mpr (by norm_num)
  have hq : Fine.Valid Q := (Fine.isotropic_valid_iff _).mpr (by
    rw [abs_le]; constructor <;> linarith)
  refine ⟨P,Q,hp,hq,Fine.isotropic_noSignalling _,Fine.isotropic_noSignalling _,?_,?_,?_⟩
  · rw [Settings.uniform_game hp]
    norm_num [P, Fine.score_isotropic]
  · rw [Settings.uniform_game hq]
    simp only [Q, Fine.score_isotropic, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    ring
  · have cell (z : Record) : |law P z - law Q z| = d/8 := by
      simp only [law, P, Q, Fine.isotropic]
      split
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith)]; ring
    simp only [tv, cell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [Record]
    ring

/-- Largest radius based solely on the 81% floor. This need not be
sharp for a particular calibrated device whose score has extra margin. -/
theorem sharp (r : ℝ) :
    (∀ P Q : Fine.Table, Fine.Valid P → Fine.Valid Q →
      Fine.NoSignalling P → Fine.NoSignalling Q → 0.81 ≤ Settings.uniform.game P →
      tv (law P) (law Q) ≤ r → 31/40 ≤ Settings.uniform.game Q) ↔ r ≤ 7/200 := by
  constructor
  · intro h
    by_contra! hr
    obtain ⟨P,Q,hp,hq,sp,sq,h₁,h₂,ht⟩ :=
      attained (d := min r 0.81) (le_min (by linarith) (by norm_num)) (min_le_right ..)
    have hh := h P Q hp hq sp sq h₁.ge (ht.trans_le (min_le_left ..))
    have hl : 7/200 < min r 0.81 := lt_min hr (by norm_num)
    linarith
  · intro hr P Q hp hq _ _ hg ht
    have h := (abs_le.mp (game_le (mass hp) (mass hq))).2
    rw [wins hp, wins hq] at h
    linarith

end
end PhyslibBellTests.RecordVariation
