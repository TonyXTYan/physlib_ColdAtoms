/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumMechanics.Nonlocality.ActivationScore
import PhyslibQuantumOptics.Sources.OpticalTable

/-!
# Independent retention of mode readouts

The two stations independently retain their ideal bit or return +1
for a missing or ambiguous record. The retention probabilities are
fixed across settings and independent of the ideal bits. This is a
model of the final record, after the mode analysis. Every trial counts.

The ideal mean at each station is 1 − w, which need not vanish. Both
single-station terms therefore contribute to the signed CHSH score.
Conditioning on two retained records instead reproduces the ideal law
at any strictly positive retentions.
-/

namespace PhyslibBellTests.Modes

open PhyslibQuantumMechanics PhyslibQuantumOptics.Eberhard Real

noncomputable section

/-- A mode test with a logical two-qubit sector and deterministic +1
outputs on the other sectors. -/
structure Setup where
  /-- Probability of the logical sector. -/
  w : ℝ
  /-- Signed transverse visibility in that sector. -/
  v : ℝ
  hw : w ∈ Set.Icc (0 : ℝ) 1
  hv : |v| ≤ 1
  /-- Alice's polar angles. -/
  θ : Bool → ℝ
  /-- Alice's azimuths. -/
  φ : Bool → ℝ
  /-- Bob's polar angles. -/
  η : Bool → ℝ
  /-- Bob's azimuths. -/
  ψ : Bool → ℝ

namespace Setup

variable (D : Setup) (p q : Set.Icc (0 : ℝ) 1)

/-- Ideal outcomes, including all deterministic sectors. -/
def ideal : Fine.Table := Activation.table D.w D.v D.θ D.φ D.η D.ψ

theorem ideal_valid : Fine.Valid D.ideal := Activation.valid D.hw D.hv ..

/-- Either station reports the negative bit with probability w/2. -/
def law : Law where
  cell := D.ideal
  nonneg := D.ideal_valid.1
  total := D.ideal_valid.2
  alice _ := D.w / 2
  bob _ := D.w / 2
  left x y := (Activation.marginals D.w D.v D.θ D.φ D.η D.ψ x y true).1
  right x y := (Activation.marginals D.w D.v D.θ D.φ D.η D.ψ x y true).2

/-- Only a retained negative bit gives −1. A missed or ambiguous
record at either station gives +1 there, including on double misses. -/
def recorded : Fine.Table :=
  (D.law.read (.clean p.val p.property) (.clean q.val q.property)).cell

theorem valid : Fine.Valid (D.recorded p q) := Law.valid _

theorem noSignalling : Fine.NoSignalling (D.recorded p q) := Law.noSignalling _

/-- Decompose each probability by which of the two records survived. -/
theorem cell (x y a b : Bool) :
    D.recorded p q x y a b =
      p.val * q.val * D.ideal x y a b +
      p.val * (1 - q.val) * (if b then 0 else if a then D.w / 2 else 1 - D.w / 2) +
      (1 - p.val) * q.val * (if a then 0 else if b then D.w / 2 else 1 - D.w / 2) +
      (1 - p.val) * (1 - q.val) * (if a || b then 0 else 1) := by
  change D.law.observed _ _ x y a b = _
  cases a <;> cases b <;>
    simp [Law.observed, Counter.kernel, Counter.response, Counter.gain, Counter.clean,
      law, ideal, Activation.table, Activation.middle, Activation.fixed, Circuit.sign] <;> ring

theorem full : D.recorded 1 1 = D.ideal := by
  funext x y a b
  simp [cell]

/-- Selecting only trials with two usable records removes all
dependence on the two positive retention probabilities in this model. -/
theorem retained_cell (hp : 0 < p.val) (hq : 0 < q.val) (x y a b : Bool) :
    p.val * q.val * D.ideal x y a b /
      (∑ i, ∑ j, p.val * q.val * D.ideal x y i j) = D.ideal x y a b := by
  simp only [← Finset.mul_sum, D.ideal_valid.2, mul_one]
  exact mul_div_cancel_left₀ _ (mul_pos hp hq).ne'

theorem corr (x y : Bool) :
    Fine.corr (D.recorded p q) x y =
      p.val * q.val * Fine.corr D.ideal x y +
      (p.val * (1 - q.val) + (1 - p.val) * q.val) * (1 - D.w) +
      (1 - p.val) * (1 - q.val) := by
  simp [Fine.corr, cell]
  ring

/-- The two single-record terms have the same constant mean 1 − w. -/
theorem score (x y : Bool) :
    Fine.score (D.recorded p q) x y =
      p.val * q.val * Fine.score D.ideal x y +
      2 * (p.val * (1 - q.val) + (1 - p.val) * q.val) * (1 - D.w) +
      2 * (1 - p.val) * (1 - q.val) := by
  simp only [Fine.score, corr]
  ring

private theorem singles_nonneg :
    0 ≤ 2 * (p.val * (1 - q.val) + (1 - p.val) * q.val) * (1 - D.w) := by
  have hp := p.property.1
  have hq := q.property.1
  have hp' := sub_nonneg.mpr p.property.2
  have hq' := sub_nonneg.mpr q.property.2
  have hw := sub_nonneg.mpr D.hw.2
  positivity

/-- A uniform floor for these unequal retention guarantees, using
only the ideal score and nonnegative single-record contributions. -/
theorem floor {p q : Set.Icc (0 : ℝ) 1}
    (hp : 99/100 ≤ p.val) (hq : 199/200 ≤ q.val)
    (hs : 23/10 ≤ Fine.score D.ideal false false) :
    281/125 ≤ Fine.score (D.recorded p q) false false := by
  rw [score]
  have hm := mul_le_mul hp hq (by norm_num) p.property.1
  have ht := mul_le_mul hm hs (by norm_num) (mul_nonneg p.property.1 q.property.1)
  have hd := mul_nonneg (sub_nonneg.mpr p.property.2) (sub_nonneg.mpr q.property.2)
  linarith only [ht, hd, D.singles_nonneg p q]

/-- Bound every signed facet, including the effects of all missed records. -/
theorem score_bound (x y : Bool) :
    |Fine.score (D.recorded p q) x y| ≤
      2 + 2 * D.w * ((1 + √(1 + D.v ^ 2)) * p.val * q.val - p.val - q.val) := by
  have hd : 0 ≤ 2 * (1 - p.val) * (1 - q.val) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p.property.2))
      (sub_nonneg.mpr q.property.2)
  have hpq := mul_nonneg p.property.1 q.property.1
  have hs := mul_le_mul_of_nonneg_left
    (Activation.score_le D.hw D.hv D.θ D.φ D.η D.ψ x y) hpq
  rw [score, add_assoc]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (add_nonneg (D.singles_nonneg p q) hd), abs_mul, abs_of_nonneg hpq, ideal]
  linarith only [hs]

/-- Below the joint retention threshold every choice of the four axes
admits a single local model for all the records. -/
theorem low_retention
    (h : (1 + √(1 + D.v ^ 2)) * p.val * q.val ≤ p.val + q.val) :
    D.recorded p q ∈ Fine.localPolytope := by
  refine Fine.mem_localPolytope_iff.mpr
    ⟨D.valid p q, D.noSignalling p q, fun x y => (D.score_bound p q x y).trans ?_⟩
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) D.hw.1) (by linarith))

theorem zero_retention (h : p.val = 0 ∨ q.val = 0) :
    D.recorded p q ∈ Fine.localPolytope := by
  apply D.low_retention
  rcases h with h | h
  · simpa [h] using q.property.1
  · simpa [h] using p.property.1

/-- Keep the sector weight and coherence and choose optimal axes. -/
def tuned : Setup :=
  {D with θ := Circuit.alice, φ := 0, η := Activation.tilt D.v, ψ := 0}

theorem tuned_score :
    Fine.score (D.tuned.recorded p q) false false =
      2 + 2 * D.w * ((1 + √(1 + D.v ^ 2)) * p.val * q.val - p.val - q.val) := by
  rw [score]
  simp only [tuned, ideal, Activation.tuned_score]
  ring

/-- The threshold is sharp at every positive logical-sector weight.
A vanishing weight leaves the deterministic record. -/
theorem tuned_local_iff :
    D.tuned.recorded p q ∈ Fine.localPolytope ↔
      D.w = 0 ∨ (1 + √(1 + D.v ^ 2)) * p.val * q.val ≤ p.val + q.val := by
  constructor
  · intro h
    have hs := (le_abs_self _).trans ((Fine.local_constraints h).2.2 false false)
    rw [tuned_score] at hs
    by_contra! hn
    have hw := D.hw.1.lt_of_ne hn.1.symm
    exact hs.not_gt (lt_add_of_pos_right _
      (mul_pos (mul_pos (by norm_num) hw) (by linarith [hn.2])))
  · rintro (hz | h)
    · refine Fine.mem_localPolytope_iff.mpr
        ⟨D.tuned.valid p q, D.tuned.noSignalling p q, fun x y => ?_⟩
      simpa [tuned, hz] using D.tuned.score_bound p q x y
    · exact D.tuned.low_retention p q h

end Setup
end
end PhyslibBellTests.Modes
