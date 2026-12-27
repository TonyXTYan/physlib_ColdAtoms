/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DesignBell
import PhyslibColdAtoms.Scattering.DesignSource
import PhyslibColdAtoms.Scattering.OptimalStrips

/-!
# Exact and rounded designs for the moving-source test

## Overview

The two optima are defined by real roots. Bound their rates with
rational interval arithmetic, rounding π outwards. The minimum
long-flight count under the quadratic rule is 26,623,955,302,657 pairs.
An integer flight time and nine decimal places in the phase half-width
cost only 31,004 more pairs. A different design maximises the guaranteed
Bell excess, and the earliest widest design tolerates the largest
spread in the direction of the kick.

## Key results

* `StripDesign.Guarantee.apply` transfers the numerical comparisons
  to actual admission, CHSH score and error control.
* `StripDesign.bestEvidence_bounds` and `StripDesign.minimum_count`
  give matching upper and lower bounds for the sufficient-count rule.
* `StripDesign.bestExcess_bounds` covers the other continuous optimum.
* `StripDesign.evidencePlan_bounds`, `StripDesign.excessPlan_bounds`,
  `StripDesign.widest_bounds` and `StripDesign.baseline_bounds` compare
  four rational designs by the same rule.

## Hypotheses

Use the fixed-count, shared-calibration experiment of `DesignBell`.
The number of pairs suffices under the specified inequalities. It is
not a lower bound on what other estimates or tests could achieve.
Times use the unit-mass and unit-radius convention with ℏ = 1.
-/

namespace PhyslibColdAtoms.Scattering.StripDesign

open MeasureTheory BellLaw Set
noncomputable section

/-- Four performance figures for one eligible design. They are a
permitted total shear, a floor on joint admission, a strict floor
on the excess and a sufficient count of incident pairs. -/
structure Guarantee (D : StripDesign) (s f z : ℝ) (n : ℕ) : Prop where
  /-- The label volume covers the absolute error allowance. -/
  eligible : D.Eligible
  /-- Total momentum in the shear direction may range from −s to s. -/
  shear : s ≤ D.tolerance
  /-- Both filters pass on at least this fraction. -/
  joint : f ≤ D.admission
  /-- The CHSH score exceeds two by more than z. -/
  bell : z < D.excess
  /-- The product test meets its exponent target. -/
  count : 1536 ≤ (n : ℝ) * D.rate

/-- A total momentum within the reported shear and transverse bounds
belongs to the permitted box of half momenta. -/
theorem Guarantee.allowed {D : StripDesign} {s f z : ℝ} {n : ℕ} (H : D.Guarantee s f z n)
    {v : Space3} (hs : |((2 : ℝ) • v) 0 - ((2 : ℝ) • v) 1| ≤ s)
    (hy : |((2 : ℝ) • v) 1| ≤ 2 / 10 ^ 5) (hz : |((2 : ℝ) • v) 2| ≤ 2 / 10 ^ 5) :
    D.Allowed v :=
  D.allowed_iff_total.mpr ⟨hs.trans H.shear, hy, hz⟩

/-- Apply a design with the specified source, pulses, alternative and
local null. The three conclusions concern the same incident pairs. -/
theorem Guarantee.apply {D : StripDesign} {s f z : ℝ} {n : ℕ} (H : D.Guarantee s f z n)
    (ν : Measure Space3) [IsProbabilityMeasure ν] (p q : KickSetting 0)
    (hs : ∀ᵐ v ∂ν, D.Allowed v) {g : SquareIntegrable}
    (hg : ‖g - shellInput‖ ≤ 1 / 1000000000) (L : BellLaw) (hl : L.IsLocal) :
    let Q := D.scanLaw ν p q H.eligible hs hg
    f ≤ D.jointFraction ν (sphereMeasurement D.time g) ∧ 2 + z < Q.chsh ∧
      L.ControlsErrors Q (productReject D.bet n) :=
  ⟨H.joint.trans (D.joint_admission ν H.eligible hs hg),
    (add_lt_add_right H.bell 2).trans_le (D.bell ν p q H.eligible hs hg),
    D.test ν p q H.eligible hs hg L hl H.count⟩

/-- An integer flight time just above the shortest test's packing time. -/
def evidencePlan : StripDesign where
  time := 100580316
  width := 0.154221775
  radius := 50
  positive := by norm_num
  narrow := by norm_num
  fits := by push_cast; linarith only [Real.pi_lt_d20]

/-- An integer flight time for a nearly maximal guaranteed excess. -/
def excessPlan : StripDesign where
  time := 100599986
  width := 0.215688279
  radius := 50
  positive := by norm_num
  narrow := by norm_num
  fits := by push_cast; linarith only [Real.pi_lt_d20]

/-- The original 901-strip experiment evaluated with the sharper bounds. -/
theorem baseline_bounds :
    baseline.Guarantee (4 / 10 ^ 14) (4036 / 10 ^ 13) (2963 / 10 ^ 14) 261341506033995 := by
  constructor <;> norm_num [eligible_iff, tolerance, excess, rate, margin, moment,
    admission, density, baseline]

/-- Rounded 101-strip design for a short test. -/
theorem evidencePlan_bounds :
    evidencePlan.Guarantee (6133 / 10 ^ 15) (6937 / 10 ^ 12) (39515 / 10 ^ 14)
      26623955333661 := by
  constructor <;> norm_num [eligible_iff, tolerance, excess, rate, margin, moment,
    admission, density, evidencePlan]

/-- Rounded 101-strip design for a large Bell excess. -/
theorem excessPlan_bounds :
    excessPlan.Guarantee (8576 / 10 ^ 15) (9701 / 10 ^ 12) (44033 / 10 ^ 14)
      31411383402883 := by
  constructor <;> norm_num [eligible_iff, tolerance, excess, rate, margin, moment,
    admission, density, excessPlan]

/-- The 99-strip design with the largest shear tolerance. -/
theorem widest_bounds :
    widest.Guarantee (12 / 10 ^ 12) (133 / 10 ^ 10) (33397 / 10 ^ 14) 81374827807425 := by
  constructor <;> norm_num [eligible_iff, tolerance, excess, rate, margin, moment,
    admission, density, widest, earliest]

private def fractionBound (x y p : ℝ) : ℝ :=
  0.0448 * x * (101 / (320000 * (100 * p + y)))

private def rateBound (x y p : ℝ) : ℝ :=
  fractionBound x y p * (margin y ^ 2 / moment y)

private lemma rate_mono {a b c d p q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : d ≤ 0.3)
    (hp : 0 < p) (hab : a ≤ b) (hcd : c ≤ d) (hpq : p ≤ q) :
    rateBound a d q ≤ rateBound b c p := by
  have hm : margin d ≤ margin c := by
    unfold margin
    gcongr
  have hv : moment c ≤ moment d := by
    unfold moment
    gcongr
  have hz := margin_pos (hc.trans hcd) hd
  have hv' := moment_pos hc
  have hb := ha.trans hab
  have hq := hp.trans_le hpq
  have h := hc.trans hcd
  have := moment_pos h
  unfold rateBound fractionBound
  gcongr

private lemma rate_packed {h : ℝ} (hl : 0 < h) (hu : h ≤ 0.3) :
    (packed h hl hu).rate = rateBound h h Real.pi := by
  norm_num [packed, rate, rateBound, fractionBound, admission, density, packingTime]

private lemma rate_lower {h a b : ℝ} (hh : h ∈ Icc a b) (ha : 0 < a) (hb : b ≤ 0.3) :
    rateBound a b 3.14159265358979323847 ≤
      (packed h (ha.trans_le hh.1) (hh.2.trans hb)).rate := by
  rw [rate_packed]
  exact rate_mono ha.le (ha.le.trans hh.1) hb Real.pi_pos hh.1 hh.2 Real.pi_lt_d20.le

private lemma of_range {h a b s f z : ℝ} {n : ℕ} (hh : h ∈ Icc a b)
    (ha : 0.01 ≤ a) (hb : b ≤ 0.3)
    (hs : s ≤ 0.004 * a / (320000 * (100 * 3.14159265358979323847 + b)))
    (hf : f ≤ fractionBound a b 3.14159265358979323847)
    (hz : z < fractionBound a b 3.14159265358979323847 * margin b)
    (hn : 1536 ≤ (n : ℝ) * rateBound a b 3.14159265358979323847) :
    (packed h (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.01) (ha.trans hh.1))
      (hh.2.trans hb)).Guarantee s f z n := by
  have ha' : 0 < a := by linarith only [ha]
  have hl := ha'.trans_le hh.1
  have hu := hh.2.trans hb
  have hp := Real.pi_lt_d20.le
  have hp' := Real.pi_pos
  have hb' := hl.trans_le hh.2
  have hw : fractionBound a b 3.14159265358979323847 ≤ (packed h hl hu).admission := by
    norm_num only [admission, density, packed, packingTime, fractionBound, Nat.cast_ofNat]
    gcongr <;> linarith only [hh.1, hh.2, hp]
  have hm : margin b ≤ margin h := by
    unfold margin
    gcongr <;> exact hh.2
  constructor
  · rw [eligible_iff]
    simp only [packed, packingTime, Nat.cast_ofNat]
    constructor <;> linarith only [ha, hh.1, hp, Real.pi_gt_d2]
  · refine hs.trans ?_
    simp only [tolerance, packed, packingTime]
    gcongr <;> first | exact hh.1 | exact hh.2
  · exact hf.trans hw
  · exact hz.trans_le (mul_le_mul hw hm (margin_pos hb'.le hb).le
      (packed h hl hu).admission_pos.le)
  · exact hn.trans (mul_le_mul_of_nonneg_left (rate_lower hh ha' hb) (Nat.cast_nonneg n))

/-- The continuous optimum for the trial rule, with its count rounded
up to the next integer. -/
theorem bestEvidence_bounds :
    bestEvidence.Guarantee (6133 / 10 ^ 15) (6937 / 10 ^ 12) (39515 / 10 ^ 14)
      26623955302657 := by
  apply of_range evidenceWidth_mem (by norm_num) (by norm_num)
  all_goals norm_num [rateBound, fractionBound, margin, moment]

/-- The continuous maximum of the certified excess and a sufficient
count at this width. -/
theorem bestExcess_bounds :
    bestExcess.Guarantee (8576 / 10 ^ 15) (9701 / 10 ^ 12) (44033 / 10 ^ 14)
      31411383100292 := by
  apply of_range excessWidth_mem (by norm_num) (by norm_num)
  all_goals norm_num [rateBound, fractionBound, margin, moment]

/-- No long-flight design satisfies this sufficient-count inequality with fewer
than 26,623,955,302,657 pairs. This concerns the rule, not the number
required by nature or by every valid statistical test. -/
theorem minimum_count (D : StripDesign) (ht : 100000000 ≤ D.time) {n : ℕ} (hn : 1536 ≤ (n : ℝ) * D.rate) :
    26623955302657 ≤ n := by
  by_contra! h
  have hl : (n : ℝ) ≤ 26623955302656 := by exact_mod_cast Nat.le_of_lt_succ h
  have hu : bestEvidence.rate ≤ rateBound 0.154221774791694088 0.154221774791694087
      3.14159265358979323846 := by
    rw [bestEvidence, rate_packed]
    exact rate_mono (by linarith only [evidenceWidth_mem.1]) (by norm_num)
      (by linarith only [evidenceWidth_mem.2]) (by norm_num)
      evidenceWidth_mem.2 evidenceWidth_mem.1 Real.pi_gt_d20.le
  have bad := hn.trans (mul_le_mul hl ((D.rate_max ht).trans hu) D.rate_pos.le (by norm_num))
  norm_num [rateBound, fractionBound, margin, moment] at bad


end
end PhyslibColdAtoms.Scattering.StripDesign
