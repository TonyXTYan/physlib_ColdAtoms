/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.OpticalDrift

/-!
# Dependent records with the optical win floor

Take independent draws from the noisy optical example. Before each new
trial the stations share Alice's previous setting bit. When it is true,
both stations invert their own output, including the bit for a miss. The
first trial uses the original labels. The new bits are encoded by local
tag lists in the nominal gates, keeping every trial.

* `dependent` proves that the first two registered records are dependent.
* `win_floor` and `power` certify the conditional win floor and miss bound.

This is a statistical example with synthetic tag lists. An inverted miss
represents a new output label. It makes no claim that the original optical
detector would have fired. The score itself is unchanged on every path.
-/

namespace PhyslibBellTests.Dependent

open PhyslibQuantumMechanics.CHSH PhyslibQuantumOptics.Eberhard MeasureTheory ProbabilityTheory

noncomputable section

/-- The underlying source draws are independent. -/
abbrev law := Measure.infinitePi (fun _ : ℕ => exampleLaw.records)

private def previous : ℕ → (ℕ → Record) → Bool
  | 0, _ => false
  | n+1, w => (w n).1.1

private theorem known (n : ℕ) : Measurable[past Record n] (previous n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (past_measurable (α := Record) (Nat.lt_succ_self n)).fst.fst

private def relabel (p : Bool × Record) : Record :=
  if p.1 then (p.2.1, !p.2.2.1, !p.2.2.2) else p.2

private def run : Run (past Record) where
  read n w := relabel (previous n w, w n)
  known n := (measurable_of_finite relabel).comp
    (((known n).mono ((past _).mono (Nat.le_succ n)) le_rfl).prodMk
      (past_measurable (Nat.lt_succ_self n)))

/-- Every time slot receives a pair of locally relabelled tag lists. -/
def experiment := Experiment.every nominal run

/-- The parity of the two outputs survives every simultaneous flip. -/
theorem score_eq (n : ℕ) (w : ℕ → Record) :
    score (experiment.capture.run.read n w) = score (w n) := by
  simp only [experiment, Experiment.every, run_encode, run, relabel]
  cases previous n w <;> simp [score, win]

/-- The required conditional win probability is attained after relabelling. -/
theorem win_floor : OpticalDrift.WinFloor experiment law := by
  intro n _
  have he : score ∘ experiment.capture.run.read n = fun w => score (w n) :=
    funext (score_eq n)
  rw [he, show experiment.live n = Set.univ by rfl, cond_univ]
  filter_upwards [fresh_mean exampleLaw.records n (measurable_of_finite score)] with w hw
  exact (hw.trans exampleLaw.records_score).ge

/-- The five per cent miss bound still applies at live trial 21,745. -/
theorem power :
    law.real (experiment.miss (constantStake _ (1/26) (by norm_num)) (advantage (1/4))
      20 21745) ≤ 1/20 := by
  have hc (w) (n : ℕ) : Herald.count experiment.live n w = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Herald.count_active _ (Set.mem_univ w), ih]
  exact OpticalDrift.stopped experiment win_floor
    (ae_of_all _ fun w => ⟨21745, (hc w 21745).ge⟩)

private def settings (b : Bool) : Set Record := {z | z.1 = (b, false)}

private theorem settings_rate (p : Law) (b : Bool) : p.records.real (settings b) = 1/4 := by
  rw [← integral_indicator_one (Set.toFinite _).measurableSet, integral_fintype Integrable.of_finite]
  have h := p.total b false
  simp only [Fintype.sum_bool] at h
  cases b <;> simp [settings, Fintype.sum_prod_type, p.records_atom, Set.indicator] <;> linarith

private theorem rate (i : ℕ) (s : Set Record) :
    law.real ((fun w => w i) ⁻¹' s) = exampleLaw.records.real s := by
  rw [Measure.real, ← Measure.map_apply (measurable_pi_apply i) (Set.toFinite s).measurableSet,
    law, Measure.infinitePi_map_eval]
  rfl

private theorem asymmetry :
    exampleLaw.cell false false true true ≠ exampleLaw.cell false false false false := by
  have ht := exampleLaw.total false false
  have ha := exampleLaw.left false false
  have hb := exampleLaw.right false false
  have hs : exampleLaw.alice false + exampleLaw.bob false < 1 := by
    change (1/10000 + (1 - 1/10000) * 0.95 * (source (1/3)).alice false) +
      (1/5000 + (1 - 1/5000) * 0.90 * (source (1/3)).bob false) < 1
    rw [(singles _).1, (singles _).2]
    norm_num [share]
  simp only [Fintype.sum_bool] at ht ha hb
  linarith

/-- Independence would give the same chance of two true bits at settings
(false, false) on the second record for either first setting of Alice,
holding Bob's first setting fixed. The detector marginals rule this out. -/
theorem dependent :
    ¬ IndepFun (experiment.capture.run.read 0) (experiment.capture.run.read 1) law := by
  simp only [experiment, Experiment.every, run_encode]
  intro hi
  have hd : IndepFun (fun w : ℕ → Record => w 0) (fun w => w 1) law :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => exampleLaw.records)
      (X := fun _ => id) (fun _ => measurable_id)).indepFun Nat.zero_ne_one
  let t : Set Record := {((false,false),true,true)}
  have he (b : Bool) : law.real (run.read 1 ⁻¹' t) =
      exampleLaw.cell false false (!b) (!b) / 4 := by
    let u : Set Record := {((false,false),!b,!b)}
    have hx : run.read 0 ⁻¹' settings b ∩ run.read 1 ⁻¹' t =
        (fun w => w 0) ⁻¹' settings b ∩ (fun w => w 1) ⁻¹' u := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine and_congr_right fun h => ?_
      change (w 0).1 = (b,false) at h
      cases b <;> simp [run, relabel, previous, h, t, u, Prod.ext_iff]
    have hs := (Set.toFinite (settings b)).measurableSet
    have hr := hi.measure_inter_preimage_eq_mul _ t hs (Set.toFinite t).measurableSet
    rw [hx, hd.measure_inter_preimage_eq_mul _ u hs (Set.toFinite u).measurableSet] at hr
    have hh := congrArg ENNReal.toReal hr
    simp only [ENNReal.toReal_mul, ← Measure.real_def] at hh
    unfold u at hh
    rw [show run.read 0 = fun w => w 0 by rfl, rate, rate, settings_rate,
      Law.records_atom] at hh
    linarith
  apply asymmetry
  have e := (he false).symm.trans (he true)
  simp only [Bool.not_false, Bool.not_true] at e
  linarith

end
end PhyslibBellTests.Dependent
