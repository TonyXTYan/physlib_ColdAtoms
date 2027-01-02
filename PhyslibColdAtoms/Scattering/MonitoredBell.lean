/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.BellProduct
import PhyslibQuantumMechanics.Nonlocality.CHSHPower

/-!
# Inspect the Bragg evidence after every incident pair

## Overview

Keep the three outcomes at each station. A negative port contributes
a true bit, the other port or a miss contributes false. Under this map
the sequential product after n trials is exactly the original product
on the first n shots. A failure to cross by n therefore implies a miss
at the prespecified horizon.

## Key results

* `BellLaw.record_change` preserves the change in the win indicator.
* `BellLaw.monitored_eq` identifies the two products on every record.
* `BellLaw.monitored_false_alarm` allows local devices with memory.
* `BellLaw.iid_false_alarm` also covers the original correlation null.
* `BellLaw.monitored_miss` transfers an existing fixed-run power bound.

## Hypotheses

For the local memory model the settings have conditional probability
one quarter even given past records and hidden response tables. The
stake is fixed here. For the original correlation null or the power
transfer, the complete shots are independent with a common law. Every
incident pair counts, including rejections and double misses.
-/

namespace PhyslibColdAtoms.Scattering.BellLaw

open MeasureTheory PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell
noncomputable section

/-- True is a negative port. Both a miss and the positive port give false. -/
def bit : Click → Bool
  | some 1 => true
  | _ => false

/-- Both settings and both binary outputs, with no coincidence cut. -/
def record (s : Shot) : CHSH.Record :=
  ((s.1, s.2.1), bit s.2.2.1, bit s.2.2.2)

/-- Replacing each local output by its bit preserves all 36 scores. -/
theorem record_change (s : Shot) : CHSH.change (record s) = change s := by
  rcases s with ⟨x, y, i, j⟩
  match i, j with
  | none, none | some 0, none | some 1, none | none, some 0 | none, some 1
  | some 0, some 0 | some 1, some 0 | some 0, some 1 | some 1, some 1 =>
    cases x <;> cases y <;> norm_num [CHSH.change, CHSH.score, CHSH.win,
      record, bit, change, win, target, value]

/-- The experiment retains a full shot before producing its two bits. -/
def run : CHSH.Run (CHSH.past Shot) := CHSH.readStream (measurable_of_finite record)

/-- Truncating an infinite record to n incident pairs. -/
def firstShots (n : ℕ) (u : ℕ → Shot) (i : Fin n) : Shot := u i

/-- The independent stream has exactly the original finite sample laws. -/
theorem firstShots_law (Q : BellLaw) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => Q.shot)).map (firstShots n) = Q.trials n := by
  unfold firstShots trials
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := Fin.val) Fin.val_injective,
    Measure.infinitePi_eq_pi]

variable {b : ℝ}

/-- Evidence using the same fixed stake at all inspection times. -/
def monitored (hb : b ∈ Set.Icc (0 : ℝ) 1) :=
  run.evidence (CHSH.constantStake _ b hb) CHSH.change

/-- The monitored and terminal products agree pointwise. -/
theorem monitored_eq (hb : b ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (u : ℕ → Shot) :
    monitored hb n u = evidence b (firstShots n u) := by
  change (∏ i ∈ Finset.range n, (1 + b * CHSH.change (record (u i)))) = _
  simp_rw [record_change]
  exact (Fin.prod_univ_eq_prod_range (fun i => 1 + b * change (u i)) n).symm

/-- A 5% bound over all times under a local model with memory. Every
earlier setting and click is in the observed past. -/
theorem monitored_false_alarm (μ : Measure (ℕ → Shot)) [IsProbabilityMeasure μ]
    (h : run.Local μ (1/4)) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {u | ∃ n, 20 ≤ monitored hb n u} ≤ 1/20 :=
  run.anytime_change _ h (by norm_num)

/-- The original local null bounds the four population correlations.
Independence of the complete records then suffices for monitoring, even
without a hidden-state model for the other details of the output tables. -/
theorem iid_false_alarm (L : BellLaw) (h : L.IsLocal) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.infinitePi (fun _ : ℕ => L.shot)).real
      {u | ∃ n, 20 ≤ monitored hb n u} ≤ 1/20 := by
  let s := CHSH.constantStake (CHSH.past Shot) b hb
  have hd (i : ℕ) : (Measure.infinitePi (fun _ : ℕ => L.shot))[
      CHSH.change ∘ run.read i | CHSH.past Shot i] ≤ᵐ[
      Measure.infinitePi (fun _ : ℕ => L.shot)] 0 := by
    have he := CHSH.fresh_mean L.shot i (measurable_of_finite change)
    have hm : (∫ a, change a ∂L.shot) ≤ 0 := by
      rw [change_mean]
      linarith only [L.local_chsh_le h]
    filter_upwards [he] with u hu
    have heq : CHSH.change ∘ run.read i = fun v => change (v i) :=
      funext fun v => record_change (v i)
    rw [heq, hu]
    exact hm
  exact ville (run.test s CHSH.change_abs hd) (capital_zero (run.factors s CHSH.change))
    (run.bounded s CHSH.change_abs).capital_nonneg (by norm_num)

/-- No crossing by n is contained in the fixed-sample miss event.
The existing miss probability therefore also bounds monitored failures. -/
theorem monitored_miss (Q : BellLaw) (hb : b ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => Q.shot)).real {u | ∀ i ≤ n, monitored hb i u < 20} ≤
      (Q.trials n).real (productReject b n)ᶜ := by
  rw [← firstShots_law, Measure.real, Measure.real,
    Measure.map_apply (by unfold firstShots; fun_prop) (Set.toFinite _).measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro u hu
  change ¬ 20 ≤ evidence b (firstShots n u)
  rw [← monitored_eq hb]
  exact (hu n le_rfl).not_ge

end
end PhyslibColdAtoms.Scattering.BellLaw
