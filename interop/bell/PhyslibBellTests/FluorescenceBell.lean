/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.FluorescenceGates
import PhyslibQuantumMechanics.Nonlocality.RamseyField

/-!
# A Ramsey CHSH violation read out by registered fluorescence

Assume that each analysed atom survives with probability 99%. Conditional
on survival, transfer fails with probability 1% on input 0 and 2% on
input 1. Failure or loss leaves just background in the two gates.
Otherwise the local signal follows `cycling` or `quiet`. The transfer
model and conditional independence of the two readouts are hypotheses.

The response can differ between stations. `score_bound` allows any
cycling detuning within 1/30 of −1/2 and any momentum redistribution
on the shelved branch. `demo_score` gives a particular finite model.
The statements concern population probabilities before sampling.
-/

namespace PhyslibBellTests.Fluorescence

open PhyslibQuantumMechanics PhyslibQuantumMechanics.AtomicBell
open PhyslibColdAtoms.Doppler.ShelvingMotion
noncomputable section

/-- Forty live lifetimes at background rate 1/2000, using the same
independent Poisson assumption even in the absence of an atom. -/
def background : ℝ := 1 - Real.exp (-40/2000)

theorem background_bounds : 0 ≤ background ∧ background ≤ 2 / 100 := by
  unfold background
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)),
    by linarith [Real.add_one_le_exp (-40/2000)]⟩

/-- The unobserved transfer succeeds with probability p. No outcomes
are discarded on a failed transfer. -/
def trigger (p q : ℝ) : ℝ := p * q + (1-p) * background

private theorem trigger_mem {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) : trigger p q ∈ Set.Icc (0:ℝ) 1 := by
  have h := sub_nonneg.mpr hp.2
  constructor
  · exact add_nonneg (mul_nonneg hp.1 hq.1) (mul_nonneg h background_bounds.1)
  · unfold trigger
    linarith [mul_le_mul_of_nonneg_left hq.2 hp.1,
      mul_le_mul_of_nonneg_left background_bounds.2 h, hp.2]

private theorem cycle_mem (d : ℝ) : 1 - cycling d 0 0 ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hp,hs⟩ := cycling_law d
  have h := hs.summable.le_tsum (0,0) (fun p _ => hp p.1 p.2)
  rw [hs.tsum_eq] at h
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (hp _ _)⟩

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Input 0 transfers to the cycle. Input 1 transfers to the shelf.
Any click in either gate gives output 0, including a background click. -/
def instrument (d : ℝ) (P : Model σ) (i : σ) : Readout where
  bright := trigger (99/100 * (1 - 1/100)) (1 - cycling d 0 0)
  dark := trigger (99/100 * (1 - 2/100)) (1 - quiet P i)
  bright_mem := trigger_mem (by norm_num) (cycle_mem d)
  dark_mem := trigger_mem (by norm_num)
    ⟨sub_nonneg.mpr (quiet_le_one P i), by linarith [dark_bound P i]⟩

/-- Worst-case population gain and offset. -/
theorem calibration {d : ℝ} (hd : |d + 1/2| ≤ 1/30) (P : Model σ) (i : σ) :
    91/100 ≤ (instrument d P i).gain ∧ |(instrument d P i).offset| ≤ 5/100 := by
  have hi : 959/1000 ≤ (instrument d P i).bright := by
    change 959/1000 ≤ trigger _ _
    unfold trigger
    linarith [bright_bound hd, background_bounds.1]
  have lo : (instrument d P i).dark ≤ 45/1000 := by
    change trigger _ _ ≤ 45/1000
    unfold trigger
    linarith [dark_bound P i, background_bounds.2]
  rw [Readout.gain, Readout.offset, abs_le]
  have h₀ := (instrument d P i).dark_mem.1
  have h₁ := (instrument d P i).bright_mem.2
  constructor
  · linarith
  · constructor <;> linarith

/-- A uniform lower bound on the score even if the two atoms and
their local detunings and recoils differ. The common error ε is the
sum of the two accumulated Ramsey phase errors in radians. -/
theorem score_bound {d e : ℝ} (hd : |d + 1/2| ≤ 1/30) (he : |e + 1/2| ≤ 1/30)
    (P : Model σ) (i : σ) (Q : Model τ) (j : τ) (α : ℝ) {ε : ℝ} (h : |ε| ≤ 1/5) :
    2.2 ≤ Fine.score (Ramsey.record (instrument d P i) (instrument e Q j) α ε)
      false false := by
  obtain ⟨hA,hA'⟩ := calibration hd P i
  obtain ⟨hB,hB'⟩ := calibration he Q j
  have hb := mul_le_mul hA' hB' (abs_nonneg _) (by norm_num)
  rw [← abs_mul, abs_le] at hb
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hsq
  have hc : 98/100 ≤ Real.cos ε := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := ε)]
  have hs : (7:ℝ)/5 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [Ramsey.record_score]
  have ha : 0 ≤ (instrument d P i).gain := le_trans (by norm_num) hA
  have hb' : 0 ≤ (instrument e Q j).gain := le_trans (by norm_num) hB
  have hc' : 0 ≤ Real.cos ε := le_trans (by norm_num) hc
  have hterm : 2 * (7/5) * (91/100) * (91/100) * (98/100) ≤
      2 * Real.sqrt 2 * (instrument d P i).gain * (instrument e Q j).gain * Real.cos ε := by
    gcongr
  linarith [hb.1]

/-- A three-label recoil example. Map the three possible emission
directions to fixed labels with shifts −1/50, 0 and 1/50. -/
def recoil : Model (Fin 3) :=
  Model.three (fun i => ((i.val : ℝ) - 1) / 50) (fun _ _ k => k)

/-- Matched instruments, both starting the shelved branch on the
central momentum label. The nominal Ramsey phase is zero. -/
def demo (ε : ℝ) : Fine.Table :=
  Ramsey.record (instrument (-1/2) recoil 1) (instrument (-1/2) recoil 1) 0 ε

theorem demo_valid (ε : ℝ) : Fine.Valid (demo ε) := (Ramsey.record_law _ _ _ _).1

theorem demo_noSignalling (ε : ℝ) : Fine.NoSignalling (demo ε) :=
  (Ramsey.record_law _ _ _ _).2

theorem demo_score {ε : ℝ} (h : |ε| ≤ 1/5) : 2.2 ≤ Fine.score (demo ε) false false :=
  score_bound (d := -1/2) (e := -1/2) (by norm_num) (by norm_num) recoil 1 recoil 1 0 h

theorem demo_nonlocal {ε : ℝ} (h : |ε| ≤ 1/5) : demo ε ∉ Fine.localPolytope := by
  intro hm
  have hf := (Fine.local_constraints hm).2.2 false false
  linarith [demo_score h, le_abs_self (Fine.score (demo ε) false false)]

end
end PhyslibBellTests.Fluorescence
