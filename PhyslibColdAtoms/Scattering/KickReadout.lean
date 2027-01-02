/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KickDistribution
import PhyslibColdAtoms.Scattering.KickEnergy
import PhyslibColdAtoms.Scattering.KickLimit
import PhyslibColdAtoms.Scattering.TranslatedWeight
import PhyslibColdAtoms.Scattering.LadderScore

/-!
# A calibrated pulse over a continuum of momenta

## Overview

The same square pulse acts on every ladder in the admitted region.
Its strength and phase are constant. The diagonal frequencies vary
with the input momentum. Convergence of finite ladder evolutions gives
measurable transition amplitudes for the infinite ladder.

## Key results

* `KickSelection.frequencies` relates both local ladders to the physical
  momenta at every rung.
* `KickSelection.integrable_counts` justifies integrating each outcome of the
  detector law. A pointwise identity alone would not ensure this.
* `KickSelection.counts_score` relates the detector counts to the local score.

## Hypotheses

Total momentum zero, equal masses one and ℏ = 1. The independent
lattice Hamiltonians apply once the collision measurement state has
been prepared. No further interaction between the atoms is included.
A pulse lasts 25π in ladder units or 1600π in the collision time units.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory PhyslibQuantumMechanics.Bragg PhyslibQuantumMechanics.Bell
noncomputable section

/-- One pulse, fixed across the window, with intended phase `θ`.
The strength is expressed in the scaled ladder units. -/
structure KickSetting (θ : ℝ) where
  drive : ℝ
  phase : ℝ
  calibration : |drive - 1 / 50| + 1 / 50 * |phase - θ| ≤ 0.0001

namespace KickSetting

variable {θ : ℝ}

/-- Nominal settings meet the calibration requirements for every target phase. -/
def nominal (θ : ℝ) : KickSetting θ := ⟨1/50, θ, by norm_num⟩

end KickSetting

/-- A fixed selection of first inputs. The opposite station uses the
negative momenta. The translated partners are determined by the same kick. -/
structure KickSelection where
  /-- First inputs of the paired ladders, chosen before the settings. -/
  labels : Set Space3
  /-- The selection admits probability integrals. -/
  measurable : MeasurableSet labels
  /-- The transverse ball ensures unique rung labels. -/
  subset : labels ⊆ transverseRegion
  /-- At every selected momentum the drive is within the certified detuning range. -/
  detuning : ∀ {k}, k ∈ labels → |kickDetuning k| ≤ 0.0001

namespace KickSelection

/-- The original single strip about equal kinetic energy. -/
def central : KickSelection :=
  ⟨kickWindow, measurableSet_kickWindow, kickWindow_subset, fun hk => kickDetuning_le hk⟩

variable (S : KickSelection) {θ : ℝ}

/-- Extend the frequency parameter by zero outside the admitted region.
Only its value inside the window contributes to the integrals. -/
def offset (k : Space3) : ℝ := S.labels.indicator (fun k => -kickDetuning k / 4) k

/-- The selected detuning depends on the momentum alone. -/
theorem offset_of_mem {k : Space3} (hk : k ∈ S.labels) :
    S.offset k = -kickDetuning k / 4 :=
  Set.indicator_of_mem hk _

private lemma offset_bound (k : Space3) : |S.offset k| ≤ 1 / 40000 := by
  by_cases hk : k ∈ S.labels
  · rw [S.offset_of_mem hk, abs_div, abs_neg]
    norm_num
    linarith [S.detuning hk]
  · rw [offset, Set.indicator_of_notMem hk]
    norm_num

/-- Full ladder pulse for the two inputs labelled by `k`. -/
def pulse (a : KickSetting θ) (k : Space3) : CertifiedPulse θ :=
  CertifiedPulse.lattice (S.offset_bound k) a.calibration

/-- The two opposite kicks give identical shifted kinetic frequencies.
The factor 64 converts the physical frequencies to the units of the pulse. -/
theorem frequencies (a : KickSetting θ) {k : Space3} (hk : k ∈ S.labels) (n : ℤ) :
    (S.pulse a k).freq n =
      64 * (‖k + (n : ℝ) • kickQ‖ ^ 2 / 2 - (‖k‖ ^ 2 + ‖k + kickQ‖ ^ 2) / 4) ∧
    (S.pulse a k).freq n =
      64 * (‖-k + (n : ℝ) • (-kickQ)‖ ^ 2 / 2 - (‖-k‖ ^ 2 + ‖-k + -kickQ‖ ^ 2) / 4) := by
  rw [kick_energy, kick_energy_neg]
  change braggFreq 1 (1/2) 2 (S.offset k) n = _ ∧ braggFreq 1 (1/2) 2 (S.offset k) n = _
  rw [S.offset_of_mem hk]
  exact ⟨rfl, rfl⟩

/-- Widening a filter leaves the entire pulse on a shared ladder unchanged. -/
theorem pulse_eq_of_mem (T : KickSelection) (a : KickSetting θ) {k : Space3}
    (hs : k ∈ S.labels) (ht : k ∈ T.labels) : S.pulse a k = T.pulse a k := by
  let f : {r : ℝ // |r| ≤ 1 / 40000} → CertifiedPulse θ :=
    fun r => CertifiedPulse.lattice r.property a.calibration
  have he : (⟨S.offset k, S.offset_bound k⟩ : {r : ℝ // |r| ≤ 1 / 40000}) =
      ⟨T.offset k, T.offset_bound k⟩ :=
    Subtype.ext ((S.offset_of_mem hs).trans (T.offset_of_mem ht).symm)
  exact congrArg f he

/-- The amplitude at the negative port is measurable in the momentum label. -/
theorem measurable_negative (a : KickSetting θ) (j : Fin 2) :
    Measurable (fun k => (S.pulse a k).negative j) := by
  have hm : Measurable S.offset :=
    ((continuous_kickDetuning.neg.div_const 4).measurable.indicator S.measurable)
  refine measurable_port (ω := fun k => braggFreq 1 (1/2) 2 (S.offset k))
    (Ω := a.drive) (φ := a.phase) (ψ := fun k => (S.pulse a k).path j) ?_
    (fun k => ((S.pulse a k).path_spec j).1) j (fun k => ((S.pulse a k).path_spec j).2)
  intro n
  unfold braggFreq
  fun_prop

variable {α β : ℝ} (a : KickSetting α) (b : KickSetting β) (x : SquareIntegrable)

/-- Nine joint weights at a given momentum label, before integration. -/
def counts (k : Space3) : Click → Click → ℝ :=
  kickClicks (S.pulse a k) (S.pulse b k) (x k) (x (k + kickQ))

/-- The integrand of the measured correlation with all detector outcomes. -/
theorem counts_score (k : Space3) :
    clickProduct (S.counts a b x k) =
      ladderScore (S.pulse a k) (S.pulse b k) (x k) (x (k + kickQ)) :=
  clickProduct_kickClicks _ _ _ _

private lemma measurable_outcome {ι : Type} [MeasurableSpace ι]
    (p : ι → CertifiedPulse α) (q : ι → CertifiedPulse β)
    (ha : ∀ i, Measurable (fun k => (p k).negative i))
    (hb : ∀ i, Measurable (fun k => (q k).negative i))
    {u w : ι → ℂ} (hu : Measurable u) (hw : Measurable w) (i j : Fin 2) :
    Measurable (fun k => BraggPair.outcome (p k) (q k) (u k) (w k) i j) := by
  have hT := (hu.norm.pow_const 2).add (hw.norm.pow_const 2)
  have hA := hT.sub ((((hu.mul (ha 0)).norm.pow_const 2).add
    ((hw.mul (ha 1)).norm.pow_const 2)).const_mul (2 : ℝ))
  have hB := hT.sub ((((hu.mul (hb 0)).norm.pow_const 2).add
    ((hw.mul (hb 1)).norm.pow_const 2)).const_mul (2 : ℝ))
  have hC := ((hA.add hB).sub hT).add
    (((((hu.mul (ha 0)).mul (hb 0)).add ((hw.mul (ha 1)).mul (hb 1))).norm.pow_const 2).const_mul (4 : ℝ))
  unfold BraggPair.outcome
  dsimp only
  split_ifs
  · exact ((hT.add hA).add (hB.add hC)).div_const (4 : ℝ)
  · exact ((hT.add hA).sub (hB.add hC)).div_const (4 : ℝ)
  · exact ((hT.sub hA).add (hB.sub hC)).div_const (4 : ℝ)
  · exact ((hT.sub hA).sub (hB.sub hC)).div_const (4 : ℝ)

private lemma measurable_loss {ι : Type} [MeasurableSpace ι] (P : ι → Fin 2 → Fin 2 → ℝ)
    (h : ∀ i j, Measurable (fun k => P k i j)) (i j : Click) :
    Measurable (fun k => lossyProb (17/20) (17/20) (P k) i j) := by
  cases i <;> cases j <;> simp only [lossyProb, Fin.sum_univ_two]
  · exact (((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))).const_mul _
  · exact ((h 0 _).add (h 1 _)).const_mul _
  · exact ((h _ 0).add (h _ 1)).const_mul _
  · exact (h _ _).const_mul _

/-- Dependence on any measurable set of parameters, including both the
total and relative momenta of a pair. -/
theorem measurable_ladder_counts {ι : Type} [MeasurableSpace ι]
    (p : ι → CertifiedPulse α) (q : ι → CertifiedPulse β)
    (hp : ∀ i, Measurable (fun k => (p k).negative i))
    (hq : ∀ i, Measurable (fun k => (q k).negative i))
    {u w : ι → ℂ} (hu : Measurable u) (hw : Measurable w) (i j : Click) :
    Measurable (fun k => kickClicks (p k) (q k) (u k) (w k) i j) :=
  measurable_loss (fun k => BraggPair.outcome (p k) (q k) (u k) (w k))
    (measurable_outcome p q hp hq hu hw) i j

/-- Measurable local transition amplitudes suffice for the nine integrals.
The two stations may experience different kinetic detunings. -/
theorem integrable_ladder_counts (p : Space3 → CertifiedPulse α) (q : Space3 → CertifiedPulse β)
    (hp : ∀ i, Measurable (fun k => (p k).negative i))
    (hq : ∀ i, Measurable (fun k => (q k).negative i)) (i j : Click) :
    Integrable (fun k => kickClicks (p k) (q k) (x k) (x (k + kickQ)) i j) := by
  refine (integrable_kickInput x).mono' ?_ (ae_of_all _ fun k => ?_)
  · have hm := (Lp.stronglyMeasurable x).measurable
    exact (measurable_ladder_counts p q hp hq hm (hm.comp (measurable_id.add_const kickQ))
      i j).aestronglyMeasurable
  · obtain ⟨hn, he⟩ := kickClicks_law (p k) (q k) (x k) (x (k + kickQ))
    rw [Real.norm_of_nonneg (hn i j), kickInput, ← he]
    exact (Finset.single_le_sum (f := fun j => kickClicks (p k) (q k)
      (x k) (x (k + kickQ)) i j) (fun j _ => hn i j) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i))

/-- The incident weight dominates each cell, including the undetected outcomes. -/
theorem integrable_counts (i j : Click) :
    Integrable (fun k => S.counts a b x k i j) :=
  integrable_ladder_counts x (S.pulse a) (S.pulse b)
    (S.measurable_negative a) (S.measurable_negative b) i j

end KickSelection

namespace KickSetting

variable {θ : ℝ}

/-- Extend the frequency parameter by zero outside the admitted region.
Only its value inside the window contributes to the integrals. -/
def offset (k : Space3) : ℝ := kickWindow.indicator (fun k => -kickDetuning k / 4) k

/-- The central window with its calibrated pulse. -/
def pulse (a : KickSetting θ) (k : Space3) : CertifiedPulse θ :=
  KickSelection.central.pulse a k

/-- The two opposite kicks give identical shifted kinetic frequencies.
The factor 64 converts the physical frequencies to the units of the pulse. -/
theorem frequencies (a : KickSetting θ) {k : Space3} (hk : k ∈ kickWindow) (n : ℤ) :
    (a.pulse k).freq n =
      64 * (‖k + (n : ℝ) • kickQ‖ ^ 2 / 2 - (‖k‖ ^ 2 + ‖k + kickQ‖ ^ 2) / 4) ∧
    (a.pulse k).freq n =
      64 * (‖-k + (n : ℝ) • (-kickQ)‖ ^ 2 / 2 - (‖-k‖ ^ 2 + ‖-k + -kickQ‖ ^ 2) / 4) :=
  KickSelection.central.frequencies a hk n

/-- Measurability for the central window. -/
theorem measurable_negative (a : KickSetting θ) (j : Fin 2) :
    Measurable (fun k => (a.pulse k).negative j) :=
  KickSelection.central.measurable_negative a j

end KickSetting

variable {α β : ℝ} (a : KickSetting α) (b : KickSetting β) (x : SquareIntegrable)

/-- Nine joint weights at a given momentum label, before integration. -/
def kickCounts (k : Space3) : Click → Click → ℝ :=
  kickClicks (a.pulse k) (b.pulse k) (x k) (x (k + kickQ))

/-- The integrand of the measured correlation with all detector outcomes. -/
theorem kickCounts_score (k : Space3) :
    clickProduct (kickCounts a b x k) =
      ladderScore (a.pulse k) (b.pulse k) (x k) (x (k + kickQ)) :=
  KickSelection.central.counts_score a b x k

/-- The incident weight dominates each cell, including the undetected outcomes. -/
theorem integrable_kickCounts (i j : Click) :
    Integrable (fun k => kickCounts a b x k i j) :=
  KickSelection.central.integrable_counts a b x i j

end

end PhyslibColdAtoms.Scattering
