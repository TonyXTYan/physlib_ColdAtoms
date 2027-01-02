/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.PlatformExamples
import PhyslibQuantumMechanics.Nonlocality.NetworkThreshold
import PhyslibQuantumMechanics.Nonlocality.RepeaterBell
import PhyslibQuantumOptics.Sources.InterfaceBell
import PhyslibQuantumOptics.Sources.RemoteBell

/-!
# Hybrid Bell tests on a common record

The interface produces an atom and a photon. The remote protocol heralds
two atoms. The repeater announces its correction and delivers a pair to
the endpoints. In each case compare complete setting-conditioned laws
in the chosen local frames. Any herald or correction precedes the choices.

Keeping the middle result at a third station gives a different test.
A local endpoint table can coexist with a source-independence violation.
The last comparison matches visibility parameters across these two
protocols without identifying their sample spaces.
-/

namespace PhyslibBellTests.Hybrid

open PhyslibQuantumMechanics PhyslibQuantumOptics CHSH MeasureTheory Filter
noncomputable section

/-- Same ideal probability for every pair of outcomes at every setting. -/
theorem ideal_laws :
    Interface.ideal = Circuit.ideal ∧ Remote.ideal = Circuit.ideal ∧
      Repeater.table Repeater.perfect = Circuit.ideal :=
  ⟨Interface.ideal_eq, Remote.ideal_eq, Repeater.ideal_eq⟩

/-- Choose the physical preparation before observing any data. -/
inductive Protocol
  | interface
  | remote
  | repeater

/-- Table conditional on a ready pair, including all detector outcomes. -/
def registered : Protocol → Fine.Table
  | .interface => Interface.design
  | .remote => Remote.design
  | .repeater => Repeater.design

/-- All three examples qualify for the 1,137-live-trial monitor. -/
theorem fits (p : Protocol) : Platforms.Fits Platforms.photon (registered p) := by
  have h : Platforms.photon.floor ≤ (81:ℝ)/100 := by norm_num [Platforms.photon]
  cases p with
  | interface => exact ⟨Interface.design_valid, h.trans Interface.design_win⟩
  | remote => exact ⟨Remote.design_valid, h.trans Remote.design_win⟩
  | repeater => exact ⟨Repeater.design_valid, h.trans Repeater.design_win⟩

/-- A different calibrated hybrid source can be used on each live slot.
The game probability has to hold conditionally on the observed past. -/
theorem drift {Ω : Type*} [m : MeasurableSpace Ω] {F : MeasureTheory.Filtration ℕ m}
    {L : Layout} (E : Experiment L F) (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (h : ∀ i, μ (E.live i) ≠ 0 → ∀ᵐ ω ∂(ProbabilityTheory.cond μ (E.live i)),
      ∃ p, (ProbabilityTheory.cond μ (E.live i))[score ∘ E.capture.run.read i | F i] ω =
        Settings.uniform.game (registered p))
    (ha : ∀ᵐ ω ∂μ, ∃ n, 1137 ≤ Herald.count E.live n ω) :
    μ.real (E.miss (Platforms.photon.bet F) (advantage (1/4)) 20 1137) ≤ 1/20 := by
  apply Platforms.drift E (T := Platforms.photon) _ ha
  intro i hi
  filter_upwards [h i hi] with ω hω
  obtain ⟨p,hp⟩ := hω
  exact ⟨_, fits p, hp⟩

/-- Compare the locality thresholds at the same visibility. The
network has all four middle outcomes and finite hidden sources with
dependence at most d. The Werner chain uses the corrected endpoints. -/
theorem thresholds (v : Set.Icc (0:ℝ) 1) {d : ℝ} (hd : 0 ≤ d) :
    (Network.Within d (Network.family v.val) ↔ v.val ≤ 1/2 + d) ∧
    (Repeater.table (Repeater.werner v) ∈ Fine.localPolytope ↔ v.val ≤ Real.sqrt 2 / 2) :=
  ⟨Network.within_family v.property hd, Repeater.werner_local v⟩

/-- Both edge channels keep the bit with probability 4/5 and otherwise
replace it by a fair coin. The network needs at least 14% dependence.
Two independent 80% Werner links give a local corrected endpoint table. -/
theorem separation (d : ℝ) (hd : 0 ≤ d) :
    (Network.Within d (Network.noisy (4/5) (4/5) Network.Swap.born) ↔ 7/50 ≤ d) ∧
    let w := Repeater.werner ⟨4/5, by norm_num⟩
    Repeater.table (Repeater.join w w) ∈ Fine.localPolytope := by
  constructor
  · rw [Network.Swap.coupled_iff (by norm_num) (by norm_num) hd]
    constructor <;> intro h <;> linarith
  · dsimp only
    rw [Repeater.join_werner, Repeater.werner_local]
    change (4:ℝ)/5 * (4/5) ≤ Real.sqrt 2 / 2
    have hs : (1.4:ℝ) < Real.sqrt 2 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith

end
end PhyslibBellTests.Hybrid
