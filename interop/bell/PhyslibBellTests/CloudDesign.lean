/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.CloudThreshold
import PhyslibColdAtoms.Measurement.CondensateOptimum
import PhyslibColdAtoms.Measurement.PopulationFringe

/-!
# A calibrated cloud design and its local control

In ten percent of trials both regions are empty. The other trials have
either two or ten atoms per region in equal proportion. All three cases
remain in the sample. We use a common visibility of 99 percent on the
occupied sectors and resolve each atom with the same clean counter.
-/

namespace PhyslibBellTests.Cloud

open PhyslibQuantumMechanics PhyslibColdAtoms CondensateBell PopulationBell
open PhyslibQuantumOptics Eberhard CountParity Real
noncomputable section

/-- Resolved fluorescence is one of the stochastic binary rules on
the complete count, even if the detector has a background. -/
def readout (D : Counter) (N : ℕ) : Fine.Response ℕ where
  mass _ a k := kernel D N k a
  measurable _ _ := measurable_of_countable _
  nonneg _ a _ := CountParity.nonneg D _ a
  total _ _ := CountParity.total D _

theorem recorded_binned (D G : Counter) (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) :
    recorded D G N M V φ A B =
    binned N M (occupied N M V) φ A B (readout D N) (readout G M) := by
  funext x y a b
  simp only [recorded, binned, readout, mul_assoc]

/-- The ideal count bound also applies to arbitrary detector parameters. -/
theorem recorded_bound (D G : Counter) {N M : ℕ} (hn : 0 < N) (hm : 0 < M)
    {V : ℝ} (hv : |V| ≤ 1) (φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
    |Fine.score (recorded D G N M V φ A B) x y| ≤ max 2 (2 * √2 * |V|) := by
  rw [recorded_binned, occupied, ite_eq_right (by omega)]
  exact binned_score_le hn hm hv φ A B _ _ x y

def source : Source (Fin 3) where
  left := ![0, 2, 10]
  right := ![0, 2, 10]
  weight := ![1/10, 9/20, 9/20]
  nonneg i := by fin_cases i <;> norm_num
  total := by norm_num [Fin.sum_univ_three]

def visibility (_ : Fin 3) : ℝ := 99/100

def signal := Counter.clean (199/200) (by norm_num [Set.mem_Icc])
def control := Counter.clean (9/10) (by norm_num [Set.mem_Icc])

variable (φ : ℝ)

/-- The readout gain is raised to the total number of atoms.
The vacuum contributes a constant two before weighting. -/
theorem design_score (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    Fine.score (tuned (Counter.clean η hη) (Counter.clean η hη) φ source visibility)
      false false =
    2 * (1/10 + 9/20 * ((1-η)^4 + (1-η)^20)) +
      2 * √2 * (9/20 * (99/100) * (η^4 + η^20)) := by
  rw [tuned_score]
  norm_num [baseline, amplitude, source, visibility, Fin.sum_univ_three,
    contrast, occupied, bias, Counter.clean, Counter.gain]
  ring

def reference := tuned signal signal φ source visibility

theorem reference_valid : Fine.Valid (reference φ) :=
  tuned_valid _ _ _ _ _ (by intros; norm_num [visibility])

theorem reference_score : 321/125 ≤ Fine.score (reference φ) false false := by
  rw [reference, signal, design_score]
  have hs : 1411/1000 ≤ √2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]
  norm_num
  linarith

theorem reference_nonlocal : reference φ ∉ Fine.localPolytope := by
  intro h
  linarith [(abs_le.mp ((Fine.local_constraints h).2.2 false false)).2, reference_score φ]

/-- At ninety percent efficiency even advance sharing of both counts
cannot produce a violation by changing the angles of the parity test. -/
theorem control_local (A B : ℕ × ℕ → Bool → ℝ) :
    source.announced (sectors control control φ source visibility) A B ∈ Fine.localPolytope := by
  have hb : 0 ≤ bias control := by norm_num [bias, control, Counter.gain, Counter.clean]
  have hv : ∀ i, 0 < source.weight i → visibility i ∈ Set.Icc (0:ℝ) 1 := by
    intros; norm_num [visibility, Set.mem_Icc]
  refine (all_local_iff control control φ source visibility hb hb hv).mpr ?_ A B
  have hs : √2 ≤ 3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [baseline, amplitude, source, visibility, Fin.sum_univ_three,
    contrast, occupied, bias, control, Counter.clean, Counter.gain]
  linarith

theorem control_tuned : tuned control control φ source visibility ∈ Fine.localPolytope :=
  control_local φ (fun p => alice p.1) (fun p => bob p.2 φ)

end
end PhyslibBellTests.Cloud
