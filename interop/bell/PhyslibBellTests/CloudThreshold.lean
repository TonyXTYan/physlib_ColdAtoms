/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibBellTests.CloudReadout

/-!
# Fluctuating populations and the recorded CHSH optimum

At nonnegative source contrast and nonnegative gate biases, the
parity-optimal angles maximise the recorded score simultaneously in
every sector. Each station needs only its own population, even with
unequal efficiencies. The phase offset is common and calibrated.

Only the optimisation needs these sign assumptions. The full score of
the tuned trial is valid for signed visibility and arbitrary background.
-/

namespace PhyslibBellTests.Cloud

open PhyslibQuantumMechanics PhyslibColdAtoms CondensateBell PopulationBell
open PhyslibQuantumOptics Eberhard CountParity Real
noncomputable section

variable (D G : Counter) (N M : ℕ) (V φ : ℝ)

/-- The assigned score has a constant contribution from the product of
the two local biases. -/
theorem score_eq (A B : Bool → ℝ) (x y : Bool) :
    Fine.score (recorded D G N M V φ A B) x y =
      2 * bias D ^ N * bias G ^ M +
      Fine.score (phaseTable (contrast D G N M V) φ
        (fun i => N * A i) (fun j => M * B j)) x y := by
  simp only [Fine.score, corr, phaseTable_corr]
  ring

/-- Calibration by local count. A region with zero atoms requires no pulse. -/
theorem sector_score :
    Fine.score (recorded D G N M V φ (alice N) (bob M φ)) false false =
      2 * bias D ^ N * bias G ^ M + 2 * √2 * contrast D G N M V := by
  rw [score_eq]
  by_cases h : N = 0 ∨ M = 0
  · simp [Fine.score, phaseTable_corr, contrast, occupied, h]
  have hn : 0 < N := by omega
  have hm : 0 < M := by omega
  simp_rw [alice_phase hn, bob_phase hm, phaseTable_tuned]
  rw [Fine.score_isotropic]
  simp
  ring

theorem sector_bound {V : ℝ} (hd : 0 ≤ bias D) (hg : 0 ≤ bias G) (hv : 0 ≤ V)
    (A B : Bool → ℝ) (x y : Bool) :
    |Fine.score (recorded D G N M V φ A B) x y| ≤
      2 * bias D ^ N * bias G ^ M + 2 * √2 * contrast D G N M V := by
  have hV : 0 ≤ occupied N M V := by unfold occupied; split <;> simp [hv]
  have hc : 0 ≤ contrast D G N M V := mul_nonneg (mul_nonneg
    (pow_nonneg (gain_mem D).1 _) (pow_nonneg (gain_mem G).1 _)) hV
  rw [score_eq]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * bias D ^ N * bias G ^ M)]
  have ht := phaseTable_score_le (contrast D G N M V) φ (fun i => N * A i)
    (fun j => M * B j) x y
  rw [abs_of_nonneg hc] at ht
  exact add_le_add le_rfl ht

variable {ι : Type*} [Fintype ι] (S : Source ι) (v : ι → ℝ)

/-- The source label is summed out after both local decisions. -/
def sectors (i : ι) := recorded D G (S.left i) (S.right i) (v i) φ

def tuned : Fine.Table := S.adapted (sectors D G φ S v) alice (fun n => bob n φ)

/-- All labels, including empty and one-sided trials, contribute here. -/
def baseline := ∑ i, S.weight i * (bias D ^ S.left i * bias G ^ S.right i)

/-- Only trials with both arms populated can carry the coherent part. -/
def amplitude := ∑ i, S.weight i * contrast D G (S.left i) (S.right i) (v i)

theorem tuned_valid (hv : ∀ i, 0 < S.weight i → |v i| ≤ 1) :
    Fine.Valid (tuned D G φ S v) :=
  S.valid (fun i hi => valid _ _ _ _ _ _ _ (hv i hi))

theorem tuned_no_signal : Fine.NoSignalling (tuned D G φ S v) :=
  S.noSignalling (fun _ _ => no_signal ..)

theorem tuned_score : Fine.score (tuned D G φ S v) false false =
    2 * baseline D G S + 2 * √2 * amplitude D G S v := by
  simp only [tuned, Source.adapted, Source.score_mix, sectors, sector_score,
    baseline, amplitude, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A bound uniform over all angles and all four choices of minus sign. -/
theorem announced_bound (hd : 0 ≤ bias D) (hg : 0 ≤ bias G)
    (hv : ∀ i, 0 < S.weight i → 0 ≤ v i)
    (A B : ℕ × ℕ → Bool → ℝ) (x y : Bool) :
    |Fine.score (S.announced (sectors D G φ S v) A B) x y| ≤
      2 * baseline D G S + 2 * √2 * amplitude D G S v := by
  rw [← tuned_score D G φ, tuned, Source.adapted, Source.score_mix]
  apply S.score_le
  intro i hi
  simp only [sectors, sector_score]
  exact sector_bound _ _ _ _ _ hd hg (hv i hi) ..

/-- Sharing both populations before the settings cannot improve the
all-trial optimum over equatorial angles at fixed parity readout,
even with unequal detector efficiencies. -/
theorem maximum (hd : 0 ≤ bias D) (hg : 0 ≤ bias G)
    (hv : ∀ i, 0 < S.weight i → v i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (S.adaptedScores (sectors D G φ S v) false false)
      (2 * baseline D G S + 2 * √2 * amplitude D G S v) ∧
    IsGreatest (S.announcedScores (sectors D G φ S v) false false)
      (2 * baseline D G S + 2 * √2 * amplitude D G S v) := by
  rw [← tuned_score D G φ, tuned, Source.adapted, Source.score_mix]
  apply S.adapted_max _ alice (fun n => bob n φ)
  · exact fun _ _ => rfl
  · intro i hi A B
    simp only [sectors, sector_score]
    exact sector_bound _ _ _ _ _ hd hg (hv i hi).1 ..

/-- Each announced choice of angles has a local model iff the best
signed score is at most two. This tests each binary table after
averaging over the labels. A table conditional on the announced
counts may still violate CHSH. -/
theorem all_local_iff (hd : 0 ≤ bias D) (hg : 0 ≤ bias G)
    (hv : ∀ i, 0 < S.weight i → v i ∈ Set.Icc (0:ℝ) 1) :
    (∀ A B, S.announced (sectors D G φ S v) A B ∈ Fine.localPolytope) ↔
    baseline D G S + √2 * amplitude D G S v ≤ 1 := by
  constructor
  · intro h
    have ht : tuned D G φ S v ∈ Fine.localPolytope :=
      h (fun p => alice p.1) (fun p => bob p.2 φ)
    have he := (le_abs_self _).trans ((Fine.local_constraints ht).2.2 false false)
    rw [tuned_score] at he
    linarith
  · intro h A B
    refine Fine.mem_localPolytope_iff.mpr ⟨S.valid (fun i hi => ?_),
      S.noSignalling (fun _ _ => no_signal ..), fun x y => ?_⟩
    · exact valid _ _ _ _ _ _ _ (by rw [abs_of_nonneg (hv i hi).1]; exact (hv i hi).2)
    · exact (announced_bound D G φ S v hd hg (fun i hi => (hv i hi).1) A B x y).trans
        (by linarith)

end
end PhyslibBellTests.Cloud
