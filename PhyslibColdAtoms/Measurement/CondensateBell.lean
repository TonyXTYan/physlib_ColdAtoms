/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Measurement.CondensateBorn
import PhyslibColdAtoms.Measurement.CondensatePhase

/-!
# CHSH with collective rotations and count parity

## Overview

Two spatially separated spinor condensates contain N and M atoms, both
positive. Rotate every atom at each site through the same equatorial
basis change. Count the atoms in the negative port and return the parity.
This binary measurement is available without individual addressing.
Every count is assigned, for odd and even populations alike.

## Key results

* `table_eq` derives all sixteen probabilities by summing the joint
  count law. `corr` gives V cos(Nα + Mβ + φ).
* `tuned` compensates the phase of the source. `ideal` recovers the
  full ideal two-qubit circuit distribution at unit contrast.
* `equatorial_max` gives the attained absolute maximum 2√2 |V|.
  `all_local_iff` gives the visibility threshold for locality of every
  two-setting table within this measurement family.

## Hypotheses

The cat source, homogeneous local pulses and number-resolving detection
are ideal apart from the stated mixture of relative signs. The choice
of optimal angles uses each station's own population and the calibrated
source phase. The bound concerns equatorial rotations followed by parity.
-/

namespace PhyslibColdAtoms.CondensateBell

open PhyslibQuantumMechanics Finset Real

noncomputable section

/-- Send each count pair to exactly one output pair. -/
def table (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) : Fine.Table := fun x y a b =>
  ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
    if parity k = a ∧ parity l = b then counts N M V φ (α x) (β y) k l else 0

/-- No trial is excluded by taking parity. -/
theorem all_counts (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) (x y : Bool) :
    (∑ a, ∑ b, table N M V φ α β x y a b) =
    ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1), counts N M V φ (α x) (β y) k l := by
  simp only [table, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  cases parity k <;> cases parity l <;> simp

variable {N M : ℕ}

/-- Pairing counts of the same parity preserves the entire interference term. -/
theorem table_eq (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ) :
    table N M V φ α β = phaseTable V φ (fun x => N * α x) (fun y => M * β y) := by
  funext x y a b
  let c := 1 + Circuit.sign a * Circuit.sign b * (V * cos (N * α x + M * β y + φ))
  calc
    _ = ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
          ((if parity k = a then weight N k else 0) *
            (if parity l = b then weight M l else 0)) * c := by
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      by_cases hk : parity k = a <;> by_cases hl : parity l = b <;>
        simp [hk, hl, counts_eq, c]
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_parity_weight hM, sum_parity_weight hN,
        phaseTable, c]
      ring

theorem valid (hN : 0 < N) (hM : 0 < M) {V : ℝ} (hV : |V| ≤ 1) (φ : ℝ) (α β : Bool → ℝ) :
    Fine.Valid (table N M V φ α β) := by
  rw [table_eq hN hM]
  exact phaseTable_valid hV ..

theorem noSignalling (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ) :
    Fine.NoSignalling (table N M V φ α β) := by
  rw [table_eq hN hM]
  exact phaseTable_noSignalling ..

theorem corr (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ) (x y : Bool) :
    Fine.corr (table N M V φ α β) x y = V * cos (N * α x + M * β y + φ) := by
  rw [table_eq hN hM, phaseTable_corr]

/-- Without coherence, the outputs are independent fair bits at every angle. -/
theorem incoherent_table (hN : 0 < N) (hM : 0 < M) (φ : ℝ) (α β : Bool → ℝ) :
    table N M 0 φ α β = Fine.isotropic 0 := by
  rw [table_eq hN hM]
  funext x y a b
  simp [phaseTable, Fine.isotropic]

/-- Scale each azimuth inversely with its local population. -/
theorem tuned (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
    table N M V φ (alice N) (bob M φ) = Fine.isotropic (V * (√2 / 2)) := by
  rw [table_eq hN hM]
  simp_rw [alice_phase hN, bob_phase hM]
  exact phaseTable_tuned V φ

theorem ideal (hN : 0 < N) (hM : 0 < M) (φ : ℝ) :
    table N M 1 φ (alice N) (bob M φ) = Circuit.ideal := by
  rw [tuned hN hM, one_mul, Circuit.ideal_eq]

theorem score_le (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ) (x y : Bool) :
    |Fine.score (table N M V φ α β) x y| ≤ 2 * √2 * |V| := by
  rw [table_eq hN hM]
  exact phaseTable_score_le ..

theorem equatorial_max (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
    IsGreatest {s : ℝ | ∃ α β, s = |Fine.score (table N M V φ α β) false false|}
      (2 * √2 * |V|) := by
  constructor
  · refine ⟨alice N, bob M φ, ?_⟩
    rw [tuned hN hM, Fine.score_isotropic]
    norm_num [abs_mul, abs_of_nonneg, abs_div]
    ring
  · rintro s ⟨α, β, rfl⟩
    exact score_le hN hM V φ α β false false

theorem tuned_local_iff (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
    table N M V φ (alice N) (bob M φ) ∈ Fine.localPolytope ↔ √2 * |V| ≤ 1 := by
  rw [tuned hN hM, Fine.isotropic_local_iff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √2 / 2)]
  constructor <;> intro h <;> linarith

/-- For each choice of two local settings there is a local model precisely
up to the critical contrast. The models may depend on the choice of settings. -/
theorem all_local_iff (hN : 0 < N) (hM : 0 < M) {V : ℝ} (hV : |V| ≤ 1) (φ : ℝ) :
    (∀ α β, table N M V φ α β ∈ Fine.localPolytope) ↔ √2 * |V| ≤ 1 := by
  constructor
  · exact fun h => (tuned_local_iff hN hM V φ).mp (h _ _)
  · intro h α β
    refine Fine.mem_localPolytope_iff.mpr
      ⟨valid hN hM hV φ α β, noSignalling hN hM V φ α β, fun x y => ?_⟩
    exact (score_le hN hM V φ α β x y).trans (by linarith)

end
end PhyslibColdAtoms.CondensateBell
