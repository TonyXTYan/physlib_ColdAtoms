/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Trap.ShelvingWindows
import PhyslibQuantumOptics.Sources.DeadTime

/-!
# Reading out a local qubit with two fluorescence gates

After the analysis pulse assume a state-selective transfer into either
a stationary two-level cycling transition or a shelved sublevel of a
moving three-level atom. This conditional preparation is a physical
input. The decision is positive on at least one click in either live
gate. The atom evolves unobserved in the gap.

The live gates last 20 lifetimes each with a gap of 10. Detection
efficiency is 1/2 and independent background is 1/2000 per lifetime.
`bright_bound` bounds the empty probability in the cycling branch by
0.021. `dark_bound` bounds the trigger probability in the other branch
by 0.045, uniformly over finite recoil models with return rate 1/2000.
-/

namespace PhyslibBellTests.Fluorescence

open Matrix PhyslibQuantumOptics.Detector PhyslibQuantumMechanics.AtomicPhysics
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

/-- Distribution of the two counts in the cycling branch. -/
def cycling (d : ℝ) : ℕ → ℕ → ℝ :=
  pair (drive d 1) (decay 1) () (1/2) (1/2000) 20 10 20 (stationary 1 d 1)

theorem cycling_law (d : ℝ) :
    (∀ n m, 0 ≤ cycling d n m) ∧ HasSum (fun p : ℕ × ℕ => cycling d p.1 p.2) 1 := by
  exact pair_law _ _ (drive_hermitian _ _) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (stationary_posSemidef zero_lt_one d 1) (stationary_trace _ _ _)

/-- Any refinement to candidate times has the same decision law for a
counter that starts live, even when it stays dead across the gap. -/
theorem cycling_dead_time (d τ : ℝ) (D : DeadTime.Refinement (cycling d)) :
    1 - D.law τ 0 0 = 1 - cycling d 0 0 := by rw [D.empty]

/-- Removing background changes only a scalar in the silent map. -/
private theorem silence (d : ℝ) :
    noClick (drive d 1) (decay 1) () (1/2) (1/100) 20 =
      (Real.exp (-19/100) : ℂ) • noClick (drive d 1) (decay 1) () (1/2) (1/2000) 20 := by
  have h (b : ℝ) := missed (decay 1) () (drive d 1) (1/2) b (by norm_num : (0:ℝ) ≤ 20)
  refine (h (1/100)).unique ?_
  apply ((h (1/2000)).const_smul (Real.exp (-19/100) : ℂ)).congr_fun
  intro n
  rw [smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num

private theorem rescale (d : ℝ) :
    ordinary d 0 0 = Real.exp (-38/100) * cycling d 0 0 := by
  rw [ordinary, cycling, pair_empty, pair_empty, silence]
  simp only [_root_.smul_apply, map_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.exp_add, show (-19:ℝ)/100 + -19/100 = -38/100 by norm_num]
  simp [mass, trace_smul, Complex.mul_re, -Complex.ofReal_exp]

/-- Silent outcomes include missed photons in each of the two windows. -/
theorem bright_bound {d : ℝ} (hd : |d + 1/2| ≤ 1/30) :
    cycling d 0 0 < 21/1000 := by
  have h := ordinary_quiet hd
  rw [rescale] at h
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-38/100))
    ((cycling_law d).1 0 0)
  linarith

section Motion

open PhyslibColdAtoms.Doppler.ShelvingMotion

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Purely shelved input with a specified momentum label. -/
def stored (i : σ) (j : σ) : Shelving.Mat :=
  if j = i then diagonal ![(0:ℂ),0,1] else 0

omit [Fintype σ] in
private theorem stored_positive (i j : σ) : (stored i j).PosSemidef := by
  unfold stored
  split
  · apply PosSemidef.diagonal
    intro k
    fin_cases k <;> simp
  · exact PosSemidef.zero

private theorem stored_mass (i : σ) : PhyslibColdAtoms.Doppler.ShelvingMotion.mass (stored i) = 1 := by
  rw [mass_apply]
  simp [stored, apply_ite Matrix.trace, apply_ite Complex.re, trace_diagonal, Fin.sum_univ_three]

private theorem stored_weight (i : σ) :
    PhyslibColdAtoms.Doppler.ShelvingMotion.weight (stored i) = 1 := by
  rw [weight_apply]
  simp only [stored, apply_ite Shelving.dark]
  simp [Shelving.dark]

/-- The moving atom is driven throughout the gap. Decays of an excited
atom return to the shelf with probability 1/100. Only cycling photons
are detected. -/
def quiet (P : Model σ) (i : σ) : ℝ :=
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass
    (PhyslibColdAtoms.Doppler.ShelvingMotion.pair P 1 (-1/2) 1 (1/100) (1/2000)
      (1/2) (1/2000) 20 10 20 (stored i))

theorem quiet_le_one (P : Model σ) (i : σ) : quiet P i ≤ 1 := by
  have hη : (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have hb : (1:ℝ)/100 ∈ Set.Icc (0:ℝ) 1 := by norm_num
  have ht : (0:ℝ) ≤ 20 := by norm_num
  have hr : (0:ℝ) ≤ 1/2000 := by norm_num
  have hp := flow_positive P 1 (-1/2) 1 (1/100) (1/2000) (1/2000) hη.2 ht (stored_positive i)
  have hq := flow_positive P 1 (-1/2) 1 (1/100) (1/2000) 0 zero_le_one
    (by norm_num : (0:ℝ) ≤ 10) hp
  refine (mass_le P (-1/2) 1 zero_le_one hb hη hr ht (1/2000) hq).trans ?_
  rw [mass_flow]
  exact (mass_le P (-1/2) 1 zero_le_one hb hη hr ht (1/2000) (stored_positive i)).trans_eq
    (stored_mass i)

/-- The 50 lifetimes of possible return and 40 of live background
give at most a 4.5 per cent probability of a positive decision. -/
theorem dark_bound (P : Model σ) (i : σ) : 1 - quiet P i ≤ 45 / 1000 := by
  have h := PhyslibColdAtoms.Doppler.ShelvingMotion.pair_bound P (-1/2) 1 zero_le_one
    (by norm_num : (1:ℝ)/100 ∈ Set.Icc (0:ℝ) 1)
    (by norm_num : (0:ℝ) ≤ 1/2000) (by norm_num : (1:ℝ)/2 ≤ 1) (1/2000)
    (by norm_num : (0:ℝ) ≤ 20) (by norm_num : (0:ℝ) ≤ 10) (by norm_num : (0:ℝ) ≤ 20)
    (stored_positive i)
  rw [stored_weight, one_mul] at h
  have hlo := (Real.add_one_le_exp _).trans h
  unfold quiet
  linarith only [hlo]

end Motion
end
end PhyslibBellTests.Fluorescence
