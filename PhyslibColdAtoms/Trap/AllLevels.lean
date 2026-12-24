/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import PhyslibColdAtoms.Trap.Completeness
import PhyslibColdAtoms.Trap.Levels

/-!
# The product waves are all the levels of the trap

## Overview

`Trap/Levels` shows that products of one-dimensional levels are stationary states of an anisotropic
harmonic trap. Here it is shown that there are no others.

The only condition on a stationary state `ψ` is that it is square integrable. Nothing is asked of its
slope, and the equation is only needed against smooth test functions `φ` that vanish outside a
bounded region: `∫ (Hφ) ψ = E ∫ φ ψ`. For this the test functions are product waves cut off at a
distance `k → ∞`.

## Key results

* `integral_wave_eq_zero` : a square-integrable weak solution with energy `E` is orthogonal to every
  product wave with another energy.
* `weak_solution_eq`, `exists_energy_eq` : so it is a finite sum of the product waves with energy
  `E`, and if it is not zero then `E = ∑ (nᵢ + 1/2) ħωᵢ` for some `n`.
* `isWeakSolution_of_tise` : a twice differentiable solution of `Hψ = Eψ` is a weak solution.
* `stationary`, `finrank_stationary` : the twice differentiable square-integrable solutions of
  `Hψ = Eψ` form a space whose dimension is the number of `n` with energy `E`.
* `numLevels_eq_sum_finrank` : so `numLevels E` counts every level up to `E` with its multiplicity.
-/

namespace PhyslibColdAtoms

open MeasureTheory Filter Topology Finset Constants
open QuantumMechanics.OneDimension (HarmonicOscillator)
open PhyslibQuantumMechanics.Oscillator
open scoped ContDiff

/-! ## A. Cutting off a wave at a large distance -/

/-- A smooth function that is `1` for `|y| ≤ 1` and `0` for `|y| ≥ 2`. -/
private noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private noncomputable def bumpC (y : ℝ) : ℂ := (bump y : ℝ)

private theorem contDiff_bumpC : ContDiff ℝ ∞ bumpC := Complex.ofRealCLM.contDiff.comp bump.contDiff

private theorem hasCompactSupport_bumpC : HasCompactSupport bumpC :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

/-- The cut-off at distance about `k`. -/
noncomputable def cutoff (k : ℕ) (y : ℝ) : ℂ := bumpC (((k : ℝ) + 1)⁻¹ * y)

private theorem inv_pos' (k : ℕ) : 0 < ((k : ℝ) + 1)⁻¹ := by positivity

theorem contDiff_cutoff (k : ℕ) : ContDiff ℝ ∞ (cutoff k) :=
  contDiff_bumpC.comp (contDiff_const.mul contDiff_id)

theorem hasCompactSupport_cutoff (k : ℕ) : HasCompactSupport (cutoff k) := by
  have h : HasCompactSupport fun y : ℝ => bumpC (((k : ℝ) + 1)⁻¹ • y) :=
    HasCompactSupport.comp_smul hasCompactSupport_bumpC (inv_pos' k).ne'
  simpa only [smul_eq_mul] using! h

theorem norm_cutoff_le (k : ℕ) (y : ℝ) : ‖cutoff k y‖ ≤ 1 := by
  rw [cutoff, bumpC, Complex.norm_real, Real.norm_of_nonneg bump.nonneg]
  exact bump.le_one

theorem tendsto_cutoff (y : ℝ) : Tendsto (fun k => cutoff k y) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ * y) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const y
    simpa only [one_div, zero_mul] using h
  have h2 : bumpC 0 = 1 := by
    rw [bumpC, bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]; simp
  have h3 := (contDiff_bumpC.continuous.tendsto 0).comp h1
  rwa [h2] at h3

private theorem deriv_cutoff (k : ℕ) :
    deriv (cutoff k) = fun y => ((k : ℝ) + 1)⁻¹ • deriv bumpC (((k : ℝ) + 1)⁻¹ * y) :=
  funext fun y => deriv_comp_mul_left _ bumpC y

private theorem deriv_deriv_cutoff (k : ℕ) (y : ℝ) : deriv (deriv (cutoff k)) y =
    ((k : ℝ) + 1)⁻¹ • ((k : ℝ) + 1)⁻¹ • deriv (deriv bumpC) (((k : ℝ) + 1)⁻¹ * y) := by
  have hd : Differentiable ℝ (deriv bumpC) :=
    ((contDiff_infty_iff_deriv.1 contDiff_bumpC).2).differentiable (by simp)
  have h1 : HasDerivAt (fun y => deriv bumpC (((k : ℝ) + 1)⁻¹ * y))
      (((k : ℝ) + 1)⁻¹ • deriv (deriv bumpC) (((k : ℝ) + 1)⁻¹ * y)) y := by
    have h := (hd.comp (differentiable_id.const_mul ((k : ℝ) + 1)⁻¹) y).hasDerivAt
    refine h.congr_deriv ?_
    exact deriv_comp_mul_left _ (deriv bumpC) y
  rw [deriv_cutoff]
  exact (h1.const_smul ((k : ℝ) + 1)⁻¹).deriv

/-- The slope and curvature of the cut-off are at most `C / (k + 1)`. -/
theorem exists_cutoff_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (y : ℝ),
    ‖deriv (cutoff k) y‖ ≤ ((k : ℝ) + 1)⁻¹ * C ∧
      ‖deriv (deriv (cutoff k)) y‖ ≤ ((k : ℝ) + 1)⁻¹ * C := by
  have h1 := (contDiff_infty_iff_deriv.1 contDiff_bumpC).2
  have h2 := (contDiff_infty_iff_deriv.1 h1).2
  obtain ⟨A, hA⟩ := hasCompactSupport_bumpC.deriv.exists_bound_of_continuous h1.continuous
  obtain ⟨B, hB⟩ := hasCompactSupport_bumpC.deriv.deriv.exists_bound_of_continuous h2.continuous
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨A + B, by positivity, fun k y => ?_⟩
  have hk := inv_pos' k
  have hk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  constructor
  · rw [deriv_cutoff, norm_smul, Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left ((hA _).trans (by linarith)) hk.le
  · rw [deriv_deriv_cutoff, norm_smul, norm_smul, Real.norm_of_nonneg hk.le]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    calc _ ≤ 1 * B := mul_le_mul hk1 (hB _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith

/-! ## B. The one-dimensional levels -/

section oneD

variable (Q : HarmonicOscillator)

theorem contDiff_eigenfunction (n : ℕ) : ContDiff ℝ ∞ (Q.eigenfunction n) := by
  rw [Q.eigenfunction_eq]
  refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
  refine ((Polynomial.physHermite_contDiff n ∞).comp (contDiff_id.div_const _)).mul ?_
  exact Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const _)

theorem memLp_deriv_eigenfunction (n : ℕ) : MemLp (deriv (Q.eigenfunction n)) 2 volume := by
  have h : deriv (Q.eigenfunction n) = fun x => ((1 / Q.ξ : ℝ) : ℂ) *
      ((√(n / 2) : ℝ) * Q.eigenfunction (n - 1) x -
        (√((n + 1) / 2) : ℝ) * Q.eigenfunction (n + 1) x) :=
    funext fun x => (hasDerivAt_eigenfunction Q n x).deriv
  have h1 : ∀ p, MemLp (Q.eigenfunction p) 2 volume := fun p => Q.eigenfunction_memHS p
  rw [h]
  exact (((h1 (n - 1)).const_mul _).sub ((h1 (n + 1)).const_mul _)).const_mul _

/-- What is left over when the Hamiltonian acts on a level that has been cut off. -/
noncomputable def leftover (k n : ℕ) (y : ℝ) : ℂ :=
  (ℏ : ℂ) ^ 2 / (2 * Q.m) * (2 * deriv (cutoff k) y * deriv (Q.eigenfunction n) y +
    deriv (deriv (cutoff k)) y * Q.eigenfunction n y)

theorem schrodinger_cutoff (k n : ℕ) (y : ℝ) :
    Q.schrodingerOperator (fun y => cutoff k y * Q.eigenfunction n y) y =
      Q.eigenValue n * (cutoff k y * Q.eigenfunction n y) - leftover Q k n y := by
  have c1 : ∀ y, HasDerivAt (cutoff k) (deriv (cutoff k) y) y := fun y =>
    ((contDiff_cutoff k).differentiable (by simp) y).hasDerivAt
  have c2 : ∀ y, HasDerivAt (deriv (cutoff k)) (deriv (deriv (cutoff k)) y) y := fun y =>
    ((contDiff_infty_iff_deriv.1 (contDiff_cutoff k)).2.differentiable (by simp) y).hasDerivAt
  have e1 : ∀ y, HasDerivAt (Q.eigenfunction n) (deriv (Q.eigenfunction n) y) y := fun y =>
    ((contDiff_eigenfunction Q n).differentiable (by simp) y).hasDerivAt
  have e2 : ∀ y, HasDerivAt (deriv (Q.eigenfunction n)) (deriv (deriv (Q.eigenfunction n)) y) y :=
    fun y => ((contDiff_infty_iff_deriv.1 (contDiff_eigenfunction Q n)).2.differentiable
      (by simp) y).hasDerivAt
  have d1 : deriv (fun y => cutoff k y * Q.eigenfunction n y) = fun y =>
      deriv (cutoff k) y * Q.eigenfunction n y + cutoff k y * deriv (Q.eigenfunction n) y :=
    funext fun y => ((c1 y).mul (e1 y)).deriv
  have d2 : deriv (fun y => deriv (cutoff k) y * Q.eigenfunction n y +
      cutoff k y * deriv (Q.eigenfunction n) y) y =
      (deriv (deriv (cutoff k)) y * Q.eigenfunction n y +
        deriv (cutoff k) y * deriv (Q.eigenfunction n) y) +
      (deriv (cutoff k) y * deriv (Q.eigenfunction n) y +
        cutoff k y * deriv (deriv (Q.eigenfunction n)) y) :=
    (((c2 y).mul (e1 y)).add ((c1 y).mul (e2 y))).deriv
  have h := Q.schrodingerOperator_eigenfunction n y
  rw [HarmonicOscillator.schrodingerOperator] at h
  rw [HarmonicOscillator.schrodingerOperator, d1, d2, leftover]
  linear_combination (cutoff k y) * h

theorem continuous_leftover (k n : ℕ) : Continuous (leftover Q k n) := by
  have h1 := (contDiff_infty_iff_deriv.1 (contDiff_cutoff k)).2
  have h2 := (contDiff_infty_iff_deriv.1 h1).2.continuous
  have h3 := (contDiff_infty_iff_deriv.1 (contDiff_eigenfunction Q n)).2.continuous
  have h4 := h1.continuous
  have h5 := (contDiff_eigenfunction Q n).continuous
  unfold leftover
  fun_prop

theorem hasCompactSupport_leftover (k n : ℕ) : HasCompactSupport (leftover Q k n) := by
  have h1 := (hasCompactSupport_cutoff k).deriv
  have h2 := h1.deriv
  refine HasCompactSupport.intro (K := tsupport (deriv (cutoff k)) ∪
    tsupport (deriv (deriv (cutoff k)))) (h1.isCompact.union h2.isCompact) fun y hy => ?_
  rw [Set.mem_union, not_or] at hy
  rw [leftover, image_eq_zero_of_notMem_tsupport hy.1, image_eq_zero_of_notMem_tsupport hy.2]
  ring

/-- A square-integrable function above every `(k + 1) · leftover`. -/
noncomputable def leftoverBound (C : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  ((ℏ ^ 2 / (2 * Q.m) * C : ℝ) : ℂ) *
    (2 * (‖deriv (Q.eigenfunction n) y‖ : ℂ) + (‖Q.eigenfunction n y‖ : ℂ))

theorem memLp_leftoverBound (C : ℝ) (n : ℕ) : MemLp (leftoverBound Q C n) 2 volume := by
  have h1 : MemLp (Q.eigenfunction n) 2 volume := Q.eigenfunction_memHS n
  exact (((memLp_deriv_eigenfunction Q n).norm.ofReal.const_mul 2).add h1.norm.ofReal).const_mul _

theorem norm_leftoverBound {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (y : ℝ) : ‖leftoverBound Q C n y‖ =
    ℏ ^ 2 / (2 * Q.m) * C * (2 * ‖deriv (Q.eigenfunction n) y‖ + ‖Q.eigenfunction n y‖) := by
  have hm := Q.m_pos
  have e : leftoverBound Q C n y = ((ℏ ^ 2 / (2 * Q.m) * C *
      (2 * ‖deriv (Q.eigenfunction n) y‖ + ‖Q.eigenfunction n y‖) : ℝ) : ℂ) := by
    rw [leftoverBound]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem norm_leftover_le {C : ℝ} (hC : 0 ≤ C) (hb : ∀ (k : ℕ) (y : ℝ),
    ‖deriv (cutoff k) y‖ ≤ ((k : ℝ) + 1)⁻¹ * C ∧
      ‖deriv (deriv (cutoff k)) y‖ ≤ ((k : ℝ) + 1)⁻¹ * C) (k n : ℕ) (y : ℝ) :
    ‖leftover Q k n y‖ ≤ ((k : ℝ) + 1)⁻¹ * ‖leftoverBound Q C n y‖ := by
  have hm := Q.m_pos
  have hK : ‖(ℏ : ℂ) ^ 2 / (2 * Q.m)‖ = ℏ ^ 2 / (2 * Q.m) := by
    rw [show (ℏ : ℂ) ^ 2 / (2 * Q.m) = ((ℏ ^ 2 / (2 * Q.m) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_leftoverBound Q hC, leftover, norm_mul, hK]
  have h1 : ‖2 * deriv (cutoff k) y * deriv (Q.eigenfunction n) y +
      deriv (deriv (cutoff k)) y * Q.eigenfunction n y‖ ≤
      2 * (((k : ℝ) + 1)⁻¹ * C) * ‖deriv (Q.eigenfunction n) y‖ +
        ((k : ℝ) + 1)⁻¹ * C * ‖Q.eigenfunction n y‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, Complex.norm_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb k y).1 zero_le_two) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb k y).2 (norm_nonneg _)
  calc _ ≤ ℏ ^ 2 / (2 * Q.m) * (2 * (((k : ℝ) + 1)⁻¹ * C) * ‖deriv (Q.eigenfunction n) y‖ +
        ((k : ℝ) + 1)⁻¹ * C * ‖Q.eigenfunction n y‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end oneD

namespace HarmonicTrap

variable {d : ℕ} (T : HarmonicTrap d)

/-! ## C. Weak solutions -/

/-- The Hamiltonian acts on a product axis by axis. -/
theorem hamiltonian_prod (u : Fin d → ℝ → ℂ) (x : Fin d → ℝ) :
    T.hamiltonian (fun x => ∏ i, u i (x i)) x =
      ∑ i, (∏ j ∈ univ.erase i, u j (x j)) * (T.axis i).schrodingerOperator (u i) (x i) := by
  refine sum_congr rfl fun i _ => ?_
  have e : (fun y => ∏ j, u j (Function.update x i y j)) = fun y =>
      (∏ j ∈ univ.erase i, u j (x j)) * u i y := funext fun y => prod_update u x i y
  rw [e, schrodinger_const_mul]

/-- `Hψ = Eψ` tested against smooth functions of compact support, with `H` moved onto the test
function. Nothing is assumed about derivatives of `ψ`. -/
def IsWeakSolution (E : ℝ) (ψ : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ φ : (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, T.hamiltonian φ x * ψ x = E * ∫ x, φ x * ψ x

theorem memLp_wave (n : Fin d → ℕ) : MemLp (T.wave n) 2 volume :=
  memLp_prod fun i => (T.axis i).eigenfunction_memHS (n i)

/-- The product wave cut off at distance about `k`. -/
noncomputable def cutWave (n : Fin d → ℕ) (k : ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, (cutoff k (x i) * (T.axis i).eigenfunction (n i) (x i))

/-- What is left over from `(H - E) ` on the cut-off product wave, from axis `i`. -/
noncomputable def rest (n : Fin d → ℕ) (k : ℕ) (i : Fin d) (x : Fin d → ℝ) : ℂ :=
  (∏ j ∈ univ.erase i, (cutoff k (x j) * (T.axis j).eigenfunction (n j) (x j))) *
    leftover (T.axis i) k (n i) (x i)

theorem hamiltonian_cutWave (n : Fin d → ℕ) (k : ℕ) (x : Fin d → ℝ) :
    T.hamiltonian (T.cutWave n k) x = T.energy n * T.cutWave n k x - ∑ i, T.rest n k i x := by
  have h := T.hamiltonian_prod
    (fun i y => cutoff k y * (T.axis i).eigenfunction (n i) y) x
  have h' : T.hamiltonian (T.cutWave n k) x =
      ∑ i, (∏ j ∈ univ.erase i, (cutoff k (x j) * (T.axis j).eigenfunction (n j) (x j))) *
        (T.axis i).schrodingerOperator
          (fun y => cutoff k y * (T.axis i).eigenfunction (n i) y) (x i) := h
  rw [h', energy, Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : T.cutWave n k x =
      (∏ j ∈ univ.erase i, (cutoff k (x j) * (T.axis j).eigenfunction (n j) (x j))) *
        (cutoff k (x i) * (T.axis i).eigenfunction (n i) (x i)) :=
    (prod_erase_mul univ (fun i => cutoff k (x i) * (T.axis i).eigenfunction (n i) (x i))
      (mem_univ i)).symm
  rw [schrodinger_cutoff, rest, e]
  ring

theorem contDiff_cutWave (n : Fin d → ℕ) (k : ℕ) : ContDiff ℝ ∞ (T.cutWave n k) :=
  contDiff_prod fun i _ => ((contDiff_cutoff k).comp (contDiff_apply ℝ (fun _ => ℝ) i)).mul
    ((contDiff_eigenfunction (T.axis i) (n i)).comp (contDiff_apply ℝ (fun _ => ℝ) i))

theorem hasCompactSupport_cutWave (n : Fin d → ℕ) (k : ℕ) : HasCompactSupport (T.cutWave n k) := by
  refine HasCompactSupport.intro (K := Set.pi Set.univ fun _ => tsupport (cutoff k))
    (isCompact_univ_pi fun _ => (hasCompactSupport_cutoff k).isCompact) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact prod_eq_zero (mem_univ i) (by rw [image_eq_zero_of_notMem_tsupport hi, zero_mul])

theorem norm_cutWave_le (n : Fin d → ℕ) (k : ℕ) (x : Fin d → ℝ) :
    ‖T.cutWave n k x‖ ≤ ‖T.wave n x‖ := by
  rw [cutWave, wave, norm_prod, norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le k _)

/-- `rest n k i` as a product over the axes. -/
private theorem rest_eq (n : Fin d → ℕ) (k : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    T.rest n k i x = ∏ j, Function.update
      (fun j y => cutoff k y * (T.axis j).eigenfunction (n j) y) i
        (leftover (T.axis i) k (n i)) j (x j) := by
  rw [rest, ← prod_erase_mul univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem memLp_rest (n : Fin d → ℕ) (k : ℕ) (i : Fin d) :
    MemLp (T.rest n k i) 2 volume := by
  rw [funext fun x => T.rest_eq n k i x]
  refine memLp_prod fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    exact (continuous_leftover _ k _).memLp_of_hasCompactSupport (hasCompactSupport_leftover _ k _)
  · rw [Function.update_of_ne hj]
    exact ((contDiff_cutoff k).continuous.mul
      (contDiff_eigenfunction _ _).continuous).memLp_of_hasCompactSupport
        (hasCompactSupport_cutoff k).mul_right

/-- A square-integrable function above `(k + 1) · rest`. -/
private noncomputable def restBound (C : ℝ) (n : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) : ℂ :=
  ∏ j, Function.update (fun j => (T.axis j).eigenfunction (n j)) i
    (leftoverBound (T.axis i) C (n i)) j (x j)

private theorem memLp_restBound (C : ℝ) (n : Fin d → ℕ) (i : Fin d) :
    MemLp (T.restBound C n i) 2 volume := by
  refine memLp_prod fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]; exact memLp_leftoverBound _ C _
  · rw [Function.update_of_ne hj]; exact (T.axis j).eigenfunction_memHS (n j)

private theorem norm_rest_le {C : ℝ} (hC : 0 ≤ C) (hb : ∀ (k : ℕ) (y : ℝ),
    ‖deriv (cutoff k) y‖ ≤ ((k : ℝ) + 1)⁻¹ * C ∧
      ‖deriv (deriv (cutoff k)) y‖ ≤ ((k : ℝ) + 1)⁻¹ * C)
    (n : Fin d → ℕ) (k : ℕ) (i : Fin d) (x : Fin d → ℝ) :
    ‖T.rest n k i x‖ ≤ ((k : ℝ) + 1)⁻¹ * ‖T.restBound C n i x‖ := by
  have e : T.restBound C n i x = (∏ j ∈ univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
      leftoverBound (T.axis i) C (n i) (x i) := by
    rw [restBound, ← prod_erase_mul univ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [e, rest, norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ∏ j ∈ univ.erase i, ‖cutoff k (x j) * (T.axis j).eigenfunction (n j) (x j)‖ ≤
      ∏ j ∈ univ.erase i, ‖(T.axis j).eigenfunction (n j) (x j)‖ :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_cutoff_le k _)
  calc _ ≤ (∏ j ∈ univ.erase i, ‖(T.axis j).eigenfunction (n j) (x j)‖) *
        (((k : ℝ) + 1)⁻¹ * ‖leftoverBound (T.axis i) C (n i) (x i)‖) :=
        mul_le_mul h1 (norm_leftover_le _ hC hb k _ _) (norm_nonneg _)
          (prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by ring

variable {T} {E : ℝ} {ψ : (Fin d → ℝ) → ℂ}

/-- **Different energies are orthogonal.** A square-integrable weak solution with energy `E` has no
overlap with a product wave of another energy. -/
theorem integral_wave_eq_zero (hψ : MemLp ψ 2 volume) (hw : T.IsWeakSolution E ψ) {n : Fin d → ℕ}
    (hE : E ≠ T.energy n) : ∫ x, T.wave n x * ψ x = 0 := by
  obtain ⟨C, hC, hb⟩ := exists_cutoff_bound
  have hcut : ∀ k, MemLp (T.cutWave n k) 2 volume := fun k =>
    (T.contDiff_cutWave n k).continuous.memLp_of_hasCompactSupport (T.hasCompactSupport_cutWave n k)
  have i1 : ∀ k, Integrable fun x => T.cutWave n k x * ψ x := fun k => (hcut k).integrable_mul hψ
  have i2 : ∀ k i, Integrable fun x => T.rest n k i x * ψ x := fun k i =>
    (T.memLp_rest n k i).integrable_mul hψ
  -- the weak equation on the cut-off wave
  have h1 : ∀ k, ((T.energy n : ℂ) - E) * ∫ x, T.cutWave n k x * ψ x =
      ∫ x, (∑ i, T.rest n k i x) * ψ x := by
    intro k
    have h := hw _ (T.contDiff_cutWave n k) (T.hasCompactSupport_cutWave n k)
    have e : ∀ x, T.hamiltonian (T.cutWave n k) x * ψ x =
        T.energy n * (T.cutWave n k x * ψ x) - (∑ i, T.rest n k i x) * ψ x := fun x => by
      rw [hamiltonian_cutWave]; ring
    have i3 : Integrable fun x => (∑ i, T.rest n k i x) * ψ x := by
      simp only [sum_mul]
      exact integrable_finsetSum _ fun i _ => i2 k i
    simp only [e] at h
    rw [integral_sub ((i1 k).const_mul _) i3, integral_const_mul] at h
    linear_combination h
  -- the left side tends to the overlap with the full wave
  have h2 : Tendsto (fun k => ∫ x, T.cutWave n k x * ψ x) atTop (𝓝 (∫ x, T.wave n x * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖T.wave n x * ψ x‖)
      (fun k => (i1 k).aestronglyMeasurable) ((T.memLp_wave n).integrable_mul hψ).norm
      (fun k => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (T.norm_cutWave_le n k x) (norm_nonneg _)
    · refine Tendsto.mul_const _ (tendsto_finsetProd _ fun i _ => ?_)
      simpa using (tendsto_cutoff (x i)).mul_const ((T.axis i).eigenfunction (n i) (x i))
  -- the right side tends to zero
  have h3 : Tendsto (fun k => ∫ x, (∑ i, T.rest n k i x) * ψ x) atTop (𝓝 0) := by
    have iB : Integrable fun x => (∑ i, ‖T.restBound C n i x‖) * ‖ψ x‖ := by
      simp only [sum_mul]
      refine integrable_finsetSum _ fun i _ => ?_
      refine ((T.memLp_restBound C n i).integrable_mul hψ).norm.congr
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, norm_mul]
    have hle : ∀ k : ℕ, ‖∫ x, (∑ i, T.rest n k i x) * ψ x‖ ≤
        1 / ((k : ℝ) + 1) * ∫ x, (∑ i, ‖T.restBound C n i x‖) * ‖ψ x‖ := by
      intro k
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (iB.const_mul _) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, ← mul_assoc, mul_sum, one_div]
      exact mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun i _ =>
        T.norm_rest_le hC hb n k i x) (norm_nonneg _)
    refine squeeze_zero_norm hle ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (∫ x, (∑ i, ‖T.restBound C n i x‖) * ‖ψ x‖)
  have h4 := tendsto_nhds_unique ((h2.const_mul ((T.energy n : ℂ) - E)).congr h1) h3
  refine (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 ?_)
  exact_mod_cast hE.symm

variable (T E)

theorem finite_energy_le : {n | T.energy n ≤ E}.Finite := by
  refine (finite_excitation_le T.quantum_pos (E - T.groundEnergy)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq, energy_eq] at hn ⊢
  linarith

theorem finite_energy_eq : {n | T.energy n = E}.Finite :=
  (T.finite_energy_le E).subset fun _ hn => le_of_eq hn

/-- The labels `n` with energy exactly `E`. -/
noncomputable def shell : Finset (Fin d → ℕ) := (T.finite_energy_eq E).toFinset

theorem mem_shell {n : Fin d → ℕ} : n ∈ T.shell E ↔ T.energy n = E := by
  rw [shell, Set.Finite.mem_toFinset]; rfl

/-- The product waves are orthonormal. -/
theorem integral_wave_mul_wave (n p : Fin d → ℕ) :
    ∫ x, T.wave n x * T.wave p x = if n = p then 1 else 0 := by
  have e : ∀ x, T.wave n x * T.wave p x = ∏ i, (fun (i : Fin d) (y : ℝ) =>
      (T.axis i).eigenfunction (n i) y * (T.axis i).eigenfunction (p i) y) i (x i) := fun x => by
    rw [wave, wave, ← prod_mul_distrib]
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin d) (y : ℝ) =>
    (T.axis i).eigenfunction (n i) y * (T.axis i).eigenfunction (p i) y)]
  simp only [integral_eigenfunction_mul]
  split_ifs with h
  · exact prod_eq_one fun i _ => by rw [h, ite_eq_left rfl]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem integral_wave_mul_sum (c : (Fin d → ℕ) → ℂ) (s : Finset (Fin d → ℕ)) (k : Fin d → ℕ) :
    ∫ x, T.wave k x * ∑ n ∈ s, c n * T.wave n x = if k ∈ s then c k else 0 := by
  have e : ∀ x, T.wave k x * ∑ n ∈ s, c n * T.wave n x =
      ∑ n ∈ s, c n * (T.wave k x * T.wave n x) := fun x => by
    rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
  have hi : ∀ n ∈ s, Integrable fun x => c n * (T.wave k x * T.wave n x) := fun n _ =>
    ((T.memLp_wave k).integrable_mul (T.memLp_wave n)).const_mul (c n)
  simp only [e]
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, integral_wave_mul_wave, mul_ite, mul_one, mul_zero, sum_ite_eq]

theorem memLp_sum (c : (Fin d → ℕ) → ℂ) (s : Finset (Fin d → ℕ)) :
    MemLp (fun x => ∑ n ∈ s, c n * T.wave n x) 2 volume :=
  memLp_finsetSum _ fun n _ => (T.memLp_wave n).const_mul (c n)

variable {T E}

/-- **The product waves are all the levels.** A square-integrable weak solution with energy `E` is
the sum of its components along the product waves with that energy. -/
theorem weak_solution_eq (hψ : MemLp ψ 2 volume) (hw : T.IsWeakSolution E ψ) :
    ψ =ᵐ[volume] fun x => ∑ n ∈ T.shell E, (∫ y, T.wave n y * ψ y) * T.wave n x := by
  set c : (Fin d → ℕ) → ℂ := fun n => ∫ y, T.wave n y * ψ y
  have h := ae_zero_of_orthogonal_prod T.axis (hψ.sub (T.memLp_sum c (T.shell E))) fun k => by
    have e : ∀ x, (∏ i, (T.axis i).eigenfunction (k i) (x i)) *
        (ψ - fun x => ∑ n ∈ T.shell E, c n * T.wave n x) x =
        T.wave k x * ψ x - T.wave k x * ∑ n ∈ T.shell E, c n * T.wave n x := fun x => by
      rw [Pi.sub_apply, wave]; ring
    simp only [e]
    have j1 : Integrable fun x => T.wave k x * ψ x := (T.memLp_wave k).integrable_mul hψ
    have j2 : Integrable fun x => T.wave k x * ∑ n ∈ T.shell E, c n * T.wave n x :=
      (T.memLp_wave k).integrable_mul (T.memLp_sum c _)
    rw [integral_sub j1 j2, integral_wave_mul_sum]
    split_ifs with hk
    · exact sub_self _
    · rw [sub_zero]
      exact integral_wave_eq_zero hψ hw fun h => hk ((T.mem_shell E).2 h.symm)
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

/-- **No other energies**: a square-integrable weak solution that is not zero has
`E = ∑ (nᵢ + 1/2) ħωᵢ` for some `n`. -/
theorem exists_energy_eq (hψ : MemLp ψ 2 volume) (hw : T.IsWeakSolution E ψ)
    (h0 : ¬ ψ =ᵐ[volume] 0) : ∃ n, E = T.energy n := by
  by_contra hcon
  push Not at hcon
  refine h0 ((weak_solution_eq hψ hw).trans (Eventually.of_forall fun x => ?_))
  have hs : T.shell E = ∅ := eq_empty_of_forall_notMem fun n hn =>
    hcon n ((T.mem_shell E).1 hn).symm
  simp [hs]

/-! ## D. Twice differentiable solutions -/

/-- `∂ᵢφ`. -/
noncomputable def partialD (i : Fin d) (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ φ x (Pi.single i 1)

theorem contDiff_partialD {i : Fin d} {φ : (Fin d → ℝ) → ℂ} {m k : WithTop ℕ∞}
    (h : ContDiff ℝ k φ) (hm : m + 1 ≤ k) : ContDiff ℝ m (partialD i φ) :=
  (h.fderiv_right hm).clm_apply contDiff_const

theorem deriv_slice {φ : (Fin d → ℝ) → ℂ} (h : Differentiable ℝ φ) (x : Fin d → ℝ) (i : Fin d) :
    deriv (fun y => φ (Function.update x i y)) = fun y =>
      partialD i φ (Function.update x i y) :=
  funext fun y => ((h _).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_update x i y)).deriv

variable (T) in
/-- The Hamiltonian in terms of partial derivatives. -/
theorem hamiltonian_eq {φ : (Fin d → ℝ) → ℂ} (h : ContDiff ℝ 2 φ) (x : Fin d → ℝ) :
    T.hamiltonian φ x = ∑ i, (-(ℏ : ℂ) ^ 2 / (2 * T.m) * partialD i (partialD i φ) x +
      1 / 2 * T.m * T.ω i ^ 2 * x i ^ 2 * φ x) := by
  refine sum_congr rfl fun i _ => ?_
  have h1 : ContDiff ℝ 1 (partialD i φ) := contDiff_partialD h (by norm_num)
  rw [HarmonicOscillator.schrodingerOperator, deriv_slice (h.differentiable (by simp)),
    deriv_slice (h1.differentiable (by simp))]
  simp only [Function.update_eq_self]
  rfl

private theorem integral_parts {i : Fin d} {f g : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport f) :
    ∫ x, f x * partialD i g x = -∫ x, partialD i f x * g x := by
  have cf : Continuous (partialD i f) := (contDiff_partialD (m := 0) hf (by simp)).continuous
  have cg : Continuous (partialD i g) := (contDiff_partialD (m := 0) hg (by simp)).continuous
  have hc' : HasCompactSupport (partialD i f) := hc.fderiv_apply ℝ _
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((cf.mul hg.continuous).integrable_of_hasCompactSupport hc'.mul_right)
    ((hf.continuous.mul cg).integrable_of_hasCompactSupport hc.mul_right)
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)

variable (T) in
/-- The Hamiltonian can be moved from a test function to a twice differentiable wave. -/
theorem integral_hamiltonian_mul {φ : (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ x, T.hamiltonian φ x * ψ x = ∫ x, φ x * T.hamiltonian ψ x := by
  have p1 : ∀ i, ContDiff ℝ 1 (partialD i φ) := fun i => contDiff_partialD hφ (by norm_num)
  have q1 : ∀ i, ContDiff ℝ 1 (partialD i ψ) := fun i => contDiff_partialD hψ (by norm_num)
  have p2 : ∀ i, Continuous (partialD i (partialD i φ)) := fun i =>
    (contDiff_partialD (m := 0) (p1 i) (by simp)).continuous
  have q2 : ∀ i, Continuous (partialD i (partialD i ψ)) := fun i =>
    (contDiff_partialD (m := 0) (q1 i) (by simp)).continuous
  have c1 : ∀ i, HasCompactSupport (partialD i φ) := fun i => hc.fderiv_apply ℝ _
  have c2 : ∀ i, HasCompactSupport (partialD i (partialD i φ)) := fun i => (c1 i).fderiv_apply ℝ _
  have key : ∀ i, ∫ x, partialD i (partialD i φ) x * ψ x =
      ∫ x, φ x * partialD i (partialD i ψ) x := fun i => by
    rw [integral_parts (hφ.of_le (by norm_num)) (q1 i) hc,
      integral_parts (p1 i) (hψ.of_le (by norm_num)) (c1 i), neg_neg]
  have cV : ∀ i : Fin d, Continuous fun x : Fin d → ℝ =>
      1 / 2 * (T.m : ℂ) * T.ω i ^ 2 * (x i : ℂ) ^ 2 * (φ x * ψ x) := fun i => by
    have h1 := hφ.continuous
    have h2 := hψ.continuous
    fun_prop
  have iV : ∀ i : Fin d, Integrable fun x : Fin d → ℝ =>
      1 / 2 * (T.m : ℂ) * T.ω i ^ 2 * (x i : ℂ) ^ 2 * (φ x * ψ x) := fun i =>
    (cV i).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc.mul_right)
  have i1 : ∀ i, Integrable fun x => -(ℏ : ℂ) ^ 2 / (2 * T.m) *
      (partialD i (partialD i φ) x * ψ x) := fun i =>
    (((p2 i).mul hψ.continuous).integrable_of_hasCompactSupport (c2 i).mul_right).const_mul _
  have i2 : ∀ i, Integrable fun x => -(ℏ : ℂ) ^ 2 / (2 * T.m) *
      (φ x * partialD i (partialD i ψ) x) := fun i =>
    ((hφ.continuous.mul (q2 i)).integrable_of_hasCompactSupport hc.mul_right).const_mul _
  have e1 : ∀ x, T.hamiltonian φ x * ψ x = ∑ i, (-(ℏ : ℂ) ^ 2 / (2 * T.m) *
      (partialD i (partialD i φ) x * ψ x) +
        1 / 2 * (T.m : ℂ) * T.ω i ^ 2 * (x i : ℂ) ^ 2 * (φ x * ψ x)) := fun x => by
    rw [T.hamiltonian_eq hφ, sum_mul]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∀ x, φ x * T.hamiltonian ψ x = ∑ i, (-(ℏ : ℂ) ^ 2 / (2 * T.m) *
      (φ x * partialD i (partialD i ψ) x) +
        1 / 2 * (T.m : ℂ) * T.ω i ^ 2 * (x i : ℂ) ^ 2 * (φ x * ψ x)) := fun x => by
    rw [T.hamiltonian_eq hψ, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have s1 : ∀ i ∈ (univ : Finset (Fin d)), Integrable fun x => -(ℏ : ℂ) ^ 2 / (2 * T.m) *
      (partialD i (partialD i φ) x * ψ x) +
        1 / 2 * (T.m : ℂ) * T.ω i ^ 2 * (x i : ℂ) ^ 2 * (φ x * ψ x) := fun i _ => (i1 i).add (iV i)
  have s2 : ∀ i ∈ (univ : Finset (Fin d)), Integrable fun x => -(ℏ : ℂ) ^ 2 / (2 * T.m) *
      (φ x * partialD i (partialD i ψ) x) +
        1 / 2 * (T.m : ℂ) * T.ω i ^ 2 * (x i : ℂ) ^ 2 * (φ x * ψ x) := fun i _ => (i2 i).add (iV i)
  simp only [e1, e2]
  rw [integral_finsetSum _ s1, integral_finsetSum _ s2]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_add (i1 i) (iV i), integral_add (i2 i) (iV i), integral_const_mul,
    integral_const_mul, key]

/-- A twice differentiable solution of `Hψ = Eψ` is a weak solution. -/
theorem isWeakSolution_of_tise (hψ : ContDiff ℝ 2 ψ)
    (he : ∀ x, T.hamiltonian ψ x = E * ψ x) : T.IsWeakSolution E ψ := by
  intro φ hφ hc
  rw [T.integral_hamiltonian_mul (by exact_mod_cast contDiff_infty.1 hφ 2) hc hψ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [he]
  ring

private theorem partialD_add {i : Fin d} {f g : (Fin d → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) : partialD i (f + g) = partialD i f + partialD i g := by
  funext x
  simp only [partialD, Pi.add_apply]
  rw [fderiv_add (hf x) (hg x)]; rfl

private theorem partialD_smul {i : Fin d} {f : (Fin d → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (c : ℂ) : partialD i (c • f) = c • partialD i f := by
  funext x
  simp only [partialD, Pi.smul_apply]
  rw [fderiv_const_smul (hf x) c]; rfl

variable (T E) in
/-- The stationary states with energy `E`: twice differentiable, square integrable, and
`Hψ = Eψ`. -/
noncomputable def stationary : Submodule ℂ ((Fin d → ℝ) → ℂ) where
  carrier := {ψ | ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧ ∀ x, T.hamiltonian ψ x = E * ψ x}
  zero_mem' := by
    refine ⟨contDiff_const, MemLp.zero, fun x => ?_⟩
    rw [T.hamiltonian_eq (φ := 0) contDiff_const]
    have h : ∀ i, partialD i (0 : (Fin d → ℝ) → ℂ) = 0 := fun i => by
      funext y; simp [partialD]
    simp [h]
  add_mem' := by
    rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    refine ⟨f1.add g1, f2.add g2, fun x => ?_⟩
    have h1 : ∀ i, partialD i (partialD i (f + g)) =
        partialD i (partialD i f) + partialD i (partialD i g) := fun i => by
      rw [partialD_add (f1.differentiable (by simp)) (g1.differentiable (by simp)),
        partialD_add ((contDiff_partialD (m := 1) f1 (by norm_num)).differentiable (by simp))
          ((contDiff_partialD (m := 1) g1 (by norm_num)).differentiable (by simp))]
    have h := congrArg₂ (· + ·) (f3 x) (g3 x)
    simp only [T.hamiltonian_eq f1, T.hamiltonian_eq g1, ← sum_add_distrib] at h
    rw [T.hamiltonian_eq (φ := f + g) (f1.add g1), Pi.add_apply, mul_add, ← h]
    refine sum_congr rfl fun i _ => ?_
    simp only [h1, Pi.add_apply]; ring
  smul_mem' := by
    rintro c f ⟨f1, f2, f3⟩
    refine ⟨f1.const_smul c, f2.const_smul c, fun x => ?_⟩
    have h1 : ∀ i, partialD i (partialD i (c • f)) = c • partialD i (partialD i f) := fun i => by
      rw [partialD_smul (f1.differentiable (by simp)),
        partialD_smul ((contDiff_partialD (m := 1) f1 (by norm_num)).differentiable (by simp))]
    have h := congrArg (c * ·) (f3 x)
    simp only [T.hamiltonian_eq f1, mul_sum] at h
    rw [T.hamiltonian_eq (φ := c • f) (f1.const_smul c), Pi.smul_apply, smul_eq_mul, mul_left_comm, ← h]
    refine sum_congr rfl fun i _ => ?_
    simp only [h1, Pi.smul_apply, smul_eq_mul]; ring

theorem mem_stationary : ψ ∈ T.stationary E ↔
    ContDiff ℝ 2 ψ ∧ MemLp ψ 2 volume ∧ ∀ x, T.hamiltonian ψ x = E * ψ x := Iff.rfl

variable (T)

theorem contDiff_wave (n : Fin d → ℕ) : ContDiff ℝ ∞ (T.wave n) :=
  contDiff_prod fun i _ => (contDiff_eigenfunction (T.axis i) (n i)).comp (contDiff_apply ℝ (fun _ => ℝ) i)

theorem wave_mem_stationary (n : Fin d → ℕ) : T.wave n ∈ T.stationary (T.energy n) :=
  ⟨by exact_mod_cast contDiff_infty.1 (T.contDiff_wave n) 2, T.memLp_wave n, T.wave_tise n⟩

variable {T}

/-- **Every stationary state is a finite sum of product waves** of the same energy, at every
point. -/
theorem stationary_eq (h : ψ ∈ T.stationary E) :
    ψ = ∑ n ∈ T.shell E, (∫ y, T.wave n y * ψ y) • T.wave n := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := weak_solution_eq h2 (isWeakSolution_of_tise h1 h3)
  have c : Continuous fun x => ∑ n ∈ T.shell E, (∫ y, T.wave n y * ψ y) * T.wave n x :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (T.contDiff_wave n).continuous
  have h5 := (Continuous.ae_eq_iff_eq volume h1.continuous c).1 h4
  funext x
  rw [congrFun h5 x, Finset.sum_apply]
  rfl

theorem linearIndependent_wave : LinearIndependent ℂ T.wave := by
  rw [linearIndependent_iff']
  intro s c hc k hk
  have h := T.integral_wave_mul_sum c s k
  have e : ∀ x, ∑ n ∈ s, c n * T.wave n x = 0 := fun x => by
    have h1 := congrFun hc x
    rwa [Finset.sum_apply] at h1
  simp only [e, mul_zero, integral_zero, ite_eq_left hk] at h
  exact h.symm

theorem stationary_eq_span : T.stationary E =
    Submodule.span ℂ (Set.range fun n : T.shell E => T.wave n) := by
  refine le_antisymm (fun ψ hψ => ?_) (Submodule.span_le.2 ?_)
  · rw [stationary_eq hψ]
    exact Submodule.sum_mem _ fun n hn =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩)
  · rintro _ ⟨⟨n, hn⟩, rfl⟩
    have h := T.wave_mem_stationary n
    rwa [(T.mem_shell E).1 hn] at h

variable (T E)

/-- **Multiplicity**: the stationary states with energy `E` form a space whose dimension is the
number of labels `n` with `∑ (nᵢ + 1/2) ħωᵢ = E`. -/
theorem finrank_stationary :
    Module.finrank ℂ (T.stationary E) = {n | T.energy n = E}.ncard := by
  have h := finrank_span_eq_card (R := ℂ) (b := fun n : T.shell E => T.wave n)
    (linearIndependent_wave.comp _ Subtype.val_injective)
  rw [stationary_eq_span, h, Fintype.card_coe, Set.ncard_eq_toFinset_card _ (T.finite_energy_eq E)]
  rfl

/-- **`numLevels E` counts every level up to `E` with its multiplicity**: it is the sum over the
energies `e ≤ E` of the number of independent stationary states with energy `e`. -/
theorem numLevels_eq_sum_finrank :
    T.numLevels E = ∑ᶠ e ∈ Set.Iic E, Module.finrank ℂ (T.stationary e) := by
  classical
  set s := (T.finite_energy_le E).toFinset with hs
  have hmem : ∀ n, n ∈ s ↔ T.energy n ≤ E := fun n => by
    rw [hs, Set.Finite.mem_toFinset]; rfl
  have h1 : ∑ᶠ e ∈ Set.Iic E, Module.finrank ℂ (T.stationary e) =
      ∑ e ∈ s.image T.energy, Module.finrank ℂ (T.stationary e) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext e
    simp only [Set.mem_inter_iff, Set.mem_Iic, Function.mem_support, coe_image, Set.mem_image,
      mem_coe, and_congr_left_iff]
    intro he
    constructor
    · intro hE
      rw [finrank_stationary] at he
      obtain ⟨n, hn⟩ := Set.nonempty_of_ncard_ne_zero he
      have hn' : T.energy n = e := hn
      exact ⟨n, (hmem n).2 (hn'.trans_le hE), hn'⟩
    · rintro ⟨n, hn, rfl⟩
      exact (hmem n).1 hn
  rw [h1, numLevels, Set.ncard_eq_toFinset_card _ (T.finite_energy_le E),
    card_eq_sum_card_image T.energy]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨n, hn, rfl⟩ := mem_image.1 he
  rw [finrank_stationary, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [coe_filter, Set.mem_ofPred_eq, ← hs, hmem]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h.trans_le ((hmem n).1 hn), h⟩

end HarmonicTrap

end PhyslibColdAtoms
