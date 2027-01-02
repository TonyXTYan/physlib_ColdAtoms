/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.FieldFlightTime
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# A state far below all others that it is coupled to

## Overview

A finite number of states with fixed energies and couplings that don't change with the time. One state `a` lies at least `G` below all others that it is coupled to, and the couplings are at most `v < G`. Then there is a state with a sharp energy next to `a`, and the couplings only turn the phase of `a`, for as long as they act. This file also bounds how
much the energy of that state is shifted and how the shift depends on the momentum.

## Key results

* `exists_low_state` : **the state with a sharp energy next to `a`**. It differs from `a` by at most `v/(G - v)`, and its energy is shifted by at most `v²/(G - v)`.
* `exists_low_shift` : the shift as a function of the momentum, with the slope at most `w (v/(G - v))²`.
* `Lasers.Turns.stays_sharp` : **an atom that starts in `a` stays there up to `2v/(G - v)`, however long the couplings act.**

## Hypotheses

Finitely many states. The gap `G` holds for the states that `a` is coupled to over any number of steps, and nothing is said on the others. The differences of the energies change by at most `w` per momentum.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Metric Set
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix with the energies `E` and the couplings `B`. -/
def withCouplings (E : ι → ℝ) (B : Matrix ι ι ℂ) : Matrix ι ι ℂ := Matrix.diagonal (fun i => (E i : ℂ)) + B

/-- The mean energy. -/
noncomputable def meanEnergy (E : ι → ℝ) (B : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := ∑ i, E i * ‖x i‖ ^ 2 + (∑ i, conj (x i) * ∑ j, B i j * x j).re

/-- **The lowest state.** -/
lemma exists_lowest [Nonempty ι] (E : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) : ∃ (l : ℝ) (x : ι → ℂ), x ≠ 0 ∧ (∀ i, E i * x i + ∑ j, B i j * x j = l * x i) ∧ ∀ y : ι → ℂ, l * ∑ i, ‖y i‖ ^ 2 ≤ meanEnergy E B y := by
  have hH : (withCouplings E B).IsHermitian := (Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)).add hB
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι, T = (Matrix.toEuclideanLin (withCouplings E B)).toContinuousLinearMap := ⟨_, rfl⟩
  have sT : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, hT]
    exact Matrix.isSymmetric_toEuclideanLin_iff.2 hH
  have aT : ∀ (x : ι → ℂ) i, T (WithLp.toLp 2 x) i = E i * x i + ∑ j, B i j * x j := fun x i => by
    rw [hT]
    change ((withCouplings E B).mulVec x) i = _
    rw [withCouplings, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]; rfl
  have form : ∀ x : ι → ℂ, T.reApplyInnerSelf (WithLp.toLp 2 x) = meanEnergy E B x := fun x => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← inner_re_symm, PiLp.inner_apply, meanEnergy]
    simp only [aT, RCLike.inner_apply]
    rw [map_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (E i * x i + ∑ j, B i j * x j) * conj (x i) = ((E i * ‖x i‖ ^ 2 : ℝ) : ℂ) + conj (x i) * ∑ j, B i j * x j := by
      rw [add_mul, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [e]
    exact (Complex.add_re _ _).trans (by rw [Complex.ofReal_re])
  obtain ⟨x₀, m0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one) T.reApplyInnerSelf_continuous.continuousOn
  have n0 : ‖x₀‖ = 1 := by simpa using m0
  have x0 : x₀ ≠ 0 := fun h => by simp [h] at n0
  have ev := (sT.hasEigenvector_of_isMinOn x0 (by rwa [n0])).apply_eq_smul
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ⨅ x : { x : EuclideanSpace ℂ ι // x ≠ 0 }, T.rayleighQuotient x := ⟨_, rfl⟩
  rw [← hl] at ev
  have val : T.reApplyInnerSelf x₀ = l := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    change RCLike.re ⟪T x₀, x₀⟫_ℂ = l
    rw [show T x₀ = (l : ℂ) • x₀ from ev, inner_smul_left, inner_self_eq_norm_sq_to_K, n0]
    simp
  refine ⟨l, x₀.ofLp, fun h => x0 (by ext i; exact congrFun h i), fun i => ?_, fun y => ?_⟩
  · have := congrArg (fun z : EuclideanSpace ℂ ι => z i) ev
    rw [← aT]; exact this
  · rw [← form]
    have ny : ∑ i, ‖y i‖ ^ 2 = ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
    rw [ny]
    by_cases hy : (WithLp.toLp 2 y : EuclideanSpace ℂ ι) = 0
    · rw [hy]; simp [ContinuousLinearMap.reApplyInnerSelf_apply]
    · have p := norm_pos_iff.2 hy
      have h1 := hmin (a := ((‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖⁻¹ : ℝ) : ℂ) • (WithLp.toLp 2 y : EuclideanSpace ℂ ι)) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
      rw [Set.mem_ofPred_eq, val, T.reApplyInnerSelf_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
      exact h1

omit [DecidableEq ι] in
/-- Couplings whose rows add up to at most `v` are no larger than `v`. -/
lemma norm_couplings_le {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {v : ℝ} (v0 : 0 ≤ v) (row : ∀ i, ∑ j, ‖B i j‖ ≤ v) (x : ι → ℂ) : ‖(WithLp.toLp 2 fun i => ∑ j, B i j * x j : EuclideanSpace ℂ ι)‖ ≤ v * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := by
  have col : ∀ j, ∑ i, ‖B i j‖ ≤ v := fun j => by
    refine le_trans (Finset.sum_congr rfl fun i _ => ?_).le (row j)
    rw [← hB.apply i j]; exact norm_star _
  have b := (band_of_sums (c := fun i j => B i j) v0 row col).norm_le (q := fun i j => B i j) (r := 1) x (fun i j => by rw [one_mul, norm_mul]) zero_le_one
  rwa [one_mul] at b

omit [DecidableEq ι] in
/-- The mean energy of a state with the sharp energy `l`. -/
lemma meanEnergy_sharp {E : ι → ℝ} {B : Matrix ι ι ℂ} {l : ℝ} {y : ι → ℂ} (h : ∀ i, E i * y i + ∑ j, B i j * y j = l * y i) : meanEnergy E B y = l * ∑ i, ‖y i‖ ^ 2 := by
  have r : ∀ (c : ℝ) i, conj (y i) * (c * y i) = ((c * ‖y i‖ ^ 2 : ℝ) : ℂ) := fun c i => by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']; ring
  have im : (∑ i, conj (y i) * ∑ j, B i j * y j) = ((∑ i, (l * ‖y i‖ ^ 2 - E i * ‖y i‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sub, ← r, ← r, ← h i]; ring
  rw [meanEnergy, im, Complex.ofReal_re, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- What a state with an energy `l ≤ 0` has in the states that lie at `G` or higher. -/
lemma rest_small {E' : ι → ℝ} {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {v G l : ℝ} (v0 : 0 ≤ v) (hG : v ≤ G) (row : ∀ i, ∑ j, ‖B i j‖ ≤ v) (l0 : l ≤ 0) {a : ι} (Ej : ∀ j, j ≠ a → G ≤ E' j) {y : ι → ℂ} (hy : ∀ i, E' i * y i + ∑ j, B i j * y j = l * y i) :
    G * ‖(WithLp.toLp 2 (y - Pi.single a (y a)) : EuclideanSpace ℂ ι)‖ ≤ v * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ := by
  refine le_trans ?_ (norm_couplings_le hB v0 row y)
  have g0 : 0 ≤ G := v0.trans hG
  have big : ∀ j, G * ‖(y - Pi.single a (y a) : ι → ℂ) j‖ ≤ ‖∑ k, B j k * y k‖ := fun j => by
    by_cases hj : j = a
    · subst hj; rw [Pi.sub_apply, Pi.single_eq_same, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
    · have e : ∑ k, B j k * y k = ((l - E' j : ℝ) : ℂ) * y j := by push_cast; linear_combination hy j
      rw [e, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero, norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [Ej j hj])]
      linarith [Ej j hj]
  rw [norm_vec, norm_vec, ← Real.sqrt_sq g0, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (big j) 2

/-- The energies seen from the state `a`, with all states outside of `C` put at `G`. -/
noncomputable def seenFrom (E : ι → ℝ) (C : ι → Prop) (a : ι) (G : ℝ) (j : ι) : ℝ := by classical exact if C j then E j - E a else G

/-- **A state `a` that lies at least `G` below all others that it is coupled to**, over any number of steps. `C` holds those. When the couplings are at most `v`, there is a state `x` with a sharp energy that differs from `a` by at most `v/(G - v)`. Its energy is lower than that of `a` by the shift `l`. -/
theorem exists_low_state (E : ι → ℝ) {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {v G : ℝ} (v0 : 0 ≤ v) (hG : v < G) (row : ∀ i, ∑ j, ‖B i j‖ ≤ v) {a : ι} (ha : B a a = 0) {C : ι → Prop} (aC : C a) (keep : ∀ i j, B i j ≠ 0 → (C i ↔ C j))
    (gap : ∀ j, C j → j ≠ a → E a + G ≤ E j) : ∃ (l : ℝ) (x : ι → ℂ), x a = 1 ∧ (∀ i, E i * x i + ∑ j, B i j * x j = (E a + l : ℝ) * x i) ∧ ‖(WithLp.toLp 2 (x - Pi.single a 1) : EuclideanSpace ℂ ι)‖ ≤ v / (G - v) ∧ |l| ≤ v * (v / (G - v)) ∧
      (∀ j, ¬C j → x j = 0) ∧ meanEnergy (seenFrom E C a G) B x = l * ∑ i, ‖x i‖ ^ 2 ∧ ∀ y : ι → ℂ, l * ∑ i, ‖y i‖ ^ 2 ≤ meanEnergy (seenFrom E C a G) B y := by
  classical
  have : Nonempty ι := ⟨a⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = seenFrom E C a G := ⟨_, rfl⟩
  have Ea : E' a = 0 := by rw [hE', seenFrom, ite_eq_left aC, sub_self]
  have Ej : ∀ j, j ≠ a → G ≤ E' j := fun j hj => by
    rw [hE', seenFrom]; split_ifs with c
    · linarith [gap j c hj]
    · exact le_rfl
  rw [← hE']
  obtain ⟨l, x, x0, ev, low⟩ := exists_lowest E' hB
  have l0 : l ≤ 0 := by
    have h := low (Pi.single a 1)
    have e1 : ∑ i, ‖(Pi.single a 1 : ι → ℂ) i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single a (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (fun h => absurd (Finset.mem_univ a) h)]; simp
    have e2 : meanEnergy E' B (Pi.single a 1) = 0 := by
      rw [meanEnergy, Finset.sum_eq_single a (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (fun h => absurd (Finset.mem_univ a) h), Finset.sum_eq_single a (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (fun h => absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single a (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero]) (fun h => absurd (Finset.mem_univ a) h), Ea, ha]
      simp
    rw [e1, e2, mul_one] at h; exact h
  have rest := fun y hy => rest_small hB v0 hG.le row l0 Ej (y := y) hy
  have xa : x a ≠ 0 := fun h => by
    have k := rest x ev
    rw [h, Pi.single_zero, sub_zero] at k
    have p : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ := norm_pos_iff.2 fun h => x0 (by funext i; exact congrArg (fun z : EuclideanSpace ℂ ι => z i) h)
    exact absurd k (not_le.2 (mul_lt_mul_of_pos_right hG p))
  obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, y = fun i => if C i then (x a)⁻¹ * x i else 0 := ⟨_, rfl⟩
  have ya : y a = 1 := by rw [hy]; simp only [ite_eq_left aC]; exact inv_mul_cancel₀ xa
  have yo : ∀ j, ¬C j → y j = 0 := fun j hj => by rw [hy]; exact ite_eq_right hj
  have cut : ∀ i, ∑ j, B i j * y j = if C i then (x a)⁻¹ * ∑ j, B i j * x j else 0 := fun i => by
    split_ifs with c
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases b : B i j = 0
      · simp [b]
      · rw [hy]; simp only [ite_eq_left ((keep i j b).1 c)]; ring
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases b : B i j = 0
      · simp [b]
      · rw [yo j fun h => c ((keep i j b).2 h), mul_zero]
  have ev' : ∀ i, E' i * y i + ∑ j, B i j * y j = l * y i := fun i => by
    rw [cut, hy]; beta_reduce
    split_ifs
    · linear_combination (x a)⁻¹ * ev i
    · simp
  have small : ‖(WithLp.toLp 2 (y - Pi.single a 1) : EuclideanSpace ℂ ι)‖ ≤ v / (G - v) := by
    have k := rest y ev'
    rw [ya] at k
    have n1 : ‖(WithLp.toLp 2 (Pi.single a 1) : EuclideanSpace ℂ ι)‖ = 1 := by
      have := PiLp.norm_single (p := 2) (β := fun _ : ι => ℂ) a (1 : ℂ)
      rw [norm_one] at this; exact this
    have k2 : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖ ≤ ‖(WithLp.toLp 2 (y - Pi.single a 1) : EuclideanSpace ℂ ι)‖ + 1 := by
      have := norm_add_le (WithLp.toLp 2 (y - Pi.single a 1) : EuclideanSpace ℂ ι) (WithLp.toLp 2 (Pi.single a 1))
      rwa [← WithLp.toLp_add, sub_add_cancel, n1] at this
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left k2 v0
    linarith
  refine ⟨l, y, ya, fun i => ?_, small, ?_, yo, ?_, low⟩
  · by_cases c : C i
    · have k := ev' i
      have e : E' i = E i - E a := by rw [hE', seenFrom, ite_eq_left c]
      rw [e] at k; push_cast at k ⊢; linear_combination k
    · rw [yo i c, cut, ite_eq_right c]; simp
  · have k := ev' a
    rw [Ea, ya] at k
    have e : (l : ℂ) = ∑ j, B a j * (y - Pi.single a 1 : ι → ℂ) j := by
      have e1 : ∀ j, B a j * (y - Pi.single a 1 : ι → ℂ) j = B a j * y j := fun j => by
        by_cases hj : j = a
        · subst hj; rw [ha]; simp
        · rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
      rw [Finset.sum_congr rfl fun j _ => e1 j]; push_cast at k; linear_combination -k
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    have one : ∀ j, ‖(y - Pi.single a 1 : ι → ℂ) j‖ ≤ v / (G - v) := fun j => (PiLp.norm_apply_le (WithLp.toLp 2 (y - Pi.single a 1) : EuclideanSpace ℂ ι) j).trans small
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (one j) (norm_nonneg _))).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row a) (div_nonneg v0 (by linarith))
  · exact meanEnergy_sharp ev'

/-- **The shift of the energy hardly depends on the momentum.** When the energies of the other states, seen from `a`, change by at most `w`, then the shift grows by at most `w` times the part of the other states in `x`. -/
lemma shift_sub_le {E E' : ι → ℝ} {B : Matrix ι ι ℂ} {C : ι → Prop} {a : ι} {G w l l' : ℝ} (w0 : 0 ≤ w) (aC : C a) (near : ∀ j, |(E' j - E' a) - (E j - E a)| ≤ w) {x : ι → ℂ} (xa : x a = 1) (e : meanEnergy (seenFrom E C a G) B x = l * ∑ i, ‖x i‖ ^ 2)
    (low : ∀ y : ι → ℂ, l' * ∑ i, ‖y i‖ ^ 2 ≤ meanEnergy (seenFrom E' C a G) B y) : l' - l ≤ w * ‖vec (x - Pi.single a 1)‖ ^ 2 := by
  have k := low x
  have one : 1 ≤ ∑ i, ‖x i‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    simpa [xa] using this
  have d : meanEnergy (seenFrom E' C a G) B x - meanEnergy (seenFrom E C a G) B x ≤ w * ‖vec (x - Pi.single a 1)‖ ^ 2 := by
    rw [meanEnergy, meanEnergy, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, norm_vec, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul]
    by_cases hj : j = a
    · subst hj
      rw [seenFrom, seenFrom, ite_eq_left aC, ite_eq_left aC, sub_self, sub_self, sub_self, zero_mul]
      positivity
    · rw [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [seenFrom, seenFrom]
      split_ifs
      · exact (le_abs_self _).trans (near j)
      · simpa using w0
  have m : (l' - l) * ∑ i, ‖x i‖ ^ 2 ≤ w * ‖vec (x - Pi.single a 1)‖ ^ 2 := by rw [sub_mul, ← e]; linarith
  by_cases h : l' - l ≤ 0
  · exact h.trans (by positivity)
  · exact (le_mul_of_one_le_right (not_le.1 h).le one).trans m

/-- **The shift as a function of the momentum**, for all momenta in `D`: it is at most `v²/(G - v)`, and its slope is at most `w (v/(G - v))²`. -/
theorem exists_low_shift {S : Type*} [NormedAddCommGroup S] {E : ι → S → ℝ} {D : Set S} {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {v G w : ℝ} (v0 : 0 ≤ v) (w0 : 0 ≤ w) (hG : v < G) (row : ∀ i, ∑ j, ‖B i j‖ ≤ v) {a : ι} (ha : B a a = 0) {C : ι → Prop} (aC : C a)
    (keep : ∀ i j, B i j ≠ 0 → (C i ↔ C j)) (gap : ∀ κ ∈ D, ∀ j, C j → j ≠ a → E a κ + G ≤ E j κ) (kick : ∀ j κ κ', |(E j κ - E a κ) - (E j κ' - E a κ')| ≤ w * ‖κ - κ'‖) :
    ∃ s : S → ℝ, (∀ κ κ', |s κ - s κ'| ≤ w * (v / (G - v)) ^ 2 * ‖κ - κ'‖) ∧ (∀ κ, |s κ| ≤ v * (v / (G - v))) ∧
      ∀ κ ∈ D, ∃ x : ι → ℂ, x a = 1 ∧ (∀ i, E i κ * x i + ∑ j, B i j * x j = (E a κ + s κ : ℝ) * x i) ∧ ‖vec (x - Pi.single a 1)‖ ≤ v / (G - v) := by
  classical
  have hx : ∀ κ : D, _ := fun κ => exists_low_state (fun j => E j κ) hB v0 hG row ha aC keep (gap κ κ.2)
  choose l x xa ev small size _ mean low using hx
  obtain ⟨X, hX⟩ : ∃ X, X = v / (G - v) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact div_nonneg v0 (by linarith)
  rw [← hX] at small size ⊢
  have one : ∀ κ κ' : D, l κ' - l κ ≤ w * X ^ 2 * ‖(κ : S) - κ'‖ := fun κ κ' => by
    refine (shift_sub_le (w := w * ‖(κ' : S) - κ‖) (by positivity) aC (fun j => kick j κ' κ) (xa κ) (mean κ) (low κ')).trans ?_
    rw [norm_sub_rev]
    calc _ ≤ w * ‖(κ : S) - κ'‖ * X ^ 2 := by have := small κ; gcongr
      _ = _ := by ring
  obtain ⟨f, hf⟩ : ∃ f : S → ℝ, f = fun κ => if h : κ ∈ D then l ⟨κ, h⟩ else 0 := ⟨_, rfl⟩
  have fl : ∀ κ (h : κ ∈ D), f κ = l ⟨κ, h⟩ := fun κ h => by rw [hf]; exact dite_eq_left h
  have k0 : 0 ≤ w * X ^ 2 := by positivity
  have L : LipschitzOnWith ⟨w * X ^ 2, k0⟩ f D := LipschitzOnWith.of_dist_le_mul fun κ h κ' h' => by
    rw [fl κ h, fl κ' h', Real.dist_eq, dist_eq_norm, abs_le]
    have a1 := one ⟨κ, h⟩ ⟨κ', h'⟩
    have a2 := one ⟨κ', h'⟩ ⟨κ, h⟩
    rw [norm_sub_rev] at a2
    constructor
    · change -(w * X ^ 2 * _) ≤ _; linarith
    · exact a2
  obtain ⟨g, gL, gf⟩ := L.extend_real
  have b0 : 0 ≤ v * X := by positivity
  refine ⟨fun κ => max (-(v * X)) (min (v * X) (g κ)), fun κ κ' => ?_, fun κ => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun κ h => ⟨x ⟨κ, h⟩, xa _, ?_, small _⟩⟩
  · have := gL.dist_le_mul κ κ'
    rw [Real.dist_eq, dist_eq_norm] at this
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp only [sub_self, abs_zero]; positivity) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp only [sub_self, abs_zero]; positivity) this)))
  · have b := abs_le.1 (size ⟨κ, h⟩)
    have e : max (-(v * X)) (min (v * X) (g κ)) = l ⟨κ, h⟩ := by rw [← gf h, fl κ h, min_eq_right b.2, max_eq_right b.1]
    beta_reduce
    rw [e]
    exact ev ⟨κ, h⟩

/-! ## B. Its motion -/

section Motion

variable {S : Type*} [MeasurableSpace S] {L : Lasers ι S} {u : S → S}

/-- **A state with a sharp energy only turns its phase.** When the couplings stay the same from `σ₀` to `σ₁`, an atom that starts in the state `a` stays there up to twice the distance of `a` from the state `x`. Its phase shows the shift `l` of the energy. -/
theorem Lasers.Turns.stays_sharp (hH : L.Hermitian) {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u σ₀ σ₁ W) (W0 : ∀ κ, W σ₀ κ = 1) {κ : S} {B : Matrix ι ι ℂ} (hB : ∀ s ∈ Ico σ₀ σ₁, ∀ i k, L.strength i k s * L.profile i k (u κ) = B i k)
    {a : ι} {l : ℝ} {x : ι → ℂ} (xa : x a = 1) (sharp : ∀ i, L.energy i κ * x i + ∑ j, B i j * x j = (L.energy a κ + l : ℝ) * x i) :
    ‖vec fun i => W σ₁ κ i a - ph (-((σ₁ - σ₀) * l)) * (Pi.single a 1 : ι → ℂ) i‖ ≤ 2 * ‖vec (x - Pi.single a 1)‖ := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ι → ℝ, θ = fun s i => s * (L.energy i κ - L.energy a κ) - (s - σ₀) * l := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ → EuclideanSpace ℂ ι, z = fun s => vec fun i => ph (θ s i) * x i := ⟨_, rfl⟩
  have dz : ∀ s ∈ Ico σ₀ σ₁, HasDerivAt z (L.turnRate u s κ (z s)) s := fun s hs => by
    have d : HasDerivAt (fun s => fun i => ph (θ s i) * x i) (fun i => -Complex.I * ∑ k, L.rate u s κ i k * (ph (θ s k) * x k)) s := by
      refine hasDerivAt_pi.2 fun i => ?_
      have d0 : HasDerivAt (fun s => θ s i) (L.energy i κ - L.energy a κ - l) s := by
        rw [hθ]
        have := ((hasDerivAt_id s).mul_const (L.energy i κ - L.energy a κ)).sub (((hasDerivAt_id s).sub_const σ₀).mul_const l)
        refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        simp
      have d1 : HasDerivAt (fun s => ph (θ s i)) (ph (θ s i) * (Complex.I * (L.energy i κ - L.energy a κ - l : ℝ))) s := by
        refine ((d0.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
        rw [ph]; ring
      refine (d1.mul_const (x i)).congr_deriv ?_
      have e : ∑ k, L.rate u s κ i k * (ph (θ s k) * x k) = ph (θ s i) * ∑ k, B i k * x k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have r0 : L.rate u s κ i k = B i k * ph (s * (L.energy i κ - L.energy k κ)) := by
          rw [← hB s hs i k, Lasers.rate]; ring
        rw [r0]
        have p : ph (θ s i) = ph (s * (L.energy i κ - L.energy k κ)) * ph (θ s k) := by rw [← ph_add, hθ]; congr 1; ring
        rw [p]; ring
      have k := sharp i
      push_cast at k ⊢
      rw [e]
      linear_combination (Complex.I * ph (θ s i)) * k
    rw [hz]
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℂ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s d)
  have cz : ContinuousOn z (Icc σ₀ σ₁) := by
    rw [hz]
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    rw [hθ]
    exact Continuous.continuousOn (by unfold ph; fun_prop)
  have d : ∀ r ∈ Ico σ₀ σ₁, HasDerivWithinAt (fun s => Lasers.amplitudes W κ a s - z s) (L.turnRate u r κ (Lasers.amplitudes W κ a r - z r) + 0) (Ici r) r := fun r hr => by
    rw [add_zero, turnRate_sub]
    exact (h.hasDeriv_amplitudes κ a hr).sub (dz r hr).hasDerivWithinAt
  have k := norm_le_of_turn_add (f := fun s => Lasers.amplitudes W κ a s - z s) (p := fun s => L.turnRate u s κ (Lasers.amplitudes W κ a s - z s)) (e := fun _ => 0) (c := 0) hs ((h.continuousOn_amplitudes κ a).sub cz) le_rfl d (fun r _ => Lasers.re_inner_turnRate hH u r κ _) fun _ _ => by simp
  rw [mul_zero, add_zero] at k
  have size : ∀ (s : ℝ) (c : ℂ), c = ph (-((s - σ₀) * l)) → ‖vec fun i => c * (Pi.single a 1 : ι → ℂ) i - z s i‖ = ‖vec (x - Pi.single a 1)‖ := fun s c hc => by
    rw [norm_vec, norm_vec]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hz]
    change ‖c * (Pi.single a 1 : ι → ℂ) i - ph (θ s i) * x i‖ = ‖x i - (Pi.single a 1 : ι → ℂ) i‖
    by_cases hi : i = a
    · subst hi
      rw [Pi.single_eq_same, xa, hc, hθ]; simp
    · rw [Pi.single_eq_of_ne hi, mul_zero, zero_sub, sub_zero, norm_neg, norm_mul, norm_ph, one_mul]
  have e0 : Lasers.amplitudes W κ a σ₀ - z σ₀ = vec fun i => 1 * (Pi.single a 1 : ι → ℂ) i - z σ₀ i := by
    ext i
    change W σ₀ κ i a - z σ₀ i = 1 * (Pi.single a 1 : ι → ℂ) i - z σ₀ i
    rw [W0, Matrix.one_apply, Pi.single_apply, one_mul]
  rw [e0, size σ₀ 1 (by simp)] at k
  have e1 : (vec fun i => W σ₁ κ i a - ph (-((σ₁ - σ₀) * l)) * (Pi.single a 1 : ι → ℂ) i) = (Lasers.amplitudes W κ a σ₁ - z σ₁) - vec fun i => ph (-((σ₁ - σ₀) * l)) * (Pi.single a 1 : ι → ℂ) i - z σ₁ i := by
    ext i
    change W σ₁ κ i a - _ = W σ₁ κ i a - z σ₁ i - (ph (-((σ₁ - σ₀) * l)) * (Pi.single a 1 : ι → ℂ) i - z σ₁ i)
    ring
  rw [e1]
  refine (norm_sub_le _ _).trans ?_
  rw [size σ₁ _ rfl]
  linarith

end Motion

end PhyslibColdAtoms.Scattering
