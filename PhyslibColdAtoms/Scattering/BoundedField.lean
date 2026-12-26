/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.LevelLasers

/-!
# Bounds for many quantum fields at once

## Overview

The number of the light that is good enough, or of the flight that is long enough, should not depend on every detail of the light. This file collects what the proofs need: one number `q` that bounds the momenta of the photons, their distance from the resonance and the rate of the emission. The energies of the atom and its couplings
then have bounds that hold for all such light at once.

## Key results

* `FieldModes.Within` : the light is within `q`. `FieldModes.exists_within` : each light has such a number.
* `FieldModes.Within.emit_le` : the coupling to the modes between any two states of the photons is at most `q √(N + 1)`.
* `FieldModes.exists_energy_le`, `FieldModes.exists_kick_le` : **one bound for the energies of all light within `q`**, and one for how fast they differ with the momentum of the atom.

## Hypotheses

A finite number of modes, and at most `N` photons in each. `q` compares numbers with different units, so it has a meaning only once units are chosen.
-/

namespace PhyslibColdAtoms.Scattering

open Set Filter Metric
open scoped Topology InnerProductSpace ComplexConjugate

namespace FieldModes

variable {K : Type} [Fintype K]

/-- **One number `q` bounds the light**: the momentum of a photon of the first beam, those of the photons of all modes, how far their frequencies are from the resonance, and the rate of the emission. -/
structure Within (M : FieldModes K) (photon : Space3) (q : ℝ) : Prop where
  photon_le : ‖photon‖ ≤ q
  momentum_le : ∀ k, ‖M.momentum k‖ ≤ q
  offset_le : ∀ k, |M.offset k| ≤ q
  rate_le : M.rate ≤ q

/-- Every light with finitely many modes has such a number. -/
lemma exists_within (M : FieldModes K) (photon : Space3) : ∃ q, M.Within photon q := by
  obtain ⟨a, ha⟩ := Finite.exists_le fun k => ‖M.momentum k‖
  obtain ⟨b, hb⟩ := Finite.exists_le fun k => |M.offset k|
  exact ⟨max (max ‖photon‖ a) (max b M.rate), (le_max_left _ _).trans (le_max_left _ _), fun k => (ha k).trans ((le_max_right _ _).trans (le_max_left _ _)), fun k => (hb k).trans ((le_max_left _ _).trans (le_max_right _ _)), (le_max_right _ _).trans (le_max_right _ _)⟩

variable {M : FieldModes K} {photon : Space3} {q : ℝ}

lemma Within.nonneg (h : M.Within photon q) : 0 ≤ q := (norm_nonneg _).trans h.photon_le

lemma Within.mono (h : M.Within photon q) {q' : ℝ} (hq : q ≤ q') : M.Within photon q' :=
  ⟨h.photon_le.trans hq, fun k => (h.momentum_le k).trans hq, fun k => (h.offset_le k).trans hq, h.rate_le.trans hq⟩

variable [DecidableEq K] {N : ℕ}

/-- **The rate into any state of the photons.** -/
lemma Within.emit_le (h : M.Within photon q) (n n' : Photons K N) : ‖M.emit n n'‖ ≤ q * √(N + 1) := by
  have q0 := h.nonneg
  by_cases c : ∃ k, Added k n n'
  · obtain ⟨k, hk⟩ := c
    have o : ∀ j, j ≠ k → ¬Added j n n' := fun j hj h' => hj (h'.unique_mode hk)
    rw [emit, Finset.sum_eq_single k (fun j _ hj => ite_eq_right (o j hj)) (fun h => absurd (Finset.mem_univ k) h), ite_eq_left hk, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul ((Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2 (Finset.single_le_sum (f := fun k => ‖M.g k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)) |>.trans h.rate_le) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) q0
    have : (n' k : ℕ) ≤ N := Nat.lt_succ_iff.1 (n' k).2
    have : ((n' k : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    linarith
  · rw [emit, Finset.sum_eq_zero fun k _ => ite_eq_right fun h => c ⟨k, h⟩, norm_zero]; positivity

omit [DecidableEq K] in
/-- **The energies of all light within `q`** have one bound, for the momenta in a ball. The frequency of the light is taken out. -/
lemma exists_energy_le (A : FlyingAtom) (D R q : ℝ) {ι : Type*} [Finite ι] (L : ι → Level K N) :
    ∃ k₀, ∀ (M : FieldModes K) (photon : Space3), M.Within photon q → ∀ i κ, ‖κ‖ ≤ R → |M.levelEnergy A photon D 0 (L i) κ| ≤ k₀ := by
  have one : ∀ i, ∃ k : ℝ, ∀ y ∈ closedBall (0 : Space3 × Space3 × (K → Space3) × (K → ℝ)) (max R q), |levelEnergy ⟨y.2.2.1, y.2.2.2, 0⟩ A y.2.1 D 0 (L i) y.1| ≤ k := fun i => by
    have co : Continuous fun y : Space3 × Space3 × (K → Space3) × (K → ℝ) => levelEnergy ⟨y.2.2.1, y.2.2.2, 0⟩ A y.2.1 D 0 (L i) y.1 := by
      unfold levelEnergy recoiled photonEnergy
      by_cases c : (L i).up = true
      · simp only [c, ite_true]; fun_prop
      · simp only [Bool.not_eq_true] at c
        simp only [c, Bool.false_eq_true, ite_false]; fun_prop
    exact (isCompact_closedBall _ _).exists_bound_of_continuousOn co.continuousOn
  choose k hk using one
  obtain ⟨k₀, hk₀⟩ := Finite.exists_le k
  refine ⟨k₀, fun M photon h i κ hκ => (hk i (κ, photon, M.momentum, M.offset) ?_).trans (hk₀ i)⟩
  have q0 := h.nonneg.trans (le_max_right R q)
  rw [mem_closedBall_zero_iff]
  exact max_le (hκ.trans (le_max_left _ _)) (max_le (h.photon_le.trans (le_max_right _ _)) (max_le ((pi_norm_le_iff_of_nonneg q0).2 fun k => (h.momentum_le k).trans (le_max_right _ _)) ((pi_norm_le_iff_of_nonneg q0).2 fun k => (h.offset_le k).trans (le_max_right _ _))))

omit [DecidableEq K] in
/-- **And their energies differ by slopes with one bound.** -/
lemma exists_kick_le (A : FlyingAtom) (D q : ℝ) {ι : Type*} [Finite ι] (L : ι → Level K N) :
    ∃ s, 0 ≤ s ∧ ∀ (M : FieldModes K) (photon : Space3), M.Within photon q → ∀ i j κ κ', |(M.levelEnergy A photon D 0 (L i) κ - M.levelEnergy A photon D 0 (L j) κ) - (M.levelEnergy A photon D 0 (L i) κ' - M.levelEnergy A photon D 0 (L j) κ')| ≤ 2 * A.c * s * ‖κ - κ'‖ := by
  obtain ⟨k₀, hk₀⟩ := exists_energy_le A D 1 q L
  have c0 := A.c_pos
  refine ⟨4 * |k₀| / (2 * A.c), by positivity, fun M photon h i j κ κ' => ?_⟩
  obtain ⟨b, d, e⟩ := M.kinetic₁_levelEnergy (A := A) (photon := photon) (D := D) (ω := 0) (L i)
  obtain ⟨b', d', e'⟩ := M.kinetic₁_levelEnergy (A := A) (photon := photon) (D := D) (ω := 0) (L j)
  have e1 : ∀ κ κ' : Space3, (M.levelEnergy A photon D 0 (L i) κ - M.levelEnergy A photon D 0 (L j) κ) - (M.levelEnergy A photon D 0 (L i) κ' - M.levelEnergy A photon D 0 (L j) κ') = ⟪b - b', κ - κ'⟫_ℝ := fun κ κ' => by
    simp only [e, e', inner_sub_left, inner_sub_right]; ring
  rw [mul_div_cancel₀ _ (by positivity : 2 * A.c ≠ 0)]
  by_cases h0 : κ - κ' = 0
  · rw [e1, h0]; simp
  · have p := norm_pos_iff.2 h0
    have u : ‖(‖κ - κ'‖⁻¹ : ℝ) • (κ - κ')‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']
    have z : ‖(0 : Space3)‖ ≤ 1 := by simp
    have h1 : |⟪b - b', (‖κ - κ'‖⁻¹ : ℝ) • (κ - κ')⟫_ℝ| ≤ 4 * |k₀| := by
      have := e1 ((‖κ - κ'‖⁻¹ : ℝ) • (κ - κ')) 0
      rw [sub_zero] at this
      rw [← this]
      have a1 := (hk₀ M photon h i _ u).trans (le_abs_self k₀)
      have a2 := (hk₀ M photon h j _ u).trans (le_abs_self k₀)
      have a3 := (hk₀ M photon h i _ z).trans (le_abs_self k₀)
      have a4 := (hk₀ M photon h j _ z).trans (le_abs_self k₀)
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
    rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀ p] at h1
    rw [e1]; linarith

end FieldModes

end PhyslibColdAtoms.Scattering
