/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.Elimination

/-!
# Couplings between states with very different energies do little

## Overview

A light wave `cos(ωs)` has a part that turns with the atom and a part that turns against it, at about `2ω`. In the frame of the first part the second one couples states whose energies are `2ω` apart. This file bounds what such a coupling does, whatever
else goes on: a part of the order `b/G` of the amplitude at the ends, and of the order `b²/G` per time in between, for couplings `b` over an energy gap `G`.

## Key results

* `sway` : the small fast motion that the couplings add.
* `far_couplings` : **the amplitudes with and without these couplings differ by at most `farOff`**.

## Hypotheses

A finite number of states, and bounded couplings that change in time with a bounded slope.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- **How much couplings `b` over a gap `G` do in the time `T`**, as a part of the amplitude. `b'` bounds the slope of the couplings, and `a` how fast everything else changes the state. -/
noncomputable def farOff (a b b' G T : ℝ) : ℝ := (2 * b + T * ((2 * a + b) * b + b')) / G

lemma farOff_nonneg {a b b' G T : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (b0' : 0 ≤ b') (hG : 0 < G) (T0 : 0 ≤ T) : 0 ≤ farOff a b b' G T := by unfold farOff; positivity

/-- The couplings with the free phases of the states. -/
noncomputable def phased (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (i j : ι) : ℂ := c i j * ph (s * (E i - E j))

/-- **The small fast motion** that couplings between states with different energies add to the amplitudes `y`. -/
noncomputable def sway (E : ι → ℝ) (c : ι → ι → ℂ) (s : ℝ) (y : ι → ℂ) (i : ι) : ℂ := -∑ j, c i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) * y j

lemma norm_sway_le {E : ι → ℝ} {c : ι → ι → ℂ} {b G : ℝ} (h : Band c b) (hG : 0 < G) (gap : ∀ i j, c i j ≠ 0 → G ≤ |E i - E j|) (s : ℝ) (y : ι → ℂ) : ‖vec (sway E c s y)‖ ≤ b / G * ‖vec y‖ := by
  have k := h.norm_le (q := fun i j => c i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j))) (r := G⁻¹) y (fun i j => by
    by_cases h0 : c i j = 0
    · simp [h0]
    · have g := gap i j h0
      rw [norm_mul, norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      have : |E i - E j|⁻¹ ≤ G⁻¹ := inv_anti₀ hG g
      calc _ = |E i - E j|⁻¹ * (‖c i j‖ * ‖y j‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
  have e : vec (sway E c s y) = -vec fun i => ∑ j, c i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) * y j := by ext i; simp [sway]
  rw [e, norm_neg]
  exact k.trans_eq (by ring)

/-- The slope of this motion in time: the couplings themselves, and a small rest. -/
lemma hasDerivWithinAt_sway {E : ι → ℝ} {c c' : ℝ → ι → ι → ℂ} {y : ℝ → ι → ℂ} {y' : ι → ℂ} {s : ℝ} (dc : ∀ i j, HasDerivAt (fun s => c s i j) (c' s i j) s) (gap : ∀ i j, c s i j ≠ 0 → E i ≠ E j)
    (dy : HasDerivWithinAt y y' (Ici s) s) :
    HasDerivWithinAt (fun s => sway E (c s) s (y s)) (through (phased E (c s) s) (y s) + (sway E (c' s) s (y s) + sway E (c s) s y')) (Ici s) s := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have dp : ∀ j, HasDerivAt (fun s : ℝ => ph (s * (E i - E j))) (ph (s * (E i - E j)) * (Complex.I * (E i - E j : ℝ))) s := fun j => by
    have h := ((((hasDerivAt_id s).mul_const (E i - E j)).ofReal_comp.mul_const Complex.I)).cexp
    simp only [id, one_mul] at h
    refine h.congr_deriv ?_
    rw [ph]; ring
  have one : ∀ j, HasDerivWithinAt (fun s => c s i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) * y s j)
      ((c' s i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) + c s i j * ((E i - E j)⁻¹ : ℝ) * (ph (s * (E i - E j)) * (Complex.I * (E i - E j : ℝ)))) * y s j + c s i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) * y' j) (Ici s) s := fun j =>
    (((dc i j).mul_const _).mul (dp j)).hasDerivWithinAt.mul (hasDerivWithinAt_pi.1 dy j)
  refine (HasDerivWithinAt.fun_sum fun j _ => one j).neg.congr_deriv ?_
  simp only [Pi.add_apply, through, sway, phased]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : c s i j * ((E i - E j)⁻¹ : ℝ) * (E i - E j : ℝ) = c s i j := by
    by_cases h0 : c s i j = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.2 (gap i j h0)), Complex.ofReal_one, mul_one]
  linear_combination (-Complex.I * ph (s * (E i - E j)) * y s j) * e

/-- **Couplings between states with very different energies do little.** `g` solves an equation of motion with the couplings `K`, and `f` the one with the further couplings `c` between states whose energies differ by at least `G`. Both start alike. Then they stay
together up to `farOff`. -/
theorem far_couplings {E : ι → ℝ} {c c' : ℝ → ι → ι → ℂ} {K : ℝ → ι → ι → ℂ} {a b b' G s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) (hG : 0 < G) (b0 : 0 ≤ b) (b0' : 0 ≤ b') (a0 : 0 ≤ a) (dc : ∀ s i j, HasDerivAt (fun s => c s i j) (c' s i j) s)
    (band : ∀ s ∈ Icc s₀ s₁, Band (c s) b) (band' : ∀ s ∈ Icc s₀ s₁, Band (c' s) b') (gap : ∀ s i j, c s i j ≠ 0 → G ≤ |E i - E j|) (gap' : ∀ s i j, c' s i j ≠ 0 → G ≤ |E i - E j|) (sc : ∀ s i j, conj (c s i j) = c s j i)
    (sK : ∀ s i j, conj (K s i j) = K s j i) (hK : ∀ s ∈ Ico s₀ s₁, ∀ x, ‖vec (through (K s) x)‖ ≤ a * ‖vec x‖) {f g : ℝ → ι → ℂ} (cf : ContinuousOn f (Icc s₀ s₁)) (cg : ContinuousOn g (Icc s₀ s₁))
    (df : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt f (through (K s) (f s) + through (phased E (c s) s) (f s)) (Ici s) s) (dg : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt g (through (K s) (g s)) (Ici s) s)
    (start : f s₀ = g s₀) (small : ∀ s ∈ Icc s₀ s₁, ‖vec (g s)‖ ≤ 1) : ‖vec (f s₁) - vec (g s₁)‖ ≤ farOff a b b' G (s₁ - s₀) := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ι → ℂ, z = fun s => sway E (c s) s (g s) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ι → ℂ, d = fun s => f s - (g s + z s) := ⟨_, rfl⟩
  have ne : ∀ s i j, c s i j ≠ 0 → E i ≠ E j := fun s i j h h' => by have := gap s i j h; rw [h', sub_self, abs_zero] at this; linarith
  have bG : 0 ≤ b / G := by positivity
  have zs : ∀ s ∈ Icc s₀ s₁, ‖vec (z s)‖ ≤ b / G := fun s h => by
    rw [hz]
    exact (norm_sway_le (band s h) hG (gap s) s _).trans (mul_le_of_le_one_right bG (small s h))
  have cz : ContinuousOn z (Icc s₀ s₁) := by
    rw [hz]
    refine continuousOn_pi.2 fun i => (ContinuousOn.fun_neg (f := fun s => ∑ j, c s i j * ((E i - E j)⁻¹ : ℝ) * ph (s * (E i - E j)) * g s j) (continuousOn_finsetSum _ fun j _ => ?_))
    have c1 : Continuous fun s => c s i j := continuous_iff_continuousAt.2 fun s => (dc s i j).continuousAt
    have c2 : Continuous fun s : ℝ => ph (s * (E i - E j)) := by unfold ph; fun_prop
    exact ((c1.mul continuous_const).mul c2).continuousOn.mul (continuousOn_pi.1 cg j)
  have sum : ∀ s, through (fun i j => K s i j + phased E (c s) s i j) = fun x => through (K s) x + through (phased E (c s) s) x := fun s => by
    funext x i
    simp only [through, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  have hP : ∀ s ∈ Icc s₀ s₁, ∀ x, ‖vec (through (phased E (c s) s) x)‖ ≤ b * ‖vec x‖ := fun s h x => by
    have k := (band s h).norm_le (q := fun i j => phased E (c s) s i j) (r := 1) x (fun i j => by rw [one_mul, norm_mul, phased, norm_mul, norm_ph, mul_one]) zero_le_one
    have e : vec (through (phased E (c s) s) x) = (-Complex.I) • vec fun i => ∑ j, phased E (c s) s i j * x j := by ext i; simp [through]
    rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact k.trans_eq (by ring)
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ι → ℂ, r = fun s => through (K s) (z s) + through (phased E (c s) s) (z s) - (sway E (c' s) s (g s) + sway E (c s) s (through (K s) (g s))) := ⟨_, rfl⟩
  have dd : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt d (through (fun i j => K s i j + phased E (c s) s i j) (d s) + r s) (Ici s) s := fun s h => by
    have k := (df s h).sub ((dg s h).add (hasDerivWithinAt_sway (E := E) (c := c) (c' := c') (dc s) (ne s) (dg s h)))
    rw [hd, hz]
    refine k.congr_deriv ?_
    rw [sum, hr, hz]
    simp only [through_sub, through_add]
    abel
  have toL : ∀ {F : ℝ → ι → ℂ} {F' : ι → ℂ} {s : ℝ}, HasDerivWithinAt F F' (Ici s) s → HasDerivWithinAt (fun s => vec (F s)) (vec F') (Ici s) s := fun h =>
    ((PiLp.continuousLinearEquiv 2 ℂ fun _ : ι => ℂ).symm : (ι → ℂ) →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivWithinAt _ h
  have rs : ∀ s ∈ Ico s₀ s₁, ‖vec (r s)‖ ≤ ((2 * a + b) * b + b') / G := fun s h => by
    have h' := Ico_subset_Icc_self h
    have n1 := hK s h (z s)
    have n2 := hP s h' (z s)
    have n3 := norm_sway_le (E := E) (band' s h') hG (gap' s) s (g s)
    have n4 := norm_sway_le (E := E) (band s h') hG (gap s) s (through (K s) (g s))
    have n5 := hK s h (g s)
    have g1 := small s h'
    have z1 := zs s h'
    have e : vec (r s) = vec (through (K s) (z s)) + vec (through (phased E (c s) s) (z s)) - (vec (sway E (c' s) s (g s)) + vec (sway E (c s) s (through (K s) (g s)))) := by rw [hr]; ext i; simp
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    have m1 : a * ‖vec (z s)‖ ≤ a * (b / G) := mul_le_mul_of_nonneg_left z1 a0
    have m2 : b * ‖vec (z s)‖ ≤ b * (b / G) := mul_le_mul_of_nonneg_left z1 b0
    have m3 : b' / G * ‖vec (g s)‖ ≤ b' / G := mul_le_of_le_one_right (by positivity) g1
    have m4 : b / G * ‖vec (through (K s) (g s))‖ ≤ b / G * a := mul_le_mul_of_nonneg_left (n5.trans (mul_le_of_le_one_right a0 g1)) bG
    have e2 : ((2 * a + b) * b + b') / G = a * (b / G) + b * (b / G) + (b' / G + b / G * a) := by ring
    rw [e2]; linarith
  have k := norm_le_of_turn_add (f := fun s => vec (d s)) (p := fun s => vec (through (fun i j => K s i j + phased E (c s) s i j) (d s))) (e := fun s => vec (r s)) (c := ((2 * a + b) * b + b') / G) hs
    ((PiLp.continuous_toLp 2 _).comp_continuousOn (by rw [hd]; exact cf.sub (cg.add cz))) (by positivity) (fun s h => toL (dd s h)) (fun s _ => re_inner_hermitian (fun i j => by
      rw [map_add, sK, phased, phased, map_mul, sc, conj_ph]; congr 3; ring) (vec (d s))) rs
  have d0 : ‖vec (d s₀)‖ ≤ b / G := by
    have : d s₀ = -z s₀ := by rw [hd]; simp only [start]; abel
    rw [this, show vec (-z s₀) = -vec (z s₀) from rfl, norm_neg]; exact zs s₀ ⟨le_rfl, hs⟩
  have e : vec (f s₁) - vec (g s₁) = vec (d s₁) + vec (z s₁) := by
    rw [hd]; ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, Pi.sub_apply, Pi.add_apply]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have z1 := zs s₁ ⟨hs, le_rfl⟩
  have e2 : farOff a b b' G (s₁ - s₀) = b / G + (s₁ - s₀) * (((2 * a + b) * b + b') / G) + b / G := by unfold farOff; ring
  rw [e2]; linarith

end PhyslibColdAtoms.Scattering
