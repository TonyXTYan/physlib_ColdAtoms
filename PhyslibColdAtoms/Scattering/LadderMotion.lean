/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairMotion

/-!
# Lasers keep the number of atoms, and a small push does little

## Overview

Real laser beams only move atoms from one momentum state to another. So two solutions of the equation of motion with nearly the same push stay close to each other, by the time integral of the
difference of the pushes, however many states there are. `LadderPair` uses this for the momentum states that a pulse shouldn't reach.

## Key results

* `Lasers.Hermitian` : the way from `i` to `j` is the way back run backwards.
* `re_inner_push` : such lasers make no atoms and lose none.
* `sizeOf₂_le` : **a small extra push moves few atoms**, for any number of states.
* `Lasers.Moves.sizeOf₂_le` : the number of atoms in all states together doesn't grow.

## Hypotheses

Those of `Lasers.Regular`, for finitely many states.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-! ## A. Lasers that only move atoms -/

/-- The square root of the number of atoms in all states together. -/
noncomputable def sizeOf₂ (a : ι → Packet S) : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)

/-- **Real lasers**: the way from `i` to `j` is the way from `j` to `i` run backwards. -/
def Lasers.Hermitian (L : Lasers ι S) : Prop := ∀ i j s v, conj (L.strength i j s * L.profile i j v) = L.strength j i s * L.profile j i v

omit [Fintype ι] in
lemma inner_term (L : Lasers ι S) {A B : ℝ} (hL : L.Regular A B) (i j : ι) (T s : ℝ) (f f' : Packet S) :
    ⟪f, L.strength i j s • mult (fun κ => ph (s * L.energy i κ)) (atPlace (L.profile i j) T (mult (fun κ => ph (-(s * L.energy j κ))) f'))⟫_ℂ =
      ∫ y, (L.strength i j s * L.profile i j ((2 * Real.pi / T) • y)) *
        (conj (inSpace (mult (fun κ => ph (-(s * L.energy i κ))) f) y) * inSpace (mult (fun κ => ph (-(s * L.energy j κ))) f') y) := by
  have m : ∀ i, Measurable fun κ => s * L.energy i κ := fun i => (hL.energy i).measurable.const_mul s
  have t : Tame fun κ => ph (-(s * L.energy i κ)) := tame_ph_neg (m i)
  have e : (fun κ => ph (s * L.energy i κ)) = fun κ => conj (ph (-(s * L.energy i κ))) := funext fun κ => by rw [conj_ph, neg_neg]
  rw [inner_smul_right, e, ← inner_mult_left t, inner_atPlace ⟨(hL.profile i j).measurable, B, hL.profile_le i j⟩, ← integral_const_mul]
  simp only [mul_assoc]

/-- **Such lasers neither make nor destroy atoms.** -/
lemma re_inner_push (L : Lasers ι S) {A B : ℝ} (hL : L.Regular A B) (hH : L.Hermitian) (T s : ℝ) (a : ι → Packet S) : (∑ i, ⟪a i, L.push T s a i⟫_ℂ).re = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ι → ι → ℂ, m = fun i j => ⟪a i, L.strength i j s • mult (fun κ => ph (s * L.energy i κ)) (atPlace (L.profile i j) T (mult (fun κ => ph (-(s * L.energy j κ))) (a j)))⟫_ℂ :=
    ⟨_, rfl⟩
  have sym : ∀ i j, conj (m i j) = m j i := fun i j => by
    rw [hm]
    simp only [inner_term L hL]
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [map_mul, hH i j, map_mul, Complex.conj_conj]
    ring
  have e : ∑ i, ⟪a i, L.push T s a i⟫_ℂ = -Complex.I * ∑ i, ∑ j, m i j := by
    simp only [Lasers.push, inner_smul_right, inner_sum, hm, Finset.mul_sum]
  have r : conj (∑ i, ∑ j, m i j) = ∑ i, ∑ j, m i j := by
    simp only [map_sum, sym]
    exact Finset.sum_comm
  have im : (∑ i, ∑ j, m i j).im = 0 := Complex.conj_eq_iff_im.1 r
  rw [e]
  simp [im]

/-! ## B. A second push -/

/-- **How far a second push takes the atoms.** `d` solves the equation of motion with a further term `e`, which is at most `H'` in size, in the mean square. Then `d` grows by at most the change of `H`. -/
theorem sizeOf₂_le {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hH : L.Hermitian) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {d e : ℝ → ι → Packet S} (cd : ContinuousOn d (Icc s₀ s₁))
    (dd : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt d (L.push T s (d s) + e s) (Ici s) s) {H H' : ℝ → ℝ} (cH : ContinuousOn H (Icc s₀ s₁))
    (dH : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt H (H' s) (Ici s) s) (he : ∀ s ∈ Ico s₀ s₁, sizeOf₂ (e s) ≤ H' s) :
    sizeOf₂ (d s₁) ≤ sizeOf₂ (d s₀) + (H s₁ - H s₀) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun s => ∑ i, ‖d s i‖ ^ 2 := ⟨_, rfl⟩
  have N0 : ∀ s, 0 ≤ N s := fun s => by rw [hN]; positivity
  have ci : ∀ i, ContinuousOn (fun s => d s i) (Icc s₀ s₁) := fun i => continuousOn_pi.1 cd i
  have cN : ContinuousOn N (Icc s₀ s₁) := by rw [hN]; exact continuousOn_finsetSum _ fun i _ => (ci i).norm.pow 2
  have dN : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt N (2 * (∑ i, ⟪d s i, e s i⟫_ℂ).re) (Ici s) s := fun s hs => by
    have one : ∀ i, HasDerivWithinAt (fun s => ‖d s i‖ ^ 2) (2 * (⟪d s i, L.push T s (d s) i + e s i⟫_ℂ).re) (Ici s) s := fun i => by
      have h1 := (hasDerivWithinAt_pi.1 (dd s hs)) i
      have h2 := (h1.inner ℂ h1)
      have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s h2)
      have ef : (Complex.reCLM ∘ fun s => ⟪d s i, d s i⟫_ℂ) = fun s => ‖d s i‖ ^ 2 := funext fun s => by
        simp only [Function.comp, Complex.reCLM_apply]
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [ef] at h3
      refine h3.congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.add_re, Pi.add_apply]
      rw [← inner_conj_symm (L.push T s (d s) i + e s i), Complex.conj_re]; ring
    have h4 := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => one i
    rw [hN]
    refine h4.congr_deriv ?_
    have h5 := re_inner_push L hL hH T s (d s)
    rw [← Finset.mul_sum, Complex.re_sum]
    simp only [inner_add_right, Complex.add_re, Finset.sum_add_distrib]
    rw [Complex.re_sum] at h5
    rw [h5, zero_add]
  -- a smooth square root
  have key : ∀ θ > (0 : ℝ), Real.sqrt (N s₁ + θ ^ 2) ≤ Real.sqrt (N s₀ + θ ^ 2) + (H s₁ - H s₀) := fun θ hθ => by
    have p : ∀ s, 0 < N s + θ ^ 2 := fun s => by have := N0 s; positivity
    have g := image_le_of_deriv_right_le_deriv_boundary (f := fun s => Real.sqrt (N s + θ ^ 2)) (a := s₀) (b := s₁)
      (f' := fun s => 2 * (∑ i, ⟪d s i, e s i⟫_ℂ).re / (2 * Real.sqrt (N s + θ ^ 2))) (B := fun s => Real.sqrt (N s₀ + θ ^ 2) + (H s - H s₀)) (B' := H')
      ((cN.add continuousOn_const).sqrt) (fun s hs => ((dN s hs).add_const _).sqrt (p s).ne') (by simp)
      (continuousOn_const.add (cH.sub continuousOn_const)) (fun s hs => ((dH s hs).sub_const _).const_add _) (fun s hs => ?_) (right_mem_Icc.2 hs)
    · exact g
    · have q := Real.sqrt_pos.2 (p s)
      rw [mul_div_mul_left _ _ two_ne_zero, div_le_iff₀ q, Complex.re_sum]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (he s hs) q.le)
      have c1 : ∑ i, (⟪d s i, e s i⟫_ℂ).re ≤ ∑ i, ‖d s i‖ * ‖e s i‖ := Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have c2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖d s i‖) fun i => ‖e s i‖
      have c3 : Real.sqrt (∑ i, ‖d s i‖ ^ 2) ≤ Real.sqrt (N s + θ ^ 2) := Real.sqrt_le_sqrt (by rw [hN]; linarith [sq_nonneg θ])
      calc _ ≤ Real.sqrt (∑ i, ‖d s i‖ ^ 2) * Real.sqrt (∑ i, ‖e s i‖ ^ 2) := c1.trans c2
        _ ≤ Real.sqrt (N s + θ ^ 2) * Real.sqrt (∑ i, ‖e s i‖ ^ 2) := mul_le_mul_of_nonneg_right c3 (Real.sqrt_nonneg _)
        _ = _ := mul_comm _ _
  have lim : ∀ s, Tendsto (fun θ : ℝ => Real.sqrt (N s + θ ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt (N s))) := fun s => by
    have : Continuous fun θ : ℝ => Real.sqrt (N s + θ ^ 2) := by fun_prop
    have := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto (lim s₁) ((lim s₀).add_const (H s₁ - H s₀)) (eventually_nhdsWithin_of_forall key)
  rw [hN] at this
  exact this

/-- The sum of the sizes is at least the size in the mean square. -/
lemma sizeOf₂_le_sum (a : ι → Packet S) : sizeOf₂ a ≤ ∑ i, ‖a i‖ :=
  Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- **The number of atoms in all states together doesn't grow.** -/
theorem Lasers.Moves.sizeOf₂_le {L : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hH : L.Hermitian) {T s₀ s₁ : ℝ} {a : ℝ → ι → Packet S} (ha : L.Moves T s₀ s₁ a) {s : ℝ}
    (hs : s ∈ Icc s₀ s₁) : sizeOf₂ (a s) ≤ sizeOf₂ (a s₀) := by
  have k := _root_.PhyslibColdAtoms.Scattering.sizeOf₂_le (e := fun _ => 0) (H := fun _ => 0) (H' := fun _ => 0) (T := T) hL hH hs.1 (ha.cont.mono (Icc_subset_Icc_right hs.2))
    (fun r hr => by rw [add_zero]; exact ha.deriv r ⟨hr.1, hr.2.trans_le hs.2⟩) continuousOn_const (fun r _ => hasDerivWithinAt_const r _ _) fun r _ => by simp [sizeOf₂]
  simpa using k

/-- The size in the mean square is a norm. -/
lemma sizeOf₂_eq_norm (a : ι → Packet S) : sizeOf₂ a = ‖WithLp.toLp 2 a‖ := by rw [PiLp.norm_eq_of_L2]; rfl

lemma sizeOf₂_nonneg (a : ι → Packet S) : 0 ≤ sizeOf₂ a := Real.sqrt_nonneg _

lemma sizeOf₂_add_le (a b : ι → Packet S) : sizeOf₂ (a + b) ≤ sizeOf₂ a + sizeOf₂ b := by
  simp only [sizeOf₂_eq_norm, WithLp.toLp_add]; exact norm_add_le _ _

lemma sizeOf₂_sum_le {β : Type*} (u : Finset β) (a : β → ι → Packet S) : sizeOf₂ (∑ b ∈ u, a b) ≤ ∑ b ∈ u, sizeOf₂ (a b) := by
  simp only [sizeOf₂_eq_norm, WithLp.toLp_sum]; exact norm_sum_le _ _

omit [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S] [InnerProductSpace ℝ S] [NormedAddCommGroup S] in
/-- The triangle inequality for finitely many numbers in the mean square. -/
lemma sqrt_sum_add_sq_le {α β : ι → ℝ} : Real.sqrt (∑ i, (α i + β i) ^ 2) ≤ Real.sqrt (∑ i, α i ^ 2) + Real.sqrt (∑ i, β i ^ 2) := by
  have k := norm_add_le (WithLp.toLp 2 α : EuclideanSpace ℝ ι) (WithLp.toLp 2 β)
  simpa [EuclideanSpace.norm_eq] using k

omit [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S] [InnerProductSpace ℝ S] [NormedAddCommGroup S] in
/-- A sum over the ways into each state, in the mean square. -/
lemma sqrt_sum_sq_le {c : ι → ι → ℝ} (c0 : ∀ i j, 0 ≤ c i j) {C : ℝ} (row : ∀ i, ∑ j, c i j ≤ C) (col : ∀ j, ∑ i, c i j ≤ C) (C0 : 0 ≤ C) (x : ι → ℝ) :
    Real.sqrt (∑ i, (∑ j, c i j * x j) ^ 2) ≤ C * Real.sqrt (∑ j, x j ^ 2) := by
  rw [← Real.sqrt_sq C0, ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ?_
  have one : ∀ i, (∑ j, c i j * x j) ^ 2 ≤ C * ∑ j, c i j * x j ^ 2 := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (c i j)) fun j => Real.sqrt (c i j) * x j
    have e1 : ∀ j, Real.sqrt (c i j) * (Real.sqrt (c i j) * x j) = c i j * x j := fun j => by rw [← mul_assoc, Real.mul_self_sqrt (c0 i j)]
    have e2 : ∀ j, Real.sqrt (c i j) ^ 2 = c i j := fun j => Real.sq_sqrt (c0 i j)
    simp only [e1, mul_pow, e2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (row i) (Finset.sum_nonneg fun j _ => mul_nonneg (c0 i j) (sq_nonneg _)))
  calc _ ≤ ∑ i, C * ∑ j, c i j * x j ^ 2 := Finset.sum_le_sum fun i _ => one i
    _ = C * ∑ j, (∑ i, c i j) * x j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ C * ∑ j, C * x j ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)) C0
    _ = _ := by rw [← Finset.mul_sum]; ring

lemma norm_le_sizeOf₂ (a : ι → Packet S) (i : ι) : ‖a i‖ ≤ sizeOf₂ a :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖a i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

end PhyslibColdAtoms.Scattering
