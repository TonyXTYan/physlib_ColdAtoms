/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.KnownPlace
import PhyslibColdAtoms.Scattering.MissedApart
import PhyslibColdAtoms.Scattering.OutcomeLimit
import PhyslibColdAtoms.Scattering.LadderFlight
import PhyslibColdAtoms.Scattering.PairSettings
import PhyslibColdAtoms.Scattering.SquareFlight

/-!
# Two long flights compared place by place

## Overview

An atom has many more states than the two of an ideal pulse. After a long flight each part of a pair is at a known place, and there a pulse is a matrix for each momentum. When the columns of the matrices are near those
of ideal pulses, the amplitudes of the whole flight are near those of an ideal flight. All parts may share a phase.

## Key results

* `NearIdeal` : the lasers of one atom act on a part of it almost as an ideal pulse does.
* `pulse_close` : **one pulse on a pair that is at several places**.
* `two_pulses_close` : **the whole flight**: the amplitudes are off by at most twice what the mirror pulse is off by and four times what the splitting pulse is off by.

## Hypotheses

Kinetic energies that are quadratic in the momentum (`Lasers.Flies`), and lasers that are real, bounded and switched (`Lasers.OneAtom`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. A packet that is spread over the states -/

section Size

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-- A packet with momenta in `D` that is spread over the states with small amplitudes. -/
lemma sizeOf₂_spread_le {m : ι → S → ℂ} (hm : ∀ i, Tame (m i)) {D : Set S} {g : Packet S} (hg : ∀ᵐ κ, κ ∉ D → g κ = 0) {z : ℝ} (z0 : 0 ≤ z)
    (hz : ∀ κ ∈ D, ‖(WithLp.toLp 2 fun i => m i κ : EuclideanSpace ℂ ι)‖ ≤ z) : sizeOf₂ (fun i => mult (m i) g) ≤ z * ‖g‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : ∀ i, ‖mult (m i) g‖ ^ 2 = ∫ κ, ‖m i κ‖ ^ 2 * ‖g κ‖ ^ 2 := fun i => by
    rw [norm_sq_packet]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mult (hm i) g] with κ h
    rw [h, norm_mul, mul_pow]
  have ii : ∀ i, Integrable fun κ => ‖m i κ‖ ^ 2 * ‖g κ‖ ^ 2 := fun i => by
    refine (integrable_norm_sq_packet (mult (m i) g)).congr ?_
    filter_upwards [coeFn_mult (hm i) g] with κ h
    rw [h, norm_mul, mul_pow]
  simp only [e]
  rw [← integral_finsetSum _ fun i _ => ii i, mul_pow, norm_sq_packet, ← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => ii i) ((integrable_norm_sq_packet g).const_mul _) ?_
  filter_upwards [hg] with κ h
  by_cases hκ : κ ∈ D
  · have k := pow_le_pow_left₀ (norm_nonneg _) (hz κ hκ) 2
    rw [EuclideanSpace.norm_sq_eq] at k
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right k (sq_nonneg _)
  · simp [h hκ]

lemma mult_zero' (f : Packet S) : mult (fun _ : S => (0 : ℂ)) f = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mult (tame_const (0 : ℂ)) f, Lp.coeFn_zero ℂ 2 (volume : Measure S)] with x h1 h2
  rw [h1, h2]; simp

lemma mult_const_mul {m : S → ℂ} (hm : Tame m) (c : ℂ) (f : Packet S) : mult (fun κ => c * m κ) f = c • mult m f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mult ((tame_const c).mul hm) f, coeFn_mult hm f, Lp.coeFn_smul c (mult m f)] with κ h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, mul_assoc]

lemma mult_gap (p : S → ℂ) {m m' : S → ℂ} (hm : Tame m) (hm' : Tame m') (c : ℂ) (f : Packet S) :
    mult p (mult m f) - c • mult p (mult m' f) = mult p (mult (fun κ => m κ - c * m' κ) f) := by
  rw [← mult_sub_mult hm ((tame_const c).mul hm'), mult_const_mul hm', map_sub, (mult p).map_smul]

end Size

variable {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]

/-! ## B. One pulse -/

section Pulse

/-- A column of an ideal matrix, with zeros for all other states. -/
noncomputable def liftRung (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i : Fin 2 × Fin 2) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℂ := j.1.elim (fun a => j.2.elim (fun b => M (a, b) i) 0) 0

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma rung₂_inj {i i' : Fin 2 × Fin 2} (h : rung₂ (ρ₁ := ρ₁) (ρ₂ := ρ₂) i = rung₂ i') : i = i' := by
  simp only [rung₂, Prod.mk.injEq, Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma tame_lift {M : Both Space3 Space3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : ∀ i j, Tame fun κ => M κ i j) (i : Fin 2 × Fin 2) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
    Tame fun κ => liftRung (M κ) i j := by
  obtain ⟨p | q, p' | q'⟩ := j
  · exact h (p, p') _
  all_goals exact tame_const 0

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- An ideal matrix on a packet in one state, with zeros for all other states. -/
lemma extend_branch {β : Type*} [Fintype β] {θ : β → Both Space3 Space3 → ℝ} {M : β → Both Space3 Space3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (i : β → Fin 2 × Fin 2)
    (G : β → Packet (Both Space3 Space3)) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
    extend (branchSum θ fun b => turned (M b) (Pi.single (i b) (G b))) j = ∑ b, mult (fun κ => ph (-θ b κ)) (mult (fun κ => liftRung (M b κ) (i b) j) (G b)) := by
  obtain ⟨p | q, p' | q'⟩ := j
  · simp only [extend, Sum.elim_inl, branchSum, turned_single, liftRung]
  all_goals simp [extend, liftRung, mult_zero']

/-- Parts at several places, once with all states and once with the two of an ideal pulse. -/
lemma branch_gap_le [DecidableEq ρ₁] [DecidableEq ρ₂] {β : Type*} [Fintype β] {θ : β → Both Space3 Space3 → ℝ} (cθ : ∀ b, Measurable (θ b))
    {M : β → Both Space3 Space3 → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ} {M₀ : β → Both Space3 Space3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (m : ∀ b i j, Tame fun κ => M b κ i j) (m₀ : ∀ b i j, Tame fun κ => M₀ b κ i j) {i : β → Fin 2 × Fin 2} {G : β → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)}
    (hG : ∀ b, ∀ᵐ κ, κ ∉ D → G b κ = 0) {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ}
    (near : ∀ b, ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => M b κ j (rung₂ (i b)) - γ * liftRung (M₀ b κ) (i b) j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z) :
    sizeOf₂ (branchSum θ (fun b => turned (M b) (Pi.single (rung₂ (i b)) (G b))) - γ • extend (branchSum θ fun b => turned (M₀ b) (Pi.single (i b) (G b)))) ≤ z * ∑ b, ‖G b‖ := by
  have n₀ := fun b j => tame_lift (ρ₁ := ρ₁) (ρ₂ := ρ₂) (m₀ b) (i b) j
  have one : ∀ b j, mult (fun κ => ph (-θ b κ)) (turned (M b) (Pi.single (rung₂ (i b)) (G b)) j) - γ • mult (fun κ => ph (-θ b κ)) (mult (fun κ => liftRung (M₀ b κ) (i b) j) (G b)) =
      mult (fun κ => ph (-θ b κ)) (mult (fun κ => M b κ j (rung₂ (i b)) - γ * liftRung (M₀ b κ) (i b) j) (G b)) := fun b j => by
    rw [turned_single]; exact mult_gap _ (m b j _) (n₀ b j) γ (G b)
  obtain ⟨w, hw⟩ : ∃ w : β → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), w = fun b j => mult (fun κ => M b κ j (rung₂ (i b)) - γ * liftRung (M₀ b κ) (i b) j) (G b) := ⟨_, rfl⟩
  have e : branchSum θ (fun b => turned (M b) (Pi.single (rung₂ (i b)) (G b))) - γ • extend (branchSum θ fun b => turned (M₀ b) (Pi.single (i b) (G b))) = ∑ b, fun j => mult (fun κ => ph (-θ b κ)) (w b j) := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, extend_branch, Finset.sum_apply, hw]
    simp only [← one, branchSum, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [e, Finset.mul_sum]
  refine (sizeOf₂_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [sizeOf₂_phase (θ := fun _ κ => -θ b κ) (fun _ => (cθ b).neg) (w b), hw]
  exact sizeOf₂_spread_le (fun j => (m b j _).sub ((tame_const γ).mul (n₀ b j))) (hG b) z0 (near b)

variable {L : Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (Both Space3 Space3)} {L₀ : Lasers (Fin 2 × Fin 2) (Both Space3 Space3)} {A B : ℝ}

/-- **One pulse on a pair that is at several places.** A part `b` starts in the state `i b` at the place `u b`. If the pulse takes each part almost where an ideal pulse takes it, up to a phase `γ`, then this holds for the whole. -/
theorem pulse_close [DecidableEq ρ₁] [DecidableEq ρ₂] (hL : L.Regular A B) (hL₀ : L₀.Regular A B) (hA : 0 ≤ A) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {β : Type*} [Fintype β]
    {Θ : β → ℕ → Both Space3 Space3 → ℝ} (cΘ : ∀ b n, Measurable (Θ b n)) {u : β → Both Space3 Space3 → Both Space3 Space3} (cu : ∀ b, Measurable (u b))
    (h : ∀ b η κ, Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) atTop (𝓝 ⟪η, u b κ⟫_ℝ)) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {W : β → ℝ → Both Space3 Space3 → Matrix _ _ ℂ}
    (hW : ∀ b, L.Turns (u b) s₀ s₁ (W b)) (W0 : ∀ b κ, W b s₀ κ = 1) {W₀ : β → ℝ → Both Space3 Space3 → Matrix _ _ ℂ} (hW₀ : ∀ b, L₀.Turns (u b) s₀ s₁ (W₀ b)) (W0' : ∀ b κ, W₀ b s₀ κ = 1)
    {i : β → Fin 2 × Fin 2} {G : β → Packet (Both Space3 Space3)} {D : Set (Both Space3 Space3)} (hG : ∀ b, ∀ᵐ κ, κ ∉ D → G b κ = 0) {z : ℝ} (z0 : 0 ≤ z) {γ : ℂ}
    (near : ∀ b, ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W b s₁ κ j (rung₂ (i b)) - γ * liftRung (W₀ b s₁ κ) (i b) j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z)
    {a : ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (ha : ∀ n, L.Moves (T n) s₀ s₁ (a n)) {a₀ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (ha₀ : ∀ n, L₀.Moves (T n) s₀ s₁ (a₀ n)) (start : ∀ n, a n s₀ = extend (a₀ n s₀))
    (start₀ : Tendsto (fun n => ‖a₀ n s₀ - branchSum (fun b => Θ b n) fun b => Pi.single (i b) (G b)‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, sizeOf₂ (a n s₁ - γ • extend (a₀ n s₁)) ≤ z * ∑ b, ‖G b‖ + ε := by
  have T0 : ∀ b F, turned (W b s₀) F = F := fun b F => by rw [show W b s₀ = fun _ => 1 from funext (W0 b)]; exact turned_one F
  have T0' : ∀ b F, turned (W₀ b s₀) F = F := fun b F => by rw [show W₀ b s₀ = fun _ => 1 from funext (W0' b)]; exact turned_one F
  have hs' : s₁ ∈ Icc s₀ s₁ := right_mem_Icc.2 hs
  have k₀ := Lasers.Moves.tendsto_branches hL₀ hA hT cΘ cu h hW₀ (fun b => Pi.single (i b) (G b)) ha₀ (by simpa only [T0'] using start₀) hs'
  have k := Lasers.Moves.tendsto_branches hL hA hT cΘ cu h hW (fun b => Pi.single (rung₂ (i b)) (G b)) ha (by
    simp only [T0]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) start₀
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [start]
    rcases extend_cases (a₀ n s₀) j with ⟨c, rfl, e⟩ | ⟨hj, e⟩
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ c)
      rw [Pi.sub_apply, Pi.sub_apply, e]
      congr 2
      refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
      by_cases hc : c = i b
      · subst hc; simp
      · beta_reduce
        rw [Pi.single_eq_of_ne hc, Pi.single_eq_of_ne fun q => hc (rung₂_inj q)]
    · rw [Pi.sub_apply, e, zero_sub, norm_neg, branchSum]
      simp only [Pi.single_eq_of_ne (hj _), map_zero, Finset.sum_const_zero, norm_zero, norm_nonneg]) hs'
  -- what is left is small
  have main := fun n => branch_gap_le (fun b => cΘ b n) (fun b i j => (hW b).tame hs' i j) (fun b i j => (hW₀ b).tame hs' i j) hG z0 near
  have small := (k.const_mul (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ℝ)).add ((k₀.const_mul (Fintype.card (Fin 2 × Fin 2) : ℝ)).const_mul ‖γ‖)
  simp only [mul_zero, add_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds hε)] with n hn
  have split : a n s₁ - γ • extend (a₀ n s₁) = (a n s₁ - branchSum (fun b => Θ b n) fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b))) +
      ((-γ) • extend (a₀ n s₁ - branchSum (fun b => Θ b n) fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))) +
        (branchSum (fun b => Θ b n) (fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b))) - γ • extend (branchSum (fun b => Θ b n) fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))))) := by
    rw [extend_sub, neg_smul, smul_sub]; abel
  rw [split]
  refine (sizeOf₂_add_le _ _).trans ?_
  have p1 := Lasers.sizeOf₂_le_card (a n s₁ - branchSum (fun b => Θ b n) fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b)))
  have p2 := mul_le_mul_of_nonneg_left (Lasers.sizeOf₂_le_card (a₀ n s₁ - branchSum (fun b => Θ b n) fun b => turned (W₀ b s₁) (Pi.single (i b) (G b)))) (norm_nonneg γ)
  have p3 := sizeOf₂_add_le ((-γ) • extend (ρ₁ := ρ₁) (ρ₂ := ρ₂) (a₀ n s₁ - branchSum (fun b => Θ b n) fun b => turned (W₀ b s₁) (Pi.single (i b) (G b)))) 
    (branchSum (fun b => Θ b n) (fun b => turned (W b s₁) (Pi.single (rung₂ (i b)) (G b))) - γ • extend (branchSum (fun b => Θ b n) fun b => turned (W₀ b s₁) (Pi.single (i b) (G b))))
  rw [sizeOf₂_smul, sizeOf₂_extend, norm_neg] at p3
  linarith [main n]

end Pulse

/-! ## C. The lasers of one atom -/

section Atom

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ]

/-- **The lasers act on one part of an atom almost as an ideal pulse does.** The part starts in the state `a` at the place `u κ`, for a momentum `κ` in `D`. The ideal pulse gives the matrix `M`. The amplitudes in all
states differ from its column, with a phase `γ`, by at most `z` in the mean square. -/
def NearIdeal (L : Lasers (Fin 2 ⊕ ρ) Space3) (M : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ) (u : Space3 → Space3) (σ₀ σ₁ : ℝ) (D : Set Space3) (a : Fin 2) (γ : ℂ) (z : ℝ) : Prop :=
  ∃ W, L.Turns u σ₀ σ₁ W ∧ (∀ κ, W σ₀ κ = 1) ∧ ∀ κ ∈ D, ‖(WithLp.toLp 2 fun j => W σ₁ κ j (.inl a) - γ * Sum.elim (fun i => M σ₁ κ i a) 0 j : EuclideanSpace ℂ (Fin 2 ⊕ ρ))‖ ≤ z

end Atom

omit [Fintype ρ₁] [Fintype ρ₂] in
lemma norm_product {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (x : ι₁ → ℂ) (y : ι₂ → ℂ) : ‖(WithLp.toLp 2 fun j => x j.1 * y j.2 : EuclideanSpace ℂ (ι₁ × ι₂))‖ =
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι₁)‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι₂)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  simp only [norm_mul, mul_pow, Fintype.sum_prod_type, Finset.sum_mul_sum]

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- Two atoms that are both near what they should be. -/
lemma norm_product_sub_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {x x₀ : ι₁ → ℂ} {y y₀ : ι₂ → ℂ} {γ γ' : ℂ} {z z' : ℝ} (hx : ‖(WithLp.toLp 2 fun j => x j - γ * x₀ j : EuclideanSpace ℂ ι₁)‖ ≤ z)
    (hy : ‖(WithLp.toLp 2 fun j => y j - γ' * y₀ j : EuclideanSpace ℂ ι₂)‖ ≤ z') (h : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι₂)‖ ≤ 1) (h₀ : ‖(WithLp.toLp 2 x₀ : EuclideanSpace ℂ ι₁)‖ ≤ 1) (hγ : ‖γ‖ = 1) :
    ‖(WithLp.toLp 2 fun j => x j.1 * y j.2 - γ * γ' * (x₀ j.1 * y₀ j.2) : EuclideanSpace ℂ (ι₁ × ι₂))‖ ≤ z + z' := by
  have e : (WithLp.toLp 2 fun j : ι₁ × ι₂ => x j.1 * y j.2 - γ * γ' * (x₀ j.1 * y₀ j.2) : EuclideanSpace ℂ (ι₁ × ι₂)) =
      (WithLp.toLp 2 fun j => (x j.1 - γ * x₀ j.1) * y j.2) + γ • WithLp.toLp 2 fun j => x₀ j.1 * (y j.2 - γ' * y₀ j.2) := by
    ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hγ, one_mul, norm_product (fun j => x j - γ * x₀ j) y, norm_product x₀ fun j => y j - γ' * y₀ j]
  have a := mul_le_of_le_one_right (norm_nonneg (WithLp.toLp 2 fun j => x j - γ * x₀ j : EuclideanSpace ℂ ι₁)) h
  have b := mul_le_of_le_one_left (norm_nonneg (WithLp.toLp 2 fun j => y j - γ' * y₀ j : EuclideanSpace ℂ ι₂)) h₀
  linarith

/-- **The lasers of both atoms act on one part of a pair almost as ideal pulses do.** -/
lemma NearIdeal.pair [DecidableEq ρ₁] [DecidableEq ρ₂] {L₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {L₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} {N₁ : Lasers (Fin 2) Space3} {M₁ M₂ : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ}
    {u₁ u₂ : Space3 → Space3} {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) {D₁ D₂ : Set Space3} {a : Fin 2 × Fin 2} {γ₁ γ₂ : ℂ} {z₁ z₂ : ℝ} (h₁ : NearIdeal L₁ M₁ u₁ σ₀ σ₁ D₁ a.1 γ₁ z₁) (h₂ : NearIdeal L₂ M₂ u₂ σ₀ σ₁ D₂ a.2 γ₂ z₂)
    (H₂ : L₂.Hermitian) (d₁ : ∀ i s, L₁.strength i i s = 0) (d₂ : ∀ i s, L₂.strength i i s = 0) (hM₁ : N₁.Turns u₁ σ₀ σ₁ M₁) (M0 : ∀ κ, M₁ σ₀ κ = 1) (K₁ : N₁.Hermitian) (hγ : ‖γ₁‖ = 1) :
    ∃ W, (pairLasers L₁ L₂).Turns (fun κ => WithLp.toLp 2 (u₁ κ.fst, u₂ κ.snd)) σ₀ σ₁ W ∧ (∀ κ, W σ₀ κ = 1) ∧ ∀ κ : Both Space3 Space3, κ.fst ∈ D₁ → κ.snd ∈ D₂ →
      ‖(WithLp.toLp 2 fun j => W σ₁ κ j (rung₂ a) - γ₁ * γ₂ * liftRung (Matrix.of fun i j => M₁ σ₁ κ.fst i.1 j.1 * M₂ σ₁ κ.snd i.2 j.2) a j : EuclideanSpace ℂ ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)))‖ ≤ z₁ + z₂ := by
  obtain ⟨W₁, t₁, i₁, n₁⟩ := h₁
  obtain ⟨W₂, t₂, i₂, n₂⟩ := h₂
  have hs' : σ₁ ∈ Icc σ₀ σ₁ := right_mem_Icc.2 hs
  refine ⟨_, pairLasers_turns t₁ t₂ d₁ d₂, fun κ => ?_, fun κ k₁ k₂ => ?_⟩
  · ext i j
    obtain ⟨i, i'⟩ := i
    obtain ⟨j, j'⟩ := j
    simp only [Matrix.of_apply, i₁, i₂, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  · have c := t₂.norm_amplitudes_le H₂ (i₂ κ.snd) (.inl a.2) hs'
    have c₀ := hM₁.norm_amplitudes_le K₁ (M0 κ.fst) a.1 hs'
    have up : ‖(WithLp.toLp 2 (Sum.elim (fun i => M₁ σ₁ κ.fst i a.1) 0) : EuclideanSpace ℂ (Fin 2 ⊕ ρ₁))‖ ≤ 1 := by
      refine le_trans (le_of_eq ?_) c₀
      simp [EuclideanSpace.norm_eq, Lasers.amplitudes]
    refine le_trans (le_of_eq ?_) (norm_product_sub_le (n₁ κ.fst k₁) (n₂ κ.snd k₂) c up hγ)
    congr 2
    funext ⟨j, j'⟩
    rcases j with j | j <;> rcases j' with j' | j' <;> simp [liftRung, rung₂]

/-! ## D. The whole flight -/

section Whole

variable [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : FlyingAtom} {M₁ N₁ : Lasers (Fin 2 ⊕ ρ₁) Space3} {M₂ N₂ : Lasers (Fin 2 ⊕ ρ₂) Space3} {B M M' σ ρ₀ ρ' φ₁ φ₂ : ℝ} {D₁ D₂ : Set Space3}

omit [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] in
lemma sum_norm_le_card {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ι] (x : ι → Packet S) {c : ℝ} (c0 : 0 ≤ c)
    (hc : (Fintype.card ι : ℝ) = c ^ 2) : ∑ i, ‖x i‖ ≤ c * sizeOf₂ x := by
  rw [sizeOf₂, ← Real.sqrt_sq c0, ← Real.sqrt_mul (sq_nonneg c), ← hc]
  refine Real.le_sqrt_of_sq_le ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) fun i => ‖x i‖
  simpa using h

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The two states fly freely between the pulses, also among more states. -/
lemma extend_flight {t : ℝ} (e₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a) (e₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) {a₂ b₂ : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : extend (b₂ ρ₀) j = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy j κ))) (extend (a₂ σ) j) := by
  have en : ∀ c, (pairLasers M₁ M₂).energy (rung₂ c) = (pairMirror A₁ A₂).energy c := fun c => by
    funext κ; simp only [pairLasers, pairMirror, rung₂, e₁, e₂]; rfl
  rcases extend_cases (b₂ ρ₀) j with ⟨c, rfl, e⟩ | ⟨hj, e⟩
  · rw [e, h.flight, en]; rfl
  · rw [e]
    rcases extend_cases (a₂ σ) j with ⟨c, hc, -⟩ | ⟨-, e'⟩
    · exact absurd hc (hj c)
    · rw [e', map_zero]

omit [DecidableEq ρ₁] [DecidableEq ρ₂] in
/-- A second pulse on two flights at once. -/
lemma second_pulse_le {L : Lasers ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (Both Space3 Space3)} (S2 : L.Sound M B) (hρ : ρ₀ ≤ ρ') {T : ℝ} {b b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}
    (h : L.Moves T ρ₀ ρ' b) (h' : L.Moves T ρ₀ ρ' b') {γ η : ℂ} (hγ : ‖γ‖ = 1) (e : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) :
    sizeOf₂ (b ρ' - (γ * η) • e) ≤ sizeOf₂ (b ρ₀ - γ • b' ρ₀) + sizeOf₂ (b' ρ' - η • e) := by
  have k := (h.add (h'.smul (-γ))).sizeOf₂_le S2.regular S2.hermitian (right_mem_Icc.2 hρ)
  have q : ∀ r, (b + -γ • b') r = b r - γ • b' r := fun r => by
    change b r + -γ • b' r = _; rw [neg_smul, sub_eq_add_neg]
  rw [q, q] at k
  have s : b ρ' - (γ * η) • e = (b ρ' - γ • b' ρ') + γ • (b' ρ' - η • e) := by
    rw [smul_sub, smul_smul]; abel
  rw [s]
  refine (sizeOf₂_add_le _ _).trans ?_
  rw [sizeOf₂_smul, hγ, one_mul]
  exact add_le_add_left k _

/-- The second pulse keeps what the first one is off by. -/
lemma after_flight (S2 : (pairLasers N₁ N₂).Sound M B) (hρ : ρ₀ ≤ ρ') {t : ℝ} (mE : ∀ i, Measurable ((pairLasers M₁ M₂).energy i)) (e₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a)
    (e₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) {a b b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} {a₂ b₂ : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : PairPulses M₁ N₁ M₂ N₂ t (2 * t) σ ρ₀ ρ' a b) (h₂ : PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂) (h' : (pairLasers N₁ N₂).Moves (2 * t) ρ₀ ρ' b') (h0 : b' ρ₀ = extend (b₂ ρ₀)) {γ η : ℂ} (hγ : ‖γ‖ = 1) :
    sizeOf₂ (b ρ' - (γ * η) • extend (b₂ ρ')) ≤ sizeOf₂ (a σ - γ • extend (a₂ σ)) + sizeOf₂ (b' ρ' - η • extend (b₂ ρ')) := by
  refine (second_pulse_le S2 hρ h.split h' hγ _).trans (add_le_add_left (le_of_eq ?_) _)
  have e0 : b ρ₀ - γ • b' ρ₀ = fun j => mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy j κ))) (a σ j - γ • extend (a₂ σ) j) := by
    funext j
    rw [Pi.sub_apply, Pi.smul_apply, h.flight, h0, extend_flight e₁ e₂ h₂, map_sub, map_smul]
  rw [e0]
  exact sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers M₁ M₂).energy j κ)) (fun j => ((mE j).const_mul t).neg) fun j => a σ j - γ • extend (a₂ σ) j

/-- The parts of a pair between the pulses, one for each start and each state. -/
lemma sum_parts_le {W : Fin 2 × Fin 2 → ℝ → Both Space3 Space3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {L : Lasers (Fin 2 × Fin 2) (Both Space3 Space3)} (hH : L.Hermitian) {u : Fin 2 × Fin 2 → Both Space3 Space3 → Both Space3 Space3} {s₀ s₁ : ℝ}
    (hs : s₀ ≤ s₁) (hW : ∀ a, L.Turns (u a) s₀ s₁ (W a)) (W0 : ∀ a κ, W a s₀ κ = 1) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) :
    ∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), ‖mult (fun κ => W c.1 s₁ κ c.2 c.1) (f c.1)‖ ≤ 4 * sizeOf₂ f := by
  refine (sum_norm_le_card _ (c := 4) (by norm_num) (by simp; norm_num)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  have k := sizeOf₂_spread_le (fun j => (hW a).tame (right_mem_Icc.2 hs) j a) (D := univ) (g := f a) (by simp) zero_le_one fun κ _ => (hW a).norm_amplitudes_le hH (W0 a κ) a (right_mem_Icc.2 hs)
  have k := pow_le_pow_left₀ (sizeOf₂_nonneg _) k 2
  rwa [one_mul, sizeOf₂_sq] at k

/-- **The whole flight of a pair, compared place by place.** `f` is the pair long after the collision, with momenta in `D₁` and `D₂`. The lasers of each atom act on each part almost as the ideal pulses do, up to `z₁` and `z₂` for the
mirrors and up to `w₁` and `w₂` for the splitting pulses. Then the amplitudes in all states after both pulses are those of the ideal flight, with a common phase, up to the part `2(z₁ + z₂) + 4(w₁ + w₂)`. -/
theorem two_pulses_close (I : InTime A₁ A₂ B σ ρ₀ ρ') (m₁ : M₁.OneAtom M B) (n₁ : N₁.OneAtom M B) (m₂ : M₂.OneAtom M' B) (n₂ : N₂.OneAtom M' B) (e₁ : ∀ a, M₁.energy (.inl a) = A₁.energy a)
    (e₂ : ∀ a, M₂.energy (.inl a) = A₂.energy a) {γ₁ γ₂ η₁ η₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1) (h₁ : ‖η₁‖ = 1) {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
    (near₁ : ∀ a, NearIdeal M₁ (A₁.mirrorTurn a) (A₁.velocity a) 0 σ D₁ a γ₁ z₁) (near₂ : ∀ a, NearIdeal M₂ (A₂.mirrorTurn a) (A₂.velocity a) 0 σ D₂ a γ₂ z₂)
    (far₁ : ∀ c : Fin 2 × Fin 2, NearIdeal N₁ (A₁.splitTurn φ₁ c) (fun κ => (1 / 2 : ℝ) • (A₁.velocity c.1 κ + A₁.velocity c.2 κ)) ρ₀ ρ' D₁ c.2 η₁ w₁)
    (far₂ : ∀ c : Fin 2 × Fin 2, NearIdeal N₂ (A₂.splitTurn φ₂ c) (fun κ => (1 / 2 : ℝ) • (A₂.velocity c.1 κ + A₂.velocity c.2 κ)) ρ₀ ρ' D₂ c.2 η₂ w₂)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (hf : ∀ i, ∀ᵐ κ : Both Space3 Space3, ¬(κ.fst ∈ D₁ ∧ κ.snd ∈ D₂) → f i κ = 0)
    {a₂ b₂ : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)} (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)) (start : Tendsto (fun n => ‖a₂ n 0 - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}, PairPulses M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' a b → a 0 = extend (a₂ n 0) →
      sizeOf₂ (b ρ' - (γ₁ * γ₂ * (η₁ * η₂)) • extend (b₂ n ρ')) ≤ (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * sizeOf₂ f + ε := by
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans I.mirror₁
  have R0 : ρ₀ ≤ ρ' := by linarith [A₁.split.duration_nonneg, I.before₁, I.after₁]
  obtain ⟨D, hD⟩ : ∃ D : Set (Both Space3 Space3), D = {κ | κ.fst ∈ D₁ ∧ κ.snd ∈ D₂} := ⟨_, rfl⟩
  have hf' : ∀ i, ∀ᵐ κ, κ ∉ D → f i κ = 0 := by rw [hD]; exact hf
  -- the lasers
  obtain ⟨C, C0, R1, R2⟩ := pair_regular A₁ A₂ I.beam φ₁ φ₂
  have S1 := sound_pair m₁ m₂
  have S2 := sound_pair n₁ n₂
  obtain ⟨K, hK⟩ : ∃ K, K = C + max M M' := ⟨_, rfl⟩
  have K1 : max M M' ≤ K := by rw [hK]; linarith
  have K2 : C ≤ K := by rw [hK]; linarith [m₁.nonneg.trans (le_max_left M M')]
  have K0 : 0 ≤ K := C0.trans K2
  have P1 := S1.regular.mono K1 (max_self B).le
  have P2 := S2.regular.mono K1 (max_self B).le
  have fly : (pairMirror A₁ A₂).Flies (pairVelocity A₁ A₂) := pairLasers_flies A₁.mirror_flies A₂.mirror_flies
  have mE := fun i => (R1.energy i).measurable
  choose W tW W0 cW using fun a : Fin 2 × Fin 2 => (near₁ a.1).pair T0 (near₂ a.2) m₂.hermitian m₁.diag m₂.diag (A₁.mirror_turns a.1 0 σ) (fun κ => beamMatrix_start _ le_rfl κ) (beam_hermitian _ _ _ _ _) g₁
  choose V tV V0 cV using fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => (far₁ (c.1.1, c.2.1)).pair (a := c.2) R0 (far₂ (c.1.2, c.2.2)) n₂.hermitian n₁.diag n₂.diag (A₁.split_turns φ₁ (c.1.1, c.2.1) ρ₀ ρ')
    (fun κ => beamMatrix_start _ I.before₁ κ) (beam_hermitian _ _ _ _ _) h₁
  -- the first pulse
  choose a' ma' a0' using fun n => Lasers.solvable S1.regular S1.switched (t n) T0 (extend (a₂ n 0))
  have k1 := pulse_close (β := Fin 2 × Fin 2) (Θ := fun a n κ => t n * (pairMirror A₁ A₂).energy a κ) P1 (R1.mono K2 le_rfl) K0 ht (fun a n => (mE a).const_mul _) fly.meas
    (fun a η κ => by simpa using fly.tendsto ht a η κ one_pos) T0 tW W0 (fun a => pairMirror_turns a 0 σ) pairMirrorTurn_start (i := fun a => a) (G := f) hf' z0 (fun a κ hκ => by rw [hD] at hκ; exact cW a κ hκ.1 hκ.2)
    ma' (fun n => (h n).mirror) a0' (start.congr fun n => by
      congr 2; funext i
      simp only [branchSum]
      rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk.symm, map_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]; rfl) (half_pos hε)
  -- the second pulse
  choose b' mb' b0' using fun n => Lasers.solvable S2.regular S2.switched (2 * t n) R0 (extend (b₂ n ρ₀))
  have mid := tendsto_between C0 R1 fly ht T0 (fun a => pairMirror_turns a 0 σ) pairMirrorTurn_start f (fun n => (h n).mirror) start (fun n => (h n).flight)
  have k2 := pulse_close (β := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Θ := fun c n κ => t n * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)) P2 (R2.mono K2 le_rfl) K0
    (ht.const_mul_atTop two_pos) (fun c n => ((mE c.1).add (mE c.2)).const_mul _) (u := fun c κ => (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ))
    (fun c => ((fly.meas c.1).add (fly.meas c.2)).const_smul (1 / 2 : ℝ)) (fun c η κ => by
      have k := (fly.tendsto ht c.1 η κ two_pos).add (fly.tendsto ht c.2 η κ two_pos)
      rw [inner_smul_right, inner_add_right, mul_add, one_div]
      exact k.congr fun n => by ring) R0 tV V0 (fun c => pairSplit_turns φ₁ φ₂ c ρ₀ ρ') (pairSplitTurn_start I.before₁ I.before₂) (i := fun c => c.2) (D := D)
    (fun c => by
      filter_upwards [hf' c.1, coeFn_mult ((pairMirror_turns (A₁ := A₁) (A₂ := A₂) c.1 0 σ).tame (right_mem_Icc.2 T0) c.2 c.1) (f c.1)] with κ k1 k2 hκ
      rw [k2, k1 hκ, mul_zero]) w0 (fun c κ hκ => by rw [hD] at hκ; exact cV c κ hκ.1 hκ.2) mb' (fun n => (h n).split) b0' mid (half_pos hε)
  have s1 := mul_le_mul_of_nonneg_left (sum_norm_le_card f (c := 2) (by norm_num) (by simp; norm_num)) z0
  have s2 := mul_le_mul_of_nonneg_left (sum_parts_le (pairLasers_hermitian (beam_hermitian _ _ _ _ _) (beam_hermitian _ _ _ _ _)) T0 (fun a => pairMirror_turns (A₁ := A₁) (A₂ := A₂) a 0 σ) pairMirrorTurn_start f) w0
  filter_upwards [k1, k2] with n q1 q2 a b hab h0
  have eq := hab.mirror.unique S1.regular S1.nonneg (ma' n) (h0.trans (a0' n).symm) σ (right_mem_Icc.2 T0)
  have fin := after_flight S2 R0 (fun i => (P1.energy i).measurable) e₁ e₂ hab (h n) (mb' n) (b0' n) (γ := γ₁ * γ₂) (η := η₁ * η₂) (by rw [norm_mul, g₁, g₂, one_mul])
  rw [eq] at fin
  linarith

end Whole

end PhyslibColdAtoms.Scattering
