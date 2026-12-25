/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.StrayAtoms

/-!
# Two atoms on their ladders during one pulse

## Overview

The two states of each atom, and what the lasers send to the other rungs, are known exactly for quiet lasers (`LadderBeam`). The real lasers also act on the atoms that went astray. This file bounds
the difference. Only the few stray atoms feel it, and real lasers keep the number of atoms, so it is of the order of the area of the pulse times the stray amplitude.

## Key results

* `sizeOf₂_sub_le` : how far two solutions with different strengths move apart.
* `ladder_pulse_le` : **what the wrong rungs cost a pair in one pulse**, for any number of rungs.

## Hypotheses

No force between the atoms during the pulses.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. Real lasers and quiet ones -/

section Compare

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] {ι : Type*} [Fintype ι]

/-- How differently two lasers push the same atom. -/
lemma sum_push_sub_le {L L' : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) (T s : ℝ) (x : ι → Packet S) :
    ∑ i, ‖L.push T s x i - L'.push T s x i‖ ≤ B * ∑ j, (∑ i, ‖L.strength i j s - L'.strength i j s‖) * ‖x j‖ := by
  have m : ∀ i, Measurable fun κ => s * L.energy i κ := fun i => (hL.energy i).measurable.const_mul s
  have one : ∀ i, ‖L.push T s x i - L'.push T s x i‖ ≤ ∑ j, ‖L.strength i j s - L'.strength i j s‖ * (B * ‖x j‖) := fun i => by
    rw [Lasers.push, Lasers.push, e1, e2, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_smul, norm_smul, norm_mult_ph (m i)]
    refine mul_le_mul_of_nonneg_left ((norm_atPlace_le (hL.profile i j).measurable (hL.profile_le i j) T _).trans_eq ?_) (norm_nonneg _)
    rw [norm_mult_ph (θ := fun κ => -(s * L.energy j κ)) (m j).neg]
  refine (Finset.sum_le_sum fun i _ => one i).trans_eq ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]; ring

/-- **How far the atoms of real lasers get away from those of quiet ones** in one pulse. -/
theorem sizeOf₂_sub_le {L L' : Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hH : L.Hermitian) (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {a a' : ℝ → ι → Packet S} (ha : L.Moves T s₀ s₁ a) (ha' : L'.Moves T s₀ s₁ a') {H H' : ℝ → ℝ} (cH : ContinuousOn H (Icc s₀ s₁))
    (dH : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt H (H' s) (Ici s) s) (he : ∀ s ∈ Ico s₀ s₁, B * ∑ j, (∑ i, ‖L.strength i j s - L'.strength i j s‖) * ‖a' s j‖ ≤ H' s) :
    sizeOf₂ (a s₁ - a' s₁) ≤ sizeOf₂ (a s₀ - a' s₀) + (H s₁ - H s₀) := by
  refine sizeOf₂_le (d := fun s => a s - a' s) (e := fun s => L.push T s (a' s) - L'.push T s (a' s)) (T := T) hL hH hs (ha.cont.sub ha'.cont) (fun s hs => ?_) cH dH fun s hs =>
    (sum_push_sub_le hL e1 e2 T s (a' s)).trans (he s hs)
  refine ((ha.deriv s hs).sub (ha'.deriv s hs)).congr_deriv ?_
  rw [← Lasers.push_sub]; abel

/-- Free phases don't change the number of atoms. -/
lemma sizeOf₂_phase {θ : ι → S → ℝ} (mθ : ∀ i, Measurable (θ i)) (x : ι → Packet S) : sizeOf₂ (fun i => mult (fun κ => ph (θ i κ)) (x i)) = sizeOf₂ x := by
  rw [sizeOf₂, sizeOf₂]; simp only [norm_mult_ph (mθ _)]

omit [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
/-- The time in a pulse goes on only during the pulse. -/
lemma hasDerivWithinAt_pulseTime (P : PulseShape) (s₀ s : ℝ) : HasDerivWithinAt (pulseTime P s₀) (if s ∈ Ico s₀ (s₀ + P.duration) then 1 else 0) (Ici s) s := by
  have T0 := P.duration_nonneg
  split_ifs with h
  · have e : ∀ r ∈ Ico s₀ (s₀ + P.duration), pulseTime P s₀ r = r - s₀ := fun r hr => by
      rw [pulseTime, min_eq_left (by linarith [hr.2]), max_eq_right (by linarith [hr.1])]
    refine (((hasDerivAt_id s).sub_const s₀).hasDerivWithinAt).congr_of_eventuallyEq ?_ (e s h)
    filter_upwards [Ico_mem_nhdsGE h.2] with r hr using e r ⟨h.1.trans hr.1, hr.2⟩
  · have ev : ∀ᶠ r in 𝓝[≥] s, pulseTime P s₀ r = pulseTime P s₀ s := by
      rcases lt_or_ge s s₀ with h1 | h1
      · filter_upwards [Ico_mem_nhdsGE h1] with r hr
        have z : ∀ r < s₀, pulseTime P s₀ r = 0 := fun r hr => max_eq_left ((min_le_left _ _).trans (by linarith))
        rw [z r hr.2, z s h1]
      · have h2 : s₀ + P.duration ≤ s := not_lt.1 fun h2 => h ⟨h1, h2⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        have z : ∀ r ≥ s, pulseTime P s₀ r = P.duration := fun r hr => by rw [pulseTime, min_eq_right (by linarith), max_eq_right T0]
        rw [z r hr, z s le_rfl]
    exact (hasDerivWithinAt_const s (Ici s) (pulseTime P s₀ s)).congr_of_eventuallyEq ev rfl

end Compare

/-! ## B. Steps on a ladder -/

section Steps

variable {ρ : Type*} [Fintype ρ]

/-- One for the wrong states. -/
def astray : Fin 2 ⊕ ρ → ℝ := Sum.elim 0 1

omit [Fintype ρ] in
lemma astray_mem (j : Fin 2 ⊕ ρ) : 0 ≤ (astray j : ℝ) ∧ (astray j : ℝ) ≤ 1 := by rcases j with j | j <;> simp [astray]

/-- One for the two states next to the right ones. -/
def nextTo (rung : ρ → ℤ) (q : ρ) : ℝ := (if rung q = 2 then 1 else 0) + if rung q = -1 then 1 else 0

omit [Fintype ρ] in
lemma nextTo_nonneg (rung : ρ → ℤ) (q : ρ) : 0 ≤ nextTo rung q := by unfold nextTo; positivity

lemma sum_ite_rung_le {ι : Type*} [Fintype ι] {r : ι → ℤ} (hr : Function.Injective r) (n : ℤ) : ∑ i, (if r i = n then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases h : ∃ i, r i = n
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hr h)) (fun h => absurd (Finset.mem_univ i) h)]; simp
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h' => h ⟨i, h'⟩]; norm_num

lemma sum_nextTo_le {rung : ρ → ℤ} (hr : Function.Injective rung) : ∑ q, nextTo rung q ≤ 2 := by
  simp only [nextTo, Finset.sum_add_distrib]
  linarith [sum_ite_rung_le hr 2, sum_ite_rung_le hr (-1)]

omit [Fintype ρ] in
lemma rungs_injective {rung : ρ → ℤ} (hr : Function.Injective rung) (h01 : ∀ q, rung q ≠ 0 ∧ rung q ≠ 1) : Function.Injective (rungs rung) := by
  rintro (a | q) (b | q') h
  · fin_cases a <;> fin_cases b <;> simp [rungs] at h ⊢
  · fin_cases a <;> simp only [rungs, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    · exact absurd h.symm (h01 q').1
    · exact absurd h.symm (h01 q').2
  · fin_cases b <;> simp only [rungs, Sum.elim_inl, Sum.elim_inr, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    · exact absurd h (h01 q).1
    · exact absurd h (h01 q).2
  · rw [hr h]

/-- From each rung there are at most two steps. -/
lemma sum_norm_hop_le {ι : Type*} [Fintype ι] {r : ι → ℤ} (hr : Function.Injective r) (φ : ℝ) (n : ℤ) : ∑ i, ‖hop φ (r i) n‖ ≤ 2 := by
  have : ∀ i, ‖hop φ (r i) n‖ ≤ (if r i = n + 1 then (1 : ℝ) else 0) + if r i = n - 1 then 1 else 0 := fun i => by
    unfold hop
    split_ifs with h1 h2 h3 h4 h5 <;> first | (simp [norm_ph]; done) | omega
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  rw [Finset.sum_add_distrib]
  linarith [sum_ite_rung_le hr (n + 1), sum_ite_rung_le hr (n - 1)]

end Steps

/-! ## C. One pulse on two ladders -/

section Pulse

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

omit [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [BorelSpace S₁] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [BorelSpace S₂] [NormedAddCommGroup S₁]
  [NormedAddCommGroup S₂] [MeasurableSpace S₁] [MeasurableSpace S₂] [Fintype ι₁] [Fintype ι₂] in
lemma pairLasers_hermitian {L₁ : Lasers ι₁ S₁} {L₂ : Lasers ι₂ S₂} (h₁ : L₁.Hermitian) (h₂ : L₂.Hermitian) : (pairLasers L₁ L₂).Hermitian := fun i j s v => by
  by_cases a : i.2 = j.2
  · simpa only [pairLasers, ite_eq_left a, ite_eq_left a.symm] using h₁ i.1 j.1 s v.fst
  · by_cases b : i.1 = j.1
    · simpa only [pairLasers, ite_eq_right a, ite_eq_right (Ne.symm a), ite_eq_left b, ite_eq_left b.symm] using h₂ i.2 j.2 s v.snd
    · simp only [pairLasers, ite_eq_right a, ite_eq_right (Ne.symm a), ite_eq_right b, ite_eq_right (Ne.symm b), zero_mul, map_zero]

omit [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [BorelSpace S₁] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [BorelSpace S₂] [NormedAddCommGroup S₁]
  [NormedAddCommGroup S₂] [MeasurableSpace S₁] [MeasurableSpace S₂] in
/-- The steps out of one state of the pair are those of its two atoms. -/
lemma sum_pair_strength_le {L₁ L₁' : Lasers ι₁ S₁} {L₂ L₂' : Lasers ι₂ S₂} (j : ι₁ × ι₂) (s : ℝ) :
    ∑ i, ‖(pairLasers L₁ L₂).strength i j s - (pairLasers L₁' L₂').strength i j s‖ ≤
      ∑ i, ‖L₁.strength i j.1 s - L₁'.strength i j.1 s‖ + ∑ i, ‖L₂.strength i j.2 s - L₂'.strength i j.2 s‖ := by
  have one : ∀ i : ι₁ × ι₂, ‖(pairLasers L₁ L₂).strength i j s - (pairLasers L₁' L₂').strength i j s‖ ≤
      (if i.2 = j.2 then ‖L₁.strength i.1 j.1 s - L₁'.strength i.1 j.1 s‖ else 0) + if i.1 = j.1 then ‖L₂.strength i.2 j.2 s - L₂'.strength i.2 j.2 s‖ else 0 := fun i => by
    simp only [pairLasers]
    by_cases a : i.2 = j.2 <;> by_cases b : i.1 = j.1 <;> simp [a, b]
  refine (Finset.sum_le_sum fun i _ => one i).trans_eq ?_
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun x y => if x = j.1 then ‖L₂.strength y j.2 s - L₂'.strength y j.2 s‖ else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Pulse

section Ladders

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
  [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂]
  {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

omit [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁] [DecidableEq ρ₁] in
/-- What the quiet lasers leave out. -/
lemma sum_quiet_le {energy : Fin 2 ⊕ ρ₁ → S₁ → ℝ} {rung : ρ₁ → ℤ} (hr : Function.Injective (rungs rung)) {P : PulseShape} {m m' : ℝ} (hP : Gentle P m m') (s₀ : ℝ) (g : S₁ → ℝ) (φ : ℝ)
    (j : Fin 2 ⊕ ρ₁) (s : ℝ) : ∑ i, ‖(ladder energy rung P s₀ g φ).strength i j s - (ladder energy rung P s₀ g φ).quiet.strength i j s‖ ≤
      astray j * (m * if s ∈ Ico s₀ (s₀ + P.duration) then 1 else 0) := by
  rcases j with a | q
  · simp [Lasers.quiet, astray]
  · simp only [Lasers.quiet, Sum.elim_inr, sub_zero, astray, Pi.one_apply, one_mul, ladder, norm_mul, ← Finset.sum_mul]
    have h1 := sum_norm_hop_le hr φ (rungs rung (.inr q))
    split_ifs with h
    · have h2 := hP.le (s - s₀) ⟨by linarith [h.1], by linarith [h.2]⟩
      have h3 := P.nonneg (s - s₀)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc _ ≤ 2 * (P.strength (s - s₀) / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ m * 1 := by linarith
    · simp

/-- **What the wrong states cost in one pulse.** `a` solves the equation of motion with the real lasers and `a'` with the quiet ones. The amplitudes of `a'` in the states `j` are at most
`N w₁(j₁) w₂(j₂)` in size, up to some small `θ`. -/
theorem ladder_pulse_le {L₁ : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ : Lasers (Fin 2 ⊕ ρ₂) S₂} (H₁ : L₁.Hermitian) (H₂ : L₂.Hermitian) {P₁ P₂ : PulseShape} {m₁ m₂ r₁ r₂ : ℝ} (m10 : 0 ≤ m₁) (m20 : 0 ≤ m₂)
    (q₁ : ∀ j s, ∑ i, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤ astray j * (m₁ * if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0))
    (q₂ : ∀ j s, ∑ i, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤ astray j * (m₂ * if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0))
    {A B : ℝ} (B0 : 0 ≤ B) (hL : (pairLasers L₁ L₂).Regular A B) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {a a' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)} (ha : (pairLasers L₁ L₂).Moves T s₀ s₁ a)
    (ha' : (pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a') {w₁ : Fin 2 ⊕ ρ₁ → ℝ} {w₂ : Fin 2 ⊕ ρ₂ → ℝ} {N θ : ℝ}
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hN : 0 ≤ N) (b1 : ∑ j, astray j * w₁ j ≤ α) (b2 : ∑ j, astray j * w₂ j ≤ α) (b3 : ∑ j, w₁ j ≤ β) (b4 : ∑ j, w₂ j ≤ β)
    (w20 : ∀ j, 0 ≤ w₂ j) (hw : ∀ s ∈ Icc s₀ s₁, ∀ j, ‖a' s j‖ ≤ N * (w₁ j.1 * w₂ j.2) + θ) (θ0 : 0 ≤ θ) :
    sizeOf₂ (a s₁ - a' s₁) ≤ sizeOf₂ (a s₀ - a' s₀) + B * (m₁ * P₁.duration + m₂ * P₂.duration) * (N * (α * β) + Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) * θ) := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = N * (α * β) + Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) * θ := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have cT : ∀ P s, Continuous (pulseTime P s) := fun P s => by unfold pulseTime; fun_prop
  -- the atoms in the wrong states
  have k1 : ∀ s ∈ Icc s₀ s₁, ∑ j, astray j.1 * ‖a' s j‖ ≤ Z := fun s hs => by
    calc _ ≤ ∑ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), (N * ((astray j.1 * w₁ j.1) * w₂ j.2) + θ) := Finset.sum_le_sum fun j _ => by
          have h1 := mul_le_mul_of_nonneg_left (hw s hs j) (astray_mem j.1).1
          have h2 := mul_le_of_le_one_left θ0 (astray_mem j.1).2
          linarith
      _ = N * ((∑ j, astray j * w₁ j) * ∑ j, w₂ j) + Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) * θ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]; simp
      _ ≤ Z := by
          rw [hZ]
          have := mul_le_mul b1 b4 (Finset.sum_nonneg fun j _ => w20 j) hα
          gcongr
  have k2 : ∀ s ∈ Icc s₀ s₁, ∑ j, astray j.2 * ‖a' s j‖ ≤ Z := fun s hs => by
    calc _ ≤ ∑ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), (N * (w₁ j.1 * (astray j.2 * w₂ j.2)) + θ) := Finset.sum_le_sum fun j _ => by
          have h1 := mul_le_mul_of_nonneg_left (hw s hs j) (astray_mem j.2).1
          have h2 := mul_le_of_le_one_left θ0 (astray_mem j.2).2
          linarith
      _ = N * ((∑ j, w₁ j) * ∑ j, astray j * w₂ j) + Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) * θ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]; simp
      _ ≤ Z := by
          rw [hZ, mul_comm α β]
          have := mul_le_mul b3 b2 (Finset.sum_nonneg fun j _ => mul_nonneg (astray_mem j).1 (w20 j)) hβ
          gcongr
  have key := sizeOf₂_sub_le (L' := pairLasers L₁.quiet L₂.quiet) hL (pairLasers_hermitian H₁ H₂) rfl rfl hs ha ha'
    (H := fun s => B * (m₁ * pulseTime P₁ r₁ s + m₂ * pulseTime P₂ r₂ s) * Z)
    (H' := fun s => B * (m₁ * (if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0) + m₂ * (if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0)) * Z)
    (((((cT _ _).const_mul _).add ((cT _ _).const_mul _)).const_mul _).mul_const _).continuousOn
    (fun s _ => ((((hasDerivWithinAt_pulseTime P₁ r₁ s).const_mul m₁).add ((hasDerivWithinAt_pulseTime P₂ r₂ s).const_mul m₂)).const_mul B).mul_const Z)
    (fun s hs => by
      rw [mul_assoc B]
      refine mul_le_mul_of_nonneg_left ?_ B0
      obtain ⟨i₁, hi₁⟩ : ∃ i : ℝ, i = m₁ * (if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0) := ⟨_, rfl⟩
      obtain ⟨i₂, hi₂⟩ : ∃ i : ℝ, i = m₂ * (if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0) := ⟨_, rfl⟩
      have i10 : 0 ≤ i₁ := by rw [hi₁]; positivity
      have i20 : 0 ≤ i₂ := by rw [hi₂]; positivity
      rw [← hi₁, ← hi₂]
      calc _ ≤ ∑ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), (astray j.1 * i₁ + astray j.2 * i₂) * ‖a' s j‖ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
            ((sum_pair_strength_le j s).trans (add_le_add (by rw [hi₁]; exact q₁ j.1 s) (by rw [hi₂]; exact q₂ j.2 s))) (norm_nonneg _)
        _ = i₁ * ∑ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), astray j.1 * ‖a' s j‖ + i₂ * ∑ j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), astray j.2 * ‖a' s j‖ := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ i₁ * Z + i₂ * Z := add_le_add (mul_le_mul_of_nonneg_left (k1 s (Ico_subset_Icc_self hs)) i10) (mul_le_mul_of_nonneg_left (k2 s (Ico_subset_Icc_self hs)) i20)
        _ = _ := by ring)
  refine key.trans (add_le_add_right ?_ _)
  rw [← hZ]
  have t1 := (pulseTime_mem P₁ r₁ s₁).2
  have t2 := (pulseTime_mem P₂ r₂ s₁).2
  have t3 := (pulseTime_mem P₁ r₁ s₀).1
  have t4 := (pulseTime_mem P₂ r₂ s₀).1
  have u1 : B * (m₁ * pulseTime P₁ r₁ s₁ + m₂ * pulseTime P₂ r₂ s₁) * Z ≤ B * (m₁ * P₁.duration + m₂ * P₂.duration) * Z := by gcongr
  have u2 : 0 ≤ B * (m₁ * pulseTime P₁ r₁ s₀ + m₂ * pulseTime P₂ r₂ s₀) * Z := by positivity
  linarith

end Ladders

end PhyslibColdAtoms.Scattering
