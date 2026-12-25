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

* `sizeOf₂_loud_le` : the push that quiet lasers leave out, in the mean square. It doesn't grow with the number of rungs.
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

/-- The atoms of a pair in states where one of the two, `one`, is astray. -/
noncomputable def onlyAstray {S ι ρ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (one : ι → Fin 2 ⊕ ρ) (a : ι → Packet S) (j : ι) :
    Packet S := ((astray (one j) : ℝ) : ℂ) • a j

lemma norm_onlyAstray {S ι ρ : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (one : ι → Fin 2 ⊕ ρ) (a : ι → Packet S) (j : ι) :
    ‖onlyAstray one a j‖ = astray (one j) * ‖a j‖ := by
  rw [onlyAstray, norm_smul, Complex.norm_real, Real.norm_of_nonneg (astray_mem _).1]

omit [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁] [DecidableEq ρ₁] in
/-- The same for the ways into one state. -/
lemma sum_quiet_le' {energy : Fin 2 ⊕ ρ₁ → S₁ → ℝ} {rung : ρ₁ → ℤ} (hr : Function.Injective (rungs rung)) {P : PulseShape} {m m' : ℝ} (hP : Gentle P m m') (s₀ : ℝ) (g : S₁ → ℝ) (φ : ℝ)
    (i : Fin 2 ⊕ ρ₁) (s : ℝ) : ∑ j, ‖(ladder energy rung P s₀ g φ).strength i j s - (ladder energy rung P s₀ g φ).quiet.strength i j s‖ ≤ m * if s ∈ Ico s₀ (s₀ + P.duration) then 1 else 0 := by
  have h1 := sum_norm_hop_le hr φ (rungs rung i)
  have e : ∀ j, ‖(ladder energy rung P s₀ g φ).strength i j s - (ladder energy rung P s₀ g φ).quiet.strength i j s‖ ≤
      ‖hop φ (rungs rung j) (rungs rung i)‖ * ‖(((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℝ) : ℂ)‖ := fun j => by
    rcases j with a | q
    · simp only [Lasers.quiet, Sum.elim_inl, sub_self, norm_zero]; positivity
    · simp only [Lasers.quiet, Sum.elim_inr, sub_zero, ladder, norm_mul]
      rw [← conj_hop, RCLike.norm_conj]
  refine (Finset.sum_le_sum fun j _ => e j).trans ?_
  rw [← Finset.sum_mul]
  split_ifs with h
  · have h2 := hP.le (s - s₀) ⟨by linarith [h.1], by linarith [h.2]⟩
    have h3 := P.nonneg (s - s₀)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc _ ≤ 2 * (P.strength (s - s₀) / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ m * 1 := by linarith
  · simp

/-- The push that quiet lasers leave out, in the mean square. It acts only on the atoms that are astray. -/
lemma sizeOf₂_loud_le {L₁ : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ : Lasers (Fin 2 ⊕ ρ₂) S₂} {A B : ℝ} (B0 : 0 ≤ B) (hL : (pairLasers L₁ L₂).Regular A B) (T : ℝ) {s c₁ c₂ : ℝ} (c10 : 0 ≤ c₁) (c20 : 0 ≤ c₂)
    (col₁ : ∀ j, ∑ i, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤ c₁) (row₁ : ∀ i, ∑ j, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤ c₁)
    (col₂ : ∀ j, ∑ i, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤ c₂) (row₂ : ∀ i, ∑ j, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤ c₂)
    (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)) :
    sizeOf₂ ((pairLasers L₁ L₂).push T s x - (pairLasers L₁.quiet L₂.quiet).push T s x) ≤ B * (c₁ * sizeOf₂ (onlyAstray Prod.fst x) + c₂ * sizeOf₂ (onlyAstray Prod.snd x)) := by
  obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Fin 2 ⊕ ρ₁ → Fin 2 ⊕ ρ₁ → ℝ, d₁ = fun i j => ‖L₁.strength i j s - L₁.quiet.strength i j s‖ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ d₂ : Fin 2 ⊕ ρ₂ → Fin 2 ⊕ ρ₂ → ℝ, d₂ = fun i j => ‖L₂.strength i j s - L₂.quiet.strength i j s‖ := ⟨_, rfl⟩
  have a₁ : ∀ i j, d₁ i j = d₁ i j * astray j := fun i j => by rcases j with j | j <;> simp [hd₁, Lasers.quiet, astray]
  have a₂ : ∀ i j, d₂ i j = d₂ i j * astray j := fun i j => by rcases j with j | j <;> simp [hd₂, Lasers.quiet, astray]
  have d10 : ∀ i j, 0 ≤ d₁ i j := fun i j => by rw [hd₁]; exact norm_nonneg _
  have d20 : ∀ i j, 0 ≤ d₂ i j := fun i j => by rw [hd₂]; exact norm_nonneg _
  have m : ∀ i, Measurable fun κ => s * (pairLasers L₁ L₂).energy i κ := fun i => (hL.energy i).measurable.const_mul s
  have one : ∀ i j, ‖(pairLasers L₁ L₂).strength i j s - (pairLasers L₁.quiet L₂.quiet).strength i j s‖ ≤ (if i.2 = j.2 then d₁ i.1 j.1 else 0) + if i.1 = j.1 then d₂ i.2 j.2 else 0 := fun i j => by
    simp only [pairLasers, hd₁, hd₂]
    by_cases a : i.2 = j.2 <;> by_cases b : i.1 = j.1 <;> simp [a, b]
  have push : ∀ i, ‖((pairLasers L₁ L₂).push T s x - (pairLasers L₁.quiet L₂.quiet).push T s x) i‖ ≤
      ∑ j, (if i.2 = j.2 then d₁ i.1 j.1 else 0) * (B * ‖onlyAstray Prod.fst x j‖) + ∑ j, (if i.1 = j.1 then d₂ i.2 j.2 else 0) * (B * ‖onlyAstray Prod.snd x j‖) := fun i => by
    rw [Pi.sub_apply, Lasers.push, Lasers.push, show (pairLasers L₁.quiet L₂.quiet).energy = (pairLasers L₁ L₂).energy from rfl,
      show (pairLasers L₁.quiet L₂.quiet).profile = (pairLasers L₁ L₂).profile from rfl, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_neg, Complex.norm_I, one_mul, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_smul, norm_smul, norm_mult_ph (m i)]
    have k1 : ‖atPlace ((pairLasers L₁ L₂).profile i j) T (mult (fun κ => ph (-(s * (pairLasers L₁ L₂).energy j κ))) (x j))‖ ≤ B * ‖x j‖ :=
      (norm_atPlace_le (hL.profile i j).measurable (hL.profile_le i j) T _).trans_eq (by rw [norm_mult_ph (θ := fun κ => -(s * (pairLasers L₁ L₂).energy j κ)) (m j).neg])
    refine (mul_le_mul (one i j) k1 (norm_nonneg _) (by have := d10 i.1 j.1; have := d20 i.2 j.2; positivity)).trans_eq ?_
    rw [norm_onlyAstray, norm_onlyAstray, add_mul]
    congr 1
    · split_ifs
      · nth_rw 1 [a₁]; ring
      · simp
    · split_ifs
      · nth_rw 1 [a₂]; ring
      · simp
  have t : ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ) (C : ℝ) (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)), (∀ i j, 0 ≤ c i j) → 0 ≤ C → (∀ i, ∑ j, c i j ≤ C) →
      (∀ j, ∑ i, c i j ≤ C) → Real.sqrt (∑ i, (∑ j, c i j * (B * ‖y j‖)) ^ 2) ≤ B * (C * sizeOf₂ y) := fun c C y h1 h2 h3 h4 => by
    refine (sqrt_sum_sq_le h1 h3 h4 h2 _).trans_eq ?_
    simp only [mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq B0, sizeOf₂]; ring
  calc _ ≤ Real.sqrt (∑ i : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂), (∑ j, (if i.2 = j.2 then d₁ i.1 j.1 else 0) * (B * ‖onlyAstray Prod.fst x j‖) +
        ∑ j, (if i.1 = j.1 then d₂ i.2 j.2 else 0) * (B * ‖onlyAstray Prod.snd x j‖)) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (push i) 2)
    _ ≤ B * (c₁ * sizeOf₂ (onlyAstray Prod.fst x)) + B * (c₂ * sizeOf₂ (onlyAstray Prod.snd x)) := by
        refine sqrt_sum_add_sq_le.trans (add_le_add (t _ c₁ _ (fun i j => ?_) c10 (fun i => ?_) fun j => ?_) (t _ c₂ _ (fun i j => ?_) c20 (fun i => ?_) fun j => ?_))
        · have := d10 i.1 j.1; positivity
        · rw [Fintype.sum_prod_type]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rw [hd₁]; exact row₁ i.1
        · rw [Fintype.sum_prod_type]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rw [hd₁]; exact col₁ j.1
        · have := d20 i.2 j.2; positivity
        · rw [Fintype.sum_prod_type_right]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]; rw [hd₂]; exact row₂ i.2
        · rw [Fintype.sum_prod_type_right]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rw [hd₂]; exact col₂ j.2
    _ = _ := by ring

/-- **What the wrong states cost in one pulse.** `a` solves the equation of motion with the real lasers and `a'` with the quiet ones. The part of `a'` with the first atom astray, and the part with the second
atom astray, are at most `Z` in size. -/
theorem ladder_pulse_le {L₁ : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ : Lasers (Fin 2 ⊕ ρ₂) S₂} (H₁ : L₁.Hermitian) (H₂ : L₂.Hermitian) {P₁ P₂ : PulseShape} {m₁ m₂ r₁ r₂ : ℝ} (m10 : 0 ≤ m₁) (m20 : 0 ≤ m₂)
    (col₁ : ∀ j s, ∑ i, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤ astray j * (m₁ * if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0))
    (row₁ : ∀ i s, ∑ j, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤ m₁ * if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0)
    (col₂ : ∀ j s, ∑ i, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤ astray j * (m₂ * if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0))
    (row₂ : ∀ i s, ∑ j, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤ m₂ * if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0)
    {A B : ℝ} (B0 : 0 ≤ B) (hL : (pairLasers L₁ L₂).Regular A B) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    {a a' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)} (ha : (pairLasers L₁ L₂).Moves T s₀ s₁ a)
    (ha' : (pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a') {Z : ℝ} (Z0 : 0 ≤ Z)
    (z₁ : ∀ s ∈ Icc s₀ s₁, sizeOf₂ (onlyAstray Prod.fst (a' s)) ≤ Z) (z₂ : ∀ s ∈ Icc s₀ s₁, sizeOf₂ (onlyAstray Prod.snd (a' s)) ≤ Z) :
    sizeOf₂ (a s₁ - a' s₁) ≤ sizeOf₂ (a s₀ - a' s₀) + B * (m₁ * P₁.duration + m₂ * P₂.duration) * Z := by
  have cT : ∀ P s, Continuous (pulseTime P s) := fun P s => by unfold pulseTime; fun_prop
  have key := sizeOf₂_le (d := fun s => a s - a' s) (e := fun s => (pairLasers L₁ L₂).push T s (a' s) - (pairLasers L₁.quiet L₂.quiet).push T s (a' s)) (T := T) hL
    (pairLasers_hermitian H₁ H₂) hs (ha.cont.sub ha'.cont) (fun s hs => by
      refine ((ha.deriv s hs).sub (ha'.deriv s hs)).congr_deriv ?_
      rw [← Lasers.push_sub]; abel)
    (H := fun s => B * (m₁ * pulseTime P₁ r₁ s + m₂ * pulseTime P₂ r₂ s) * Z)
    (H' := fun s => B * (m₁ * (if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0) + m₂ * (if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0)) * Z)
    (((((cT _ _).const_mul _).add ((cT _ _).const_mul _)).const_mul _).mul_const _).continuousOn
    (fun s _ => ((((hasDerivWithinAt_pulseTime P₁ r₁ s).const_mul m₁).add ((hasDerivWithinAt_pulseTime P₂ r₂ s).const_mul m₂)).const_mul B).mul_const Z)
    (fun s hs => by
      obtain ⟨i₁, hi₁⟩ : ∃ i : ℝ, i = m₁ * (if s ∈ Ico r₁ (r₁ + P₁.duration) then 1 else 0) := ⟨_, rfl⟩
      obtain ⟨i₂, hi₂⟩ : ∃ i : ℝ, i = m₂ * (if s ∈ Ico r₂ (r₂ + P₂.duration) then 1 else 0) := ⟨_, rfl⟩
      have i10 : 0 ≤ i₁ := by rw [hi₁]; positivity
      have i20 : 0 ≤ i₂ := by rw [hi₂]; positivity
      have k := sizeOf₂_loud_le B0 hL T i10 i20 (fun j => (col₁ j s).trans (by rw [← hi₁]; exact mul_le_of_le_one_left i10 (astray_mem j).2)) (fun i => (row₁ i s).trans_eq hi₁.symm)
        (fun j => (col₂ j s).trans (by rw [← hi₂]; exact mul_le_of_le_one_left i20 (astray_mem j).2)) (fun i => (row₂ i s).trans_eq hi₂.symm) (a' s)
      have hs' := Ico_subset_Icc_self hs
      rw [← hi₁, ← hi₂]
      refine k.trans ?_
      calc _ ≤ B * (i₁ * Z + i₂ * Z) := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (z₁ s hs') i10) (mul_le_mul_of_nonneg_left (z₂ s hs') i20)) B0
        _ = _ := by ring)
  refine key.trans (add_le_add_right ?_ _)
  have t1 := (pulseTime_mem P₁ r₁ s₁).2
  have t2 := (pulseTime_mem P₂ r₂ s₁).2
  have t3 := (pulseTime_mem P₁ r₁ s₀).1
  have t4 := (pulseTime_mem P₂ r₂ s₀).1
  have u1 : B * (m₁ * pulseTime P₁ r₁ s₁ + m₂ * pulseTime P₂ r₂ s₁) * Z ≤ B * (m₁ * P₁.duration + m₂ * P₂.duration) * Z := by gcongr
  have u2 : 0 ≤ B * (m₁ * pulseTime P₁ r₁ s₀ + m₂ * pulseTime P₂ r₂ s₀) * Z := by positivity
  linarith

end Ladders

end PhyslibColdAtoms.Scattering
