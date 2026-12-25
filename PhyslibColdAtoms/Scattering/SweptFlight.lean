/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.DerivedCounts
import PhyslibColdAtoms.Scattering.SweptLasers

/-!
# A pair in lasers whose phase wanders

## Overview

The two atoms of a pair fly through their mirror and splitting pulses as in `LadderFlight`, but the phase of each of the four pulses wanders. This file compares them with the pair that has the same start and
lasers without a wander.

## Key results

* `Wander` : how far the laser phases of the four pulses are off, as functions of time.
* `SweptFlight` : the flight of the pair. `exists_sweptFlight` and `SweptFlight.unique` : every start has exactly one.
* `SweptFlight.sizeOf₂_sub_le` : **a wander of at most `θ` moves at most the part `4 K θ` of the amplitude**, with the largest strength times the duration `K` of a pulse.
* `SweptFlight.abs_count_sub_le` : **each count changes by at most the part `8 K θ` of the pairs.**

## Hypotheses

Those of `LadderFlight`, without the constant laser phase. The bounds hold at every flight time and for any number of further rungs. They are of first order in `θ`.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. The four pulses -/

/-- The mirror pulse with the wander `ϑ` of the laser phase. -/
noncomputable def FlyingAtom.mirrorSwept {ρ : Type*} (A : FlyingAtom) (rung : ρ → ℤ) (ϑ : ℝ → ℝ) : Lasers (Fin 2 ⊕ ρ) Space3 :=
  swept (A.rungEnergy rung) rung A.mirror 0 A.mirrorProfile A.χ ϑ

/-- The splitting pulse with the laser phase `φ` and the wander `ϑ`. -/
noncomputable def FlyingAtom.splitSwept {ρ : Type*} (A : FlyingAtom) (rung : ρ → ℤ) (φ : ℝ) (ϑ : ℝ → ℝ) : Lasers (Fin 2 ⊕ ρ) Space3 :=
  swept (A.rungEnergy rung) rung A.split (A.mirror.duration + A.delay) A.splitProfile (φ + A.freq * A.delay) ϑ

/-- **How far the laser phases of the four pulses are off**, as functions of time. -/
structure Wander where
  mirror₁ : ℝ → ℝ
  mirror₂ : ℝ → ℝ
  split₁ : ℝ → ℝ
  split₂ : ℝ → ℝ

/-- The phases change continuously, and are off by at most `θ` during the pulses. -/
structure Wander.Within (W : Wander) (A₁ A₂ : FlyingAtom) (θ : ℝ) : Prop where
  cont : Continuous W.mirror₁ ∧ Continuous W.mirror₂ ∧ Continuous W.split₁ ∧ Continuous W.split₂
  mirror₁_le : ∀ s ∈ Ico (0 : ℝ) (0 + A₁.mirror.duration), |W.mirror₁ s| ≤ θ
  mirror₂_le : ∀ s ∈ Ico (0 : ℝ) (0 + A₂.mirror.duration), |W.mirror₂ s| ≤ θ
  split₁_le : ∀ s ∈ Ico (A₁.mirror.duration + A₁.delay) (A₁.mirror.duration + A₁.delay + A₁.split.duration), |W.split₁ s| ≤ θ
  split₂_le : ∀ s ∈ Ico (A₂.mirror.duration + A₂.delay) (A₂.mirror.duration + A₂.delay + A₂.split.duration), |W.split₂ s| ≤ θ

/-- **Laser frequencies that are off** by the functions `ν` of time, one for each pulse. Each laser has its right phase in the middle of its pulse. -/
noncomputable def Wander.ofFrequency (A₁ A₂ : FlyingAtom) (ν : Fin 4 → ℝ → ℝ) : Wander where
  mirror₁ := driftPhase (ν 0) (0 + A₁.mirror.duration / 2)
  mirror₂ := driftPhase (ν 1) (0 + A₂.mirror.duration / 2)
  split₁ := driftPhase (ν 2) (A₁.mirror.duration + A₁.delay + A₁.split.duration / 2)
  split₂ := driftPhase (ν 3) (A₂.mirror.duration + A₂.delay + A₂.split.duration / 2)

/-- **Frequencies that are off by at most `N`** in pulses that last at most `d` keep the phases within `N d/2`. -/
lemma Wander.ofFrequency_within {A₁ A₂ : FlyingAtom} {ν : Fin 4 → ℝ → ℝ} (cν : ∀ i, Continuous (ν i)) {N d : ℝ} (N0 : 0 ≤ N) (hν : ∀ i s, |ν i s| ≤ N) (d₁ : A₁.mirror.duration ≤ d)
    (d₂ : A₂.mirror.duration ≤ d) (d₃ : A₁.split.duration ≤ d) (d₄ : A₂.split.duration ≤ d) : (Wander.ofFrequency A₁ A₂ ν).Within A₁ A₂ (N * (d / 2)) := by
  have one : ∀ i (s₀ : ℝ) {T : ℝ}, T ≤ d → ∀ s ∈ Ico s₀ (s₀ + T), |driftPhase (ν i) (s₀ + T / 2) s| ≤ N * (d / 2) := fun i s₀ T hT s hs =>
    (abs_driftPhase_le (fun s _ => hν i s) ⟨hs.1, hs.2.le⟩).trans (mul_le_mul_of_nonneg_left (by linarith) N0)
  exact ⟨⟨continuous_driftPhase (cν 0) _, continuous_driftPhase (cν 1) _, continuous_driftPhase (cν 2) _, continuous_driftPhase (cν 3) _⟩, one 0 _ d₁, one 1 _ d₂, one 2 _ d₃, one 3 _ d₄⟩

/-! ## B. The flight -/

section Flight

variable {ρ₁ ρ₂ : Type*} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]

/-- **The two atoms of a pair fly through pulses whose laser phases wander.** -/
structure SweptFlight (A₁ A₂ : FlyingAtom) (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (W : Wander) (t σ ρ₀ ρ₁' φ₁ φ₂ : ℝ) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop where
  mirror : (pairLasers (A₁.mirrorSwept r₁ W.mirror₁) (A₂.mirrorSwept r₂ W.mirror₂)).Moves t 0 σ a
  split : (pairLasers (A₁.splitSwept r₁ φ₁ W.split₁) (A₂.splitSwept r₂ φ₂ W.split₂)).Moves (2 * t) ρ₀ ρ₁' b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (a σ n)

variable {A₁ A₂ : FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The strengths of a pair change alike for a step and for the step back. -/
lemma pair_symm {S₁ S₂ : Type*} {L₁ L₁' : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ L₂' : Lasers (Fin 2 ⊕ ρ₂) S₂} {s : ℝ} (h₁ : ∀ i j, ‖L₁.strength i j s - L₁'.strength i j s‖ = ‖L₁.strength j i s - L₁'.strength j i s‖)
    (h₂ : ∀ i j, ‖L₂.strength i j s - L₂'.strength i j s‖ = ‖L₂.strength j i s - L₂'.strength j i s‖) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
    ‖(pairLasers L₁ L₂).strength i j s - (pairLasers L₁' L₂').strength i j s‖ = ‖(pairLasers L₁ L₂).strength j i s - (pairLasers L₁' L₂').strength j i s‖ := by
  simp only [pairLasers]
  by_cases h : i.2 = j.2
  · simp only [ite_eq_left h, ite_eq_left h.symm]; exact h₁ _ _
  · by_cases h' : i.1 = j.1
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_left h', ite_eq_left h'.symm]; exact h₂ _ _
    · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), ite_eq_right h', ite_eq_right (Ne.symm h')]

/-- **Two lasers that are nearly alike in a pulse** from the time `s₀` on: at each rung their strengths differ by at most `θ m`. -/
structure Lasers.Near {S ι : Type*} [Fintype ι] (L L' : Lasers ι S) (P : PulseShape) (s₀ θ m : ℝ) : Prop where
  energy : L'.energy = L.energy
  profile : L'.profile = L.profile
  hermitian : L.Hermitian
  hermitian' : L'.Hermitian
  nonneg : 0 ≤ m
  col : ∀ j s, ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ θ * (m * if s ∈ Ico s₀ (s₀ + P.duration) then 1 else 0)
  symm : ∀ i j s, ‖L.strength i j s - L'.strength i j s‖ = ‖L.strength j i s - L'.strength j i s‖

omit [DecidableEq ρ₁] in
lemma swept_near {S : Type*} (energy : Fin 2 ⊕ ρ₁ → S → ℝ) (hr : Function.Injective (rungs r₁)) {P : PulseShape} {m m' θ s₀ : ℝ} (G : Gentle P m m') (g : S → ℝ) (φ : ℝ) {ϑ : ℝ → ℝ}
    (hϑ : ∀ s ∈ Ico s₀ (s₀ + P.duration), |ϑ s| ≤ θ) : (swept energy r₁ P s₀ g φ ϑ).Near (ladder energy r₁ P s₀ g φ) P s₀ θ m :=
  ⟨rfl, rfl, swept_hermitian, ladder_hermitian, G.nonneg, sum_swept_le hr G hϑ, swept_symm⟩

/-- One pulse on each atom of a pair, for two choices of the lasers that are nearly alike. -/
lemma pair_pulse_sub_le {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {L₁ L₁' : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ L₂' : Lasers (Fin 2 ⊕ ρ₂) S₂}
    {P₁ P₂ : PulseShape} {m₁ m₂ s₁ s₂ θ : ℝ} (n₁ : L₁.Near L₁' P₁ s₁ θ m₁) (n₂ : L₂.Near L₂' P₂ s₂ θ m₂) (θ0 : 0 ≤ θ)
    {A : ℝ} (B0 : 0 ≤ B) (hR : (pairLasers L₁ L₂).Regular A B) (hR' : (pairLasers L₁' L₂').Regular A B) {T u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    {a a' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)} (ha : (pairLasers L₁ L₂).Moves T u₀ u₁ a) (ha' : (pairLasers L₁' L₂').Moves T u₀ u₁ a')
    (k₁ : B * (m₁ * P₁.duration) ≤ K) (k₂ : B * (m₂ * P₂.duration) ≤ K) : sizeOf₂ (a u₁ - a' u₁) ≤ sizeOf₂ (a u₀ - a' u₀) + 2 * K * θ * sizeOf₂ (a' u₀) := by
  have m0 := n₁.nonneg
  have m0' := n₂.nonneg
  have cT : ∀ P s, Continuous (pulseTime P s) := fun P s => by unfold pulseTime; fun_prop
  have col : ∀ s (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∑ i, ‖(pairLasers L₁ L₂).strength i j s - (pairLasers L₁' L₂').strength i j s‖ ≤
      θ * (m₁ * if s ∈ Ico s₁ (s₁ + P₁.duration) then 1 else 0) + θ * (m₂ * if s ∈ Ico s₂ (s₂ + P₂.duration) then 1 else 0) := fun s j =>
    (sum_pair_strength_le j s).trans (add_le_add (n₁.col j.1 s) (n₂.col j.2 s))
  have k := sizeOf₂_lasers_le (H := fun s => θ * (m₁ * pulseTime P₁ s₁ s) + θ * (m₂ * pulseTime P₂ s₂ s)) B0 hR (pairLasers_hermitian n₁.hermitian n₂.hermitian) hR'
    (pairLasers_hermitian n₁.hermitian' n₂.hermitian') (by unfold pairLasers; simp only [n₁.energy, n₂.energy]) (by unfold pairLasers; simp only [n₁.profile, n₂.profile]) hu ha ha' (fun s => by positivity)
    ((((cT P₁ s₁).const_mul _).const_mul _).add (((cT P₂ s₂).const_mul _).const_mul _)).continuousOn
    (fun s _ => (((hasDerivWithinAt_pulseTime P₁ s₁ s).const_mul m₁).const_mul θ).add (((hasDerivWithinAt_pulseTime P₂ s₂ s).const_mul m₂).const_mul θ))
    (fun s i => (le_of_eq (Finset.sum_congr rfl fun j _ => pair_symm (fun i j => n₁.symm i j s) (fun i j => n₂.symm i j s) i j)).trans (col s i)) col
  refine k.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) _)
  have t1 := (pulseTime_mem P₁ s₁ u₁).2; have t1' := (pulseTime_mem P₁ s₁ u₀).1
  have t2 := (pulseTime_mem P₂ s₂ u₁).2; have t2' := (pulseTime_mem P₂ s₂ u₀).1
  calc _ = θ * (B * (m₁ * (pulseTime P₁ s₁ u₁ - pulseTime P₁ s₁ u₀)) + B * (m₂ * (pulseTime P₂ s₂ u₁ - pulseTime P₂ s₂ u₀))) := by ring
    _ ≤ θ * (B * (m₁ * P₁.duration) + B * (m₂ * P₂.duration)) := by gcongr <;> linarith
    _ ≤ θ * (K + K) := by gcongr
    _ = _ := by ring

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The lasers with a wander are regular, with the bounds of those without one. -/
lemma sweeps_regular (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ) (W : Wander) : ∃ M, 0 ≤ M ∧
    ((pairLasers (A₁.mirrorSwept r₁ W.mirror₁) (A₂.mirrorSwept r₂ W.mirror₂)).Regular M B ∧ (pairLasers (A₁.splitSwept r₁ φ₁ W.split₁) (A₂.splitSwept r₂ φ₂ W.split₂)).Regular M B) ∧
      (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Regular M B ∧ (pairLasers (A₁.splitLadder r₁ φ₁) (A₂.splitLadder r₂ φ₂)).Regular M B := by
  obtain ⟨a1, a1', q1⟩ := ladder_regular (rung := r₁) (P := A₁.mirror) (s₀ := 0) (φ := A₁.χ) (A₁.continuous_rungEnergy r₁) A₁.continuous_mirrorProfile A₁.mirrorProfile_nonneg (B := B)
    (fun v => c₁.mirror_le _)
  obtain ⟨a2, a2', q2⟩ := ladder_regular (rung := r₂) (P := A₂.mirror) (s₀ := 0) (φ := A₂.χ) (A₂.continuous_rungEnergy r₂) A₂.continuous_mirrorProfile A₂.mirrorProfile_nonneg (B := B)
    (fun v => c₂.mirror_le _)
  obtain ⟨a3, a3', q3⟩ := ladder_regular (rung := r₁) (P := A₁.split) (s₀ := A₁.mirror.duration + A₁.delay) (φ := φ₁ + A₁.freq * A₁.delay) (A₁.continuous_rungEnergy r₁)
    A₁.continuous_splitProfile A₁.splitProfile_nonneg (B := B) (fun v => c₁.split_le _)
  obtain ⟨a4, a4', q4⟩ := ladder_regular (rung := r₂) (P := A₂.split) (s₀ := A₂.mirror.duration + A₂.delay) (φ := φ₂ + A₂.freq * A₂.delay) (A₂.continuous_rungEnergy r₂)
    A₂.continuous_splitProfile A₂.splitProfile_nonneg (B := B) (fun v => c₂.split_le _)
  have M0 : 0 ≤ a1 + a2 + a3 + a4 := by positivity
  have r1 := q1.mono (show a1 ≤ a1 + a2 + a3 + a4 by linarith) le_rfl
  have r2 := q2.mono (show a2 ≤ a1 + a2 + a3 + a4 by linarith) le_rfl
  have r3 := q3.mono (show a3 ≤ a1 + a2 + a3 + a4 by linarith) le_rfl
  have r4 := q4.mono (show a4 ≤ a1 + a2 + a3 + a4 by linarith) le_rfl
  exact ⟨a1 + a2 + a3 + a4, M0, ⟨pairLasers_regular M0 (swept_regular r1) (swept_regular r2), pairLasers_regular M0 (swept_regular r3) (swept_regular r4)⟩,
    pairLasers_regular M0 r1 r2, pairLasers_regular M0 r3 r4⟩

/-- **Every start has a flight through lasers whose phase wanders.** -/
theorem exists_sweptFlight (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {W : Wander} {θ : ℝ} (hW : W.Within A₁ A₂ θ) (t : ℝ) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
    (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : ∃ a b, SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = x := by
  obtain ⟨_, _, ⟨P1, P2⟩, -⟩ := sweeps_regular c₁ c₂ φ₁ φ₂ W
  obtain ⟨a, ha, a0⟩ := Lasers.solvable P1 (switched_pair (switched_swept hW.cont.1) (switched_swept hW.cont.2.1)) t hσ x
  obtain ⟨b, hb, b0⟩ := Lasers.solvable P2 (switched_pair (switched_swept hW.cont.2.2.1) (switched_swept hW.cont.2.2.2)) (2 * t) hρ
    (fun n => mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (a σ n))
  exact ⟨a, b, ⟨ha, hb, fun n => congrFun b0 n⟩, a0⟩

/-- **It has only one.** -/
theorem SweptFlight.unique (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {W : Wander} {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ)
    {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)} (h : SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b)
    (h' : SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a' b') (h0 : a 0 = a' 0) : (∀ s ∈ Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Icc ρ₀ ρ', b s = b' s := by
  obtain ⟨M, M0, ⟨P1, P2⟩, -⟩ := sweeps_regular c₁ c₂ φ₁ φ₂ W
  have k := h.mirror.unique P1 M0 h'.mirror h0
  refine ⟨k, h.split.unique P2 M0 h'.split (funext fun n => ?_)⟩
  rw [h.flight, h'.flight, k σ ⟨hσ, le_rfl⟩]

section Compare

variable {W : Wander} {θ t σ ρ₀ ρ' φ₁ φ₂ : ℝ} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}

/-- **What a wander of the laser phases does to a pair.** The pair with the wander `W`, at most `θ` during the pulses, and the one without a wander start alike. After both pulses their amplitudes differ by
at most the part `4 K θ` of the whole. -/
theorem SweptFlight.sizeOf₂_sub_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (θ0 : 0 ≤ θ) (hW : W.Within A₁ A₂ θ) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
    (h : SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b) (h' : LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b') (same : a 0 = a' 0) :
    sizeOf₂ (b ρ' - b' ρ') ≤ 4 * K * θ * sizeOf₂ (a' 0) ∧ sizeOf₂ (b ρ') ≤ sizeOf₂ (a' 0) ∧ sizeOf₂ (b' ρ') ≤ sizeOf₂ (a' 0) := by
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  obtain ⟨m₁, m₁', gm₁, -, em₁⟩ := c₁.mirror
  obtain ⟨m₂, m₂', gm₂, -, em₂⟩ := c₂.mirror
  obtain ⟨n₁, n₁', gn₁, -, en₁⟩ := c₁.split
  obtain ⟨n₂, n₂', gn₂, -, en₂⟩ := c₂.split
  have K0 : 0 ≤ K := le_trans (mul_nonneg B0 (mul_nonneg gm₁.nonneg A₁.mirror.duration_nonneg)) em₁
  obtain ⟨M, M0, ⟨P1, P2⟩, P3, P4⟩ := sweeps_regular c₁ c₂ φ₁ φ₂ W
  have i₁ := rungs_injective c₁.inj c₁.ne
  have i₂ := rungs_injective c₂.inj c₂.ne
  have turn : ∀ x y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), (∀ n, y n = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (x n)) →
      sizeOf₂ y = sizeOf₂ x := fun x y e => by
    rw [show y = _ from funext e]
    exact sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy j κ)) (fun j => ((P3.energy j).measurable.const_mul _).neg) _
  have q₁ : (A₁.mirrorSwept r₁ W.mirror₁).Near (A₁.mirrorLadder r₁) A₁.mirror 0 θ m₁ := swept_near _ i₁ gm₁ _ _ hW.mirror₁_le
  have q₂ : (A₂.mirrorSwept r₂ W.mirror₂).Near (A₂.mirrorLadder r₂) A₂.mirror 0 θ m₂ := swept_near _ i₂ gm₂ _ _ hW.mirror₂_le
  have q₃ : (A₁.splitSwept r₁ φ₁ W.split₁).Near (A₁.splitLadder r₁ φ₁) A₁.split (A₁.mirror.duration + A₁.delay) θ n₁ := swept_near _ i₁ gn₁ _ _ hW.split₁_le
  have q₄ : (A₂.splitSwept r₂ φ₂ W.split₂).Near (A₂.splitLadder r₂ φ₂) A₂.split (A₂.mirror.duration + A₂.delay) θ n₂ := swept_near _ i₂ gn₂ _ _ hW.split₂_le
  have s1 := pair_pulse_sub_le q₁ q₂ θ0 B0 P1 P3 hσ h.mirror h'.mirror em₁ em₂
  have s2 := pair_pulse_sub_le q₃ q₄ θ0 B0 P2 P4 hρ h.split h'.split en₁ en₂
  have H1 := pairLasers_hermitian q₁.hermitian q₂.hermitian
  have H2 := pairLasers_hermitian q₃.hermitian q₄.hermitian
  have H3 := pairLasers_hermitian q₁.hermitian' q₂.hermitian'
  have H4 := pairLasers_hermitian q₃.hermitian' q₄.hermitian'
  have z1 : sizeOf₂ (a 0 - a' 0) = 0 := by rw [same, sub_self]; simp [sizeOf₂]
  have z2 : sizeOf₂ (b ρ₀ - b' ρ₀) = sizeOf₂ (a σ - a' σ) := turn _ _ fun n => by rw [Pi.sub_apply, Pi.sub_apply, map_sub, h.flight, h'.flight]
  have n1 := h'.mirror.sizeOf₂_le P3 H3 (right_mem_Icc.2 hσ)
  have n2 := h'.split.sizeOf₂_le P4 H4 (right_mem_Icc.2 hρ)
  have n3 := h.mirror.sizeOf₂_le P1 H1 (right_mem_Icc.2 hσ)
  have n4 := h.split.sizeOf₂_le P2 H2 (right_mem_Icc.2 hρ)
  rw [turn _ _ h'.flight] at n2 s2
  rw [turn _ _ h.flight] at n4
  rw [same] at n3
  rw [z1, zero_add] at s1
  rw [z2] at s2
  refine ⟨?_, n4.trans n3, n2.trans n1⟩
  have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2 * K * θ by positivity)
  linarith

/-- **Each count changes by at most the part `8 K θ`** of the pairs that start. -/
theorem SweptFlight.abs_count_sub_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (θ0 : 0 ≤ θ) (hW : W.Within A₁ A₂ θ) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
    (h : SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b) (h' : LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b') (same : a 0 = a' 0) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D)
    (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : |countIn D (b ρ' j) - countIn D (b' ρ' j)| ≤ 2 * (4 * K * θ) * sizeOf₂ (a' 0) ^ 2 := by
  obtain ⟨l1, l2, l3⟩ := h.sizeOf₂_sub_le c₁ c₂ θ0 hW hσ hρ h' same
  have A0 : 0 ≤ sizeOf₂ (a' 0) := Real.sqrt_nonneg _
  have g1 : ‖b ρ' j - b' ρ' j‖ ≤ 4 * K * θ * sizeOf₂ (a' 0) := (norm_le_sizeOf₂ (b ρ' - b' ρ') j).trans l1
  have g2 : ‖b ρ' j‖ + ‖b' ρ' j‖ ≤ sizeOf₂ (a' 0) + sizeOf₂ (a' 0) := add_le_add ((norm_le_sizeOf₂ _ j).trans l2) ((norm_le_sizeOf₂ _ j).trans l3)
  refine (abs_countIn_sub_le mD _ _).trans ((mul_le_mul g1 g2 (by positivity) ((norm_nonneg _).trans g1)).trans_eq ?_)
  ring

end Compare

end Flight

end PhyslibColdAtoms.Scattering
