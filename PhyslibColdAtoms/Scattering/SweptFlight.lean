/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.SweptLasers

/-!
# A pair in lasers whose phase wanders

## Overview

The two atoms of a pair fly through their mirror and splitting pulses as in `LadderFlight`, but the phase of each of the four pulses wanders. This file compares them with the pair that has the same start and
lasers without a wander.

## Key results

* `Wander` : how far the laser phases of the four pulses are off, as functions of time.
* `SweptFlight` : the flight of the pair. `exists_sweptFlight` and `SweptFlight.unique` : every start has exactly one.
* `SweptFlight.sizeOf₂_sub_le` : **the wander moves at most the part `4 B Y` of the amplitude**, for beams of the relative strength `B` and pulses with `∫ Ω|ϑ| ≤ Y`.

## Hypotheses

Those of `LadderFlight`, without the constant laser phase. The bounds hold at every flight time and for any number of further rungs. They are of first order in the wander.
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

/-- The phases change continuously, and the area `∫ Ω|ϑ|` of each pulse with its wander is at most `Y`. -/
structure Wander.Within (W : Wander) (A₁ A₂ : FlyingAtom) (Y : ℝ) : Prop where
  cont : Continuous W.mirror₁ ∧ Continuous W.mirror₂ ∧ Continuous W.split₁ ∧ Continuous W.split₂
  mirror₁_le : wanderArea A₁.mirror 0 W.mirror₁ ≤ Y
  mirror₂_le : wanderArea A₂.mirror 0 W.mirror₂ ≤ Y
  split₁_le : wanderArea A₁.split (A₁.mirror.duration + A₁.delay) W.split₁ ≤ Y
  split₂_le : wanderArea A₂.split (A₂.mirror.duration + A₂.delay) W.split₂ ≤ Y

/-- **Laser frequencies that are off** by the functions `ν` of time, one for each pulse. Each laser has its right phase in the middle of its pulse. -/
noncomputable def Wander.ofFrequency (A₁ A₂ : FlyingAtom) (ν : Fin 4 → ℝ → ℝ) : Wander where
  mirror₁ := driftPhase (ν 0) (0 + A₁.mirror.duration / 2)
  mirror₂ := driftPhase (ν 1) (0 + A₂.mirror.duration / 2)
  split₁ := driftPhase (ν 2) (A₁.mirror.duration + A₁.delay + A₁.split.duration / 2)
  split₂ := driftPhase (ν 3) (A₂.mirror.duration + A₂.delay + A₂.split.duration / 2)

/-- **Frequencies that are off by at most `N`** in pulses that last at most `d` and have at most the Rabi frequency `m`. -/
lemma Wander.ofFrequency_within {A₁ A₂ : FlyingAtom} {ν : Fin 4 → ℝ → ℝ} (cν : ∀ i, Continuous (ν i)) {N d m m' : ℝ} (N0 : 0 ≤ N) (hν : ∀ i s, |ν i s| ≤ N)
    (h₁ : Gentle A₁.mirror m m') (h₂ : Gentle A₂.mirror m m') (h₃ : Gentle A₁.split m m') (h₄ : Gentle A₂.split m m')
    (d₁ : A₁.mirror.duration ≤ d) (d₂ : A₂.mirror.duration ≤ d) (d₃ : A₁.split.duration ≤ d) (d₄ : A₂.split.duration ≤ d) : (Wander.ofFrequency A₁ A₂ ν).Within A₁ A₂ (m * d * (N * d / 4)) := by
  have one : ∀ i (s₀ : ℝ) {P : PulseShape}, Gentle P m m' → P.duration ≤ d → wanderArea P s₀ (driftPhase (ν i) (s₀ + P.duration / 2)) ≤ m * d * (N * d / 4) := fun i s₀ P hP hd => by
    have m0 := hP.nonneg
    have d0 := P.duration_nonneg
    have d0' := d0.trans hd
    refine (wanderArea_drift_le hP (cν i) fun s _ => hν i s).trans ?_
    gcongr
  exact ⟨⟨continuous_driftPhase (cν 0) _, continuous_driftPhase (cν 1) _, continuous_driftPhase (cν 2) _, continuous_driftPhase (cν 3) _⟩, one 0 _ h₁ d₁, one 1 _ h₂ d₂, one 2 _ h₃ d₃, one 3 _ h₄ d₄⟩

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

/-- **Two lasers that are nearly alike**: at each rung their strengths differ by at most `w` at each time, and by at most `Y` in all. -/
structure Lasers.Near {S ι : Type*} [Fintype ι] (L L' : Lasers ι S) (w : ℝ → ℝ) (Y : ℝ) : Prop where
  energy : L'.energy = L.energy
  profile : L'.profile = L.profile
  hermitian : L.Hermitian
  hermitian' : L'.Hermitian
  nonneg : ∀ s, 0 ≤ w s
  col : ∀ j s, ∑ i, ‖L.strength i j s - L'.strength i j s‖ ≤ w s
  symm : ∀ i j s, ‖L.strength i j s - L'.strength i j s‖ = ‖L.strength j i s - L'.strength j i s‖
  area : ∃ H : ℝ → ℝ, Continuous H ∧ (∀ s, HasDerivWithinAt H (w s) (Ici s) s) ∧ ∀ u₀ u₁, H u₁ - H u₀ ≤ Y

omit [DecidableEq ρ₁] in
lemma swept_near {S : Type*} (energy : Fin 2 ⊕ ρ₁ → S → ℝ) (hr : Function.Injective (rungs r₁)) {P : PulseShape} {s₀ Y : ℝ} (g : S → ℝ) (φ : ℝ) {ϑ : ℝ → ℝ} (cϑ : Continuous ϑ)
    (hϑ : wanderArea P s₀ ϑ ≤ Y) : (swept energy r₁ P s₀ g φ ϑ).Near (ladder energy r₁ P s₀ g φ) (fun s => if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) * |ϑ s| else 0) Y := by
  obtain ⟨H, h1, h2, h3⟩ := exists_partial_area (P := P) (s₀ := s₀) cϑ
  exact ⟨rfl, rfl, swept_hermitian, ladder_hermitian, fun s => by have := P.nonneg (s - s₀); positivity, sum_swept_le hr, swept_symm, H, h1, h2, fun u₀ u₁ => (h3 u₀ u₁).trans hϑ⟩

/-- One pulse on each atom of a pair, for two choices of the lasers that are nearly alike. -/
lemma pair_pulse_sub_le {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁] [BorelSpace S₁]
    [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂] [MeasurableSpace S₂] [BorelSpace S₂] {L₁ L₁' : Lasers (Fin 2 ⊕ ρ₁) S₁} {L₂ L₂' : Lasers (Fin 2 ⊕ ρ₂) S₂}
    {w₁ w₂ : ℝ → ℝ} {Y : ℝ} (n₁ : L₁.Near L₁' w₁ Y) (n₂ : L₂.Near L₂' w₂ Y)
    {A : ℝ} (B0 : 0 ≤ B) (hR : (pairLasers L₁ L₂).Regular A B) (hR' : (pairLasers L₁' L₂').Regular A B) {T u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    {a a' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both S₁ S₂)} (ha : (pairLasers L₁ L₂).Moves T u₀ u₁ a) (ha' : (pairLasers L₁' L₂').Moves T u₀ u₁ a') :
    sizeOf₂ (a u₁ - a' u₁) ≤ sizeOf₂ (a u₀ - a' u₀) + 2 * (B * Y) * sizeOf₂ (a' u₀) := by
  obtain ⟨H₁, c₁, d₁, e₁⟩ := n₁.area
  obtain ⟨H₂, c₂, d₂, e₂⟩ := n₂.area
  have col : ∀ s (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∑ i, ‖(pairLasers L₁ L₂).strength i j s - (pairLasers L₁' L₂').strength i j s‖ ≤ w₁ s + w₂ s := fun s j =>
    (sum_pair_strength_le j s).trans (add_le_add (n₁.col j.1 s) (n₂.col j.2 s))
  have k := sizeOf₂_lasers_le (H := fun s => H₁ s + H₂ s) B0 hR (pairLasers_hermitian n₁.hermitian n₂.hermitian) hR'
    (pairLasers_hermitian n₁.hermitian' n₂.hermitian') (by unfold pairLasers; simp only [n₁.energy, n₂.energy]) (by unfold pairLasers; simp only [n₁.profile, n₂.profile]) hu ha ha'
    (fun s => add_nonneg (n₁.nonneg s) (n₂.nonneg s)) (c₁.add c₂).continuousOn (fun s _ => (d₁ s).add (d₂ s))
    (fun s i => (le_of_eq (Finset.sum_congr rfl fun j _ => pair_symm (fun i j => n₁.symm i j s) (fun i j => n₂.symm i j s) i j)).trans (col s i)) col
  refine k.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (sizeOf₂_nonneg _)) _)
  have := mul_le_mul_of_nonneg_left (add_le_add (e₁ u₀ u₁) (e₂ u₀ u₁)) B0
  linarith

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The lasers with a wander are regular, with the bounds of those without one, the same for every wander. -/
lemma sweeps_regular_all (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ) : ∃ M, 0 ≤ M ∧ ∀ W : Wander,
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
  exact ⟨a1 + a2 + a3 + a4, M0, fun W => ⟨⟨pairLasers_regular M0 (swept_regular r1) (swept_regular r2), pairLasers_regular M0 (swept_regular r3) (swept_regular r4)⟩,
    pairLasers_regular M0 r1 r2, pairLasers_regular M0 r3 r4⟩⟩

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- The same for one wander. -/
lemma sweeps_regular (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ) (W : Wander) : ∃ M, 0 ≤ M ∧
    ((pairLasers (A₁.mirrorSwept r₁ W.mirror₁) (A₂.mirrorSwept r₂ W.mirror₂)).Regular M B ∧ (pairLasers (A₁.splitSwept r₁ φ₁ W.split₁) (A₂.splitSwept r₂ φ₂ W.split₂)).Regular M B) ∧
      (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Regular M B ∧ (pairLasers (A₁.splitLadder r₁ φ₁) (A₂.splitLadder r₂ φ₂)).Regular M B := by
  obtain ⟨M, M0, h⟩ := sweeps_regular_all c₁ c₂ φ₁ φ₂
  exact ⟨M, M0, h W⟩

/-- **Every start has a flight through lasers whose phase wanders.** -/
theorem exists_sweptFlight (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {W : Wander} {Y : ℝ} (hW : W.Within A₁ A₂ Y) (t : ℝ) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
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

variable {W : Wander} {Y t σ ρ₀ ρ' φ₁ φ₂ : ℝ} {a b a' b' : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)}

/-- **What a wander of the laser phases does to a pair.** The pair with the wander `W`, with at most the area `∫ Ω|ϑ| ≤ Y` for each pulse, and the one without a wander start alike. After both
pulses their amplitudes differ by at most the part `4 B Y` of the whole, with the largest relative strength `B` of the beams. -/
theorem SweptFlight.sizeOf₂_sub_le (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (hW : W.Within A₁ A₂ Y) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
    (h : SweptFlight A₁ A₂ r₁ r₂ W t σ ρ₀ ρ' φ₁ φ₂ a b) (h' : LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b') (same : a 0 = a' 0) :
    sizeOf₂ (b ρ' - b' ρ') ≤ 4 * (B * Y) * sizeOf₂ (a' 0) := by
  have B0 : 0 ≤ B := (A₁.mirrorBeam.nonneg 0).trans (c₁.mirror_le 0)
  have Y0 : 0 ≤ Y := le_trans (intervalIntegral.integral_nonneg (by linarith [A₁.mirror.duration_nonneg]) fun s _ => mul_nonneg (A₁.mirror.nonneg _) (abs_nonneg _)) hW.mirror₁_le
  obtain ⟨M, M0, ⟨P1, P2⟩, P3, P4⟩ := sweeps_regular c₁ c₂ φ₁ φ₂ W
  have i₁ := rungs_injective c₁.inj c₁.ne
  have i₂ := rungs_injective c₂.inj c₂.ne
  have turn : ∀ x y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3), (∀ n, y n = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (x n)) →
      sizeOf₂ y = sizeOf₂ x := fun x y e => by
    rw [show y = _ from funext e]
    exact sizeOf₂_phase (θ := fun j κ => -(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy j κ)) (fun j => ((P3.energy j).measurable.const_mul _).neg) _
  have q₁ := swept_near (A₁.rungEnergy r₁) i₁ A₁.mirrorProfile A₁.χ hW.cont.1 hW.mirror₁_le
  have q₂ := swept_near (A₂.rungEnergy r₂) i₂ A₂.mirrorProfile A₂.χ hW.cont.2.1 hW.mirror₂_le
  have q₃ := swept_near (A₁.rungEnergy r₁) i₁ A₁.splitProfile (φ₁ + A₁.freq * A₁.delay) hW.cont.2.2.1 hW.split₁_le
  have q₄ := swept_near (A₂.rungEnergy r₂) i₂ A₂.splitProfile (φ₂ + A₂.freq * A₂.delay) hW.cont.2.2.2 hW.split₂_le
  have s1 := pair_pulse_sub_le q₁ q₂ B0 P1 P3 hσ h.mirror h'.mirror
  have s2 := pair_pulse_sub_le q₃ q₄ B0 P2 P4 hρ h.split h'.split
  have H3 := pairLasers_hermitian q₁.hermitian' q₂.hermitian'
  have z1 : sizeOf₂ (a 0 - a' 0) = 0 := by rw [same, sub_self]; simp [sizeOf₂]
  have z2 : sizeOf₂ (b ρ₀ - b' ρ₀) = sizeOf₂ (a σ - a' σ) := turn _ _ fun n => by rw [Pi.sub_apply, Pi.sub_apply, map_sub, h.flight, h'.flight]
  have n1 := h'.mirror.sizeOf₂_le P3 H3 (right_mem_Icc.2 hσ)
  rw [turn _ _ h'.flight] at s2
  rw [z1, zero_add] at s1
  rw [z2] at s2
  have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2 * (B * Y) by positivity)
  linarith

end Compare

end Flight

end PhyslibColdAtoms.Scattering
