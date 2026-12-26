/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PairMotion

/-!
# The three places of an atom, from its equation of motion

## Overview

An atom with two momentum states sees a mirror pulse at the time `t` after the collision, and a splitting pulse about as long after it. Four paths lead to three places. This
file proves that the counts of a pair after both pulses settle to those of the model in `PathPulses` and `LaserBeams`, which adds the three places as counts.

## Key results

* `FlyingAtom` : an atom with its two states, its two beams and the delay of its splitting pulse.
* `FlyingAtom.way_place` : the paths to one place add up to the matrix of the model.
* `PairFlight` : **the equation of motion of a pair** from the start of the mirror pulses to the end of the splitting pulses.
* `sum_countIn_places` : the parts of a pair, counted place by place, are what the model says.
* `tendsto_pair_counts` : **the counts settle to those of the model.** Each path sees the beam at its own place, and what the mirror pulses miss doesn't interfere.

## Hypotheses

Two momentum states per atom, with kinetic energies `c‖κ + p‖²`. `LadderBell` drops this for pulses that are gentle against the recoil frequency. The lasers are resonant for one momentum `κ₀`, and their frequency is constant during a pulse. The splitting pulse comes at
the time `2t`, plus the length of the mirror pulse and a fixed delay. A width of a beam in momentum is a width in space over the time of flight. The laser phase of the splitting pulse is
counted in the frame of the lasers from the end of the mirror pulse, so a delay adds its own phase (`splitLaser`).
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Dynamics PhyslibQuantumMechanics.Bragg
open scoped Topology InnerProductSpace ComplexConjugate

/-! ## A. One atom and its two pulses -/

/-- **An atom with its mirror pulse and its splitting pulse.** `c` is `ħ/2m`. The lasers move the atom between the momenta `κ + p` and `κ + p'`, and are on resonance for `κ₀`.
The splitting pulse comes later after the mirror pulse, by `delay`, than the mirror pulse after the collision. -/
structure FlyingAtom where
  c : ℝ
  c_pos : 0 < c
  p : Space3
  p' : Space3
  κ₀ : Space3
  mirror : PulseShape
  split : PulseShape
  mirrorBeam : BeamProfile
  splitBeam : BeamProfile
  χ : ℝ
  delay : ℝ

/-- The place of the part of an atom that is in the state `c.1` before the mirror pulse and in the state `c.2` after it: `0` for the meeting point, `1` and `2` for what
the mirror pulse misses. -/
def meet (c : Fin 2 × Fin 2) : Fin 3 := if c.1 = c.2 then (if c.1 = 0 then 1 else 2) else 0

namespace FlyingAtom

variable (A : FlyingAtom)

/-- The two momenta. -/
def site (i : Fin 2) : Space3 := ![A.p, A.p'] i

/-- The kinetic energy over `ħ`. -/
noncomputable def kinetic (i : Fin 2) (κ : Space3) : ℝ := A.c * ‖κ + A.site i‖ ^ 2

/-- The frequency of the lasers, for resonance at `κ₀`. -/
noncomputable def freq : ℝ := A.kinetic 1 A.κ₀ - A.kinetic 0 A.κ₀

/-- The energies in the frame that turns with the lasers. -/
noncomputable def energy (i : Fin 2) (κ : Space3) : ℝ := A.kinetic i κ - ![0, A.freq] i

/-- The detuning of the lasers for the momentum `κ`. -/
noncomputable def detuning (κ : Space3) : ℝ := A.energy 0 κ - A.energy 1 κ

/-- The velocity, `2c` times the momentum. -/
noncomputable def velocity (i : Fin 2) (κ : Space3) : Space3 := (2 * A.c) • (κ + A.site i)

/-- The strength of the mirror pulse at the place `x = vT`. -/
noncomputable def mirrorProfile (v : Space3) : ℝ := A.mirrorBeam.strength ((2 * A.c)⁻¹ • v)

/-- The strength of the splitting pulse at the place `x = vT`. -/
noncomputable def splitProfile (v : Space3) : ℝ := A.splitBeam.strength ((2 * A.c)⁻¹ • v)

lemma continuous_mirrorProfile : Continuous A.mirrorProfile := A.mirrorBeam.cont.comp (by fun_prop)
lemma continuous_splitProfile : Continuous A.splitProfile := A.splitBeam.cont.comp (by fun_prop)
lemma mirrorProfile_nonneg (v : Space3) : 0 ≤ A.mirrorProfile v := A.mirrorBeam.nonneg _
lemma splitProfile_nonneg (v : Space3) : 0 ≤ A.splitProfile v := A.splitBeam.nonneg _

/-- The mirror pulse. Its beam is as wide in space as `2c` times the time of flight times the width of `mirrorBeam`. -/
noncomputable def mirrorLaser : Lasers (Fin 2) Space3 := beam A.energy A.mirror 0 A.mirrorProfile A.χ

/-- The splitting pulse, with the laser phase `φ`. -/
noncomputable def splitLaser (φ : ℝ) : Lasers (Fin 2) Space3 :=
  beam A.energy A.split (A.mirror.duration + A.delay) A.splitProfile (φ + A.freq * A.delay)

/-- What the mirror pulse does to an atom from the state `n`. -/
noncomputable def mirrorTurn (n : Fin 2) : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ :=
  beamMatrix A.energy A.mirror 0 A.mirrorProfile_nonneg A.χ (A.velocity n)

/-- What the splitting pulse does to the part `c` of the atom. -/
noncomputable def splitTurn (φ : ℝ) (c : Fin 2 × Fin 2) : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ :=
  beamMatrix A.energy A.split (A.mirror.duration + A.delay) A.splitProfile_nonneg
    (φ + A.freq * A.delay) (fun κ => (1 / 2 : ℝ) • (A.velocity c.1 κ + A.velocity c.2 κ))

/-- The three matrices of `BraggBeams.atom`, with the detuning from the kinetic energies. -/
noncomputable def branches (t φ : ℝ) (κ : Space3) : Branches :=
  BraggBeams.atom A.split A.mirror A.splitBeam A.mirrorBeam A.χ A.c A.detuning A.p A.p' (t + A.delay) φ κ

lemma continuous_energy (i : Fin 2) : Continuous (A.energy i) := by unfold energy kinetic; fun_prop

lemma continuous_velocity (i : Fin 2) : Continuous (A.velocity i) := by unfold velocity; fun_prop

/-- The detuning is the Doppler shift. -/
lemma detuning_eq (κ : Space3) : A.detuning κ = ⟪κ, (2 * A.c) • (A.p - A.p')⟫_ℝ + -⟪A.κ₀, (2 * A.c) • (A.p - A.p')⟫_ℝ := by
  simp only [detuning, energy, freq, kinetic, site, Matrix.cons_val_zero, Matrix.cons_val_one, norm_add_sq_real, inner_smul_right, inner_sub_right]
  ring

lemma mirror_flies : A.mirrorLaser.Flies A.velocity := by
  refine ⟨fun i => (A.continuous_velocity i).measurable, fun _ η => A.c * ‖η‖ ^ 2, fun i η κ ε => ?_⟩
  have e : κ - ε • η + A.site i = (κ + A.site i) - ε • η := by abel
  simp only [mirrorLaser, beam, energy, kinetic, velocity]
  rw [e, norm_sub_sq_real, inner_smul_right, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
  ring

lemma mirror_turns (n : Fin 2) (σ₀ σ₁ : ℝ) : A.mirrorLaser.Turns (A.velocity n) σ₀ σ₁ (A.mirrorTurn n) :=
  beam_turns A.continuous_energy A.continuous_mirrorProfile _ (A.continuous_velocity n) _ _

lemma split_turns (φ : ℝ) (c : Fin 2 × Fin 2) (σ₀ σ₁ : ℝ) :
    (A.splitLaser φ).Turns (fun κ => (1 / 2 : ℝ) • (A.velocity c.1 κ + A.velocity c.2 κ)) σ₀ σ₁ (A.splitTurn φ c) :=
  beam_turns A.continuous_energy A.continuous_splitProfile _ (((A.continuous_velocity c.1).add (A.continuous_velocity c.2)).const_smul (1 / 2 : ℝ)) _ _

/-- The strength at the place of a mean velocity. -/
lemma place_eq (m n : Fin 2) (κ : Space3) : (2 * A.c)⁻¹ • ((1 / 2 : ℝ) • (A.velocity m κ + A.velocity n κ)) = κ + (1 / 2 : ℝ) • (A.site m + A.site n) := by
  have : 2 * A.c ≠ 0 := by have := A.c_pos; positivity
  rw [velocity, velocity, ← smul_add, smul_comm (1 / 2 : ℝ), inv_smul_smul₀ this]; module

lemma place_self (n : Fin 2) (κ : Space3) : (2 * A.c)⁻¹ • A.velocity n κ = κ + A.site n := by
  have : 2 * A.c ≠ 0 := by have := A.c_pos; positivity
  rw [velocity, inv_smul_smul₀ this]

/-- What the two pulses do to the part of the atom that goes from `n` to `m` to `i`. -/
noncomputable def way (φ σ ρ : ℝ) (κ : Space3) (i n m : Fin 2) : ℂ := A.splitTurn φ (n, m) ρ κ i m * A.mirrorTurn n σ κ m n

/-- Equal strengths give the same pulse. -/
lemma scale_congr (P : PulseShape) {r r' : ℝ} (h : r = r') (h0 : 0 ≤ r) (h0' : 0 ≤ r') (Δ φ : ℝ) :
    (P.scale h0).matrix Δ φ P.duration = wholePulse (P.scale h0') Δ φ := by subst h; rfl

/-- Another laser phase. -/
lemma wholePulse_phase (P : PulseShape) (Δ φ x : ℝ) (i m : Fin 2) :
    wholePulse P Δ (φ + x) i m = ph ((halfSign m - halfSign i) * x) * wholePulse P Δ φ i m := by
  have h1 : (-2⁻¹ - 2⁻¹ : ℝ) * x = -x := by ring
  have h2 : (2⁻¹ + 2⁻¹ : ℝ) * x = x := by ring
  fin_cases i <;> fin_cases m <;> simp [wholePulse, PulseShape.matrix, halfSign, ph_add, h1, h2] <;> ring

/-- The pulses after their ends. -/
lemma way_eq (φ : ℝ) {σ ρ : ℝ} (hσ : A.mirror.duration ≤ σ) (hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ) (κ : Space3) (i n m : Fin 2) :
    A.way φ σ ρ κ i n m = ph (halfSign i * A.detuning κ * (A.mirror.duration + A.delay + A.split.duration)) * ph (-(halfSign m * A.detuning κ * A.delay)) *
      (wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.site n + A.site m)))) (A.detuning κ) (φ + A.freq * A.delay) i m *
        wholePulse (A.mirror.scale (A.mirrorBeam.nonneg (κ + A.site n))) (A.detuning κ) A.χ m n) := by
  have T1 : pulseTime A.mirror 0 σ = A.mirror.duration := by rw [pulseTime, sub_zero, min_eq_right hσ, max_eq_right A.mirror.duration_nonneg]
  have T2 : pulseTime A.split (A.mirror.duration + A.delay) ρ = A.split.duration := by rw [pulseTime, min_eq_right (by linarith), max_eq_right A.split.duration_nonneg]
  have hd : A.energy 0 κ - A.energy 1 κ = A.detuning κ := rfl
  have M1 : (A.split.scale (A.splitProfile_nonneg ((1 / 2 : ℝ) • (A.velocity n κ + A.velocity m κ)))).matrix (A.detuning κ) (φ + A.freq * A.delay) A.split.duration =
      wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.site n + A.site m)))) (A.detuning κ) (φ + A.freq * A.delay) :=
    scale_congr _ (congrArg _ (A.place_eq n m κ)) _ _ _ _
  have M2 : (A.mirror.scale (A.mirrorProfile_nonneg (A.velocity n κ))).matrix (A.detuning κ) A.χ A.mirror.duration =
      wholePulse (A.mirror.scale (A.mirrorBeam.nonneg (κ + A.site n))) (A.detuning κ) A.χ :=
    scale_congr _ (congrArg _ (A.place_self n κ)) _ _ _ _
  rw [way, splitTurn, mirrorTurn, beamMatrix, beamMatrix, Matrix.of_apply, Matrix.of_apply, T1, T2, hd, M1, M2]
  have p1 : ph (-(halfSign m * A.detuning κ * (A.mirror.duration + A.delay))) * ph (halfSign m * A.detuning κ * (0 + A.mirror.duration)) =
      ph (-(halfSign m * A.detuning κ * A.delay)) := by rw [← ph_add]; congr 1; ring
  rw [mul_zero, neg_zero, ph_zero, mul_one, ← p1]
  ring

/-- The same with the flight of the model. -/
lemma way_eq_model (φ : ℝ) {σ ρ : ℝ} (hσ : A.mirror.duration ≤ σ) (hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ) (t : ℝ) (κ : Space3) (i n m : Fin 2) :
    A.way φ σ ρ κ i n m = ph (halfSign i * A.detuning κ * (A.mirror.duration + A.delay + A.split.duration) + (A.kinetic 0 κ + A.kinetic 1 κ) * A.delay / 2 -
        halfSign i * A.freq * A.delay + t * (A.kinetic n κ + A.kinetic m κ)) *
      (wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.site n + A.site m)))) (A.detuning κ) φ i m *
        (energyPhase A.c (t + A.delay) ‖κ + A.site m‖ * wholePulse (A.mirror.scale (A.mirrorBeam.nonneg (κ + A.site n))) (A.detuning κ) A.χ m n) *
          ph (-(t * A.kinetic n κ))) := by
  have e1 : energyPhase A.c (t + A.delay) ‖κ + A.site m‖ = ph (-((t + A.delay) * A.kinetic m κ)) := by
    rw [energyPhase, ph, kinetic]; congr 1; push_cast; ring
  have d : A.detuning κ = A.kinetic 0 κ - A.kinetic 1 κ + A.freq := by simp only [detuning, energy, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have p1 : ph (halfSign i * A.detuning κ * (A.mirror.duration + A.delay + A.split.duration)) * ph (-(halfSign m * A.detuning κ * A.delay)) *
      ph ((halfSign m - halfSign i) * (A.freq * A.delay)) = ph (halfSign i * A.detuning κ * (A.mirror.duration + A.delay + A.split.duration) +
        (A.kinetic 0 κ + A.kinetic 1 κ) * A.delay / 2 - halfSign i * A.freq * A.delay + t * (A.kinetic n κ + A.kinetic m κ)) *
        ph (-((t + A.delay) * A.kinetic m κ)) * ph (-(t * A.kinetic n κ)) := by
    simp only [← ph_add]
    congr 1
    fin_cases m <;> simp only [halfSign, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, d] <;> ring
  rw [A.way_eq φ hσ hρ, wholePulse_phase, e1]
  linear_combination wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.site n + A.site m)))) (A.detuning κ) φ i m *
    wholePulse (A.mirror.scale (A.mirrorBeam.nonneg (κ + A.site n))) (A.detuning κ) A.χ m n * p1

/-- **The parts of an atom at one place are one of the three matrices of the model**, up to a phase that all of them share. The flight `t` may be any. -/
theorem way_place (φ : ℝ) {σ ρ : ℝ} (hσ : A.mirror.duration ≤ σ) (hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ) (t : ℝ) (κ : Space3) (i : Fin 2) (k : Fin 3) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ n, ∑ m with meet (n, m) = k, A.way φ σ ρ κ i n m = γ * (A.branches t φ κ k i n * ph (-(t * A.kinetic n κ))) := by
  have w := fun n m => A.way_eq_model φ hσ hρ t κ i n m
  have s1 : A.site 0 = A.p := rfl
  have s2 : A.site 1 = A.p' := rfl
  have c1 : wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.p' + A.p)))) (A.detuning κ) φ =
      wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.p + A.p')))) (A.detuning κ) φ := scale_congr _ (by rw [add_comm A.p' A.p]) _ _ _ _
  have c2 : ∀ q : Space3, wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (q + q)))) (A.detuning κ) φ =
      wholePulse (A.split.scale (A.splitBeam.nonneg (κ + q))) (A.detuning κ) φ := fun q => scale_congr _ (by rw [← two_smul ℝ q, smul_smul]; norm_num) _ _ _ _
  obtain ⟨x, hx⟩ : ∃ x, x = halfSign i * A.detuning κ * (A.mirror.duration + A.delay + A.split.duration) + (A.kinetic 0 κ + A.kinetic 1 κ) * A.delay / 2 -
        halfSign i * A.freq * A.delay := ⟨_, rfl⟩
  simp only [← hx] at w
  have w00 := w 0 0
  have w01 := w 0 1
  have w10 := w 1 0
  have w11 := w 1 1
  rw [s1, c2] at w00
  rw [s1, s2] at w01
  rw [s1, s2, c1, add_comm (A.kinetic 1 κ)] at w10
  rw [s2, c2] at w11
  rw [branches, BraggBeams.atom, pathPulses]
  generalize wholePulse (A.split.scale (A.splitBeam.nonneg (κ + (1 / 2 : ℝ) • (A.p + A.p')))) (A.detuning κ) φ = X at w01 w10 ⊢
  generalize wholePulse (A.split.scale (A.splitBeam.nonneg (κ + A.p))) (A.detuning κ) φ = X₀ at w00 ⊢
  generalize wholePulse (A.split.scale (A.splitBeam.nonneg (κ + A.p'))) (A.detuning κ) φ = X₁ at w11 ⊢
  generalize wholePulse (A.mirror.scale (A.mirrorBeam.nonneg (κ + A.p))) (A.detuning κ) A.χ = Y₀ at w00 w01 ⊢
  generalize wholePulse (A.mirror.scale (A.mirrorBeam.nonneg (κ + A.p'))) (A.detuning κ) A.χ = Y₁ at w11 w10 ⊢
  fin_cases k
  · refine ⟨ph (x + t * (A.kinetic 0 κ + A.kinetic 1 κ)), norm_ph _, fun n => ?_⟩
    fin_cases n <;> simp [Finset.sum_filter, meet, w01, w10, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨ph (x + t * (A.kinetic 0 κ + A.kinetic 0 κ)), norm_ph _, fun n => ?_⟩
    fin_cases n <;> simp [Finset.sum_filter, meet, w00, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨ph (x + t * (A.kinetic 1 κ + A.kinetic 1 κ)), norm_ph _, fun n => ?_⟩
    fin_cases n <;> simp [Finset.sum_filter, meet, w11, Matrix.mul_apply, Fin.sum_univ_two]

/-- The sum of the energies before and after the mirror pulse, for each place. -/
noncomputable def placeEnergy (k : Fin 3) (κ : Space3) : ℝ := A.energy 0 κ + A.energy 1 κ + ![0, 1, -1] k * A.detuning κ

lemma energy_place (c : Fin 2 × Fin 2) (κ : Space3) : A.energy c.1 κ + A.energy c.2 κ = A.placeEnergy (meet c) κ := by
  obtain ⟨n, m⟩ := c
  fin_cases n <;> fin_cases m <;> simp [placeEnergy, meet, detuning] <;> ring

/-- The energies of two places move apart evenly from one momentum to the next. -/
lemma placeEnergy_sub (k l : Fin 3) (κ : Space3) : A.placeEnergy k κ - A.placeEnergy l κ =
    ((![0, 1, -1] : Fin 3 → ℝ) k - (![0, 1, -1] : Fin 3 → ℝ) l) * A.detuning κ := by simp only [placeEnergy]; ring

end FlyingAtom

/-! ## B. The two atoms of a pair -/

section Pair

variable (A₁ A₂ : FlyingAtom)

/-- The amplitudes of a pair in the four combinations of states. -/
noncomputable def pairAt (f : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (t : ℝ) (κ : Both Space3 Space3) : PairState := fun n =>
  ph (-(t * A₁.kinetic n.1 κ.fst)) * ph (-(t * A₂.kinetic n.2 κ.snd)) * f n κ

/-- **What the detectors see of a pair with the momenta `κ` in the model of `BraggBeams`**, a time `t` after the collision. -/
noncomputable def modelCount (φ₁ φ₂ : ℝ) (f : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (t : ℝ) (i j : Fin 2) (κ : Both Space3 Space3) : ℝ :=
  branchProb (A₁.branches t φ₁ κ.fst) (A₂.branches t φ₂ κ.snd) (pairAt A₁ A₂ f t κ) i j

variable {A₁ A₂} in
/-- **The parts of a pair, place by place, are what the model says**, at any time `t` of the mirror pulses. -/
lemma sum_places_eq (φ₁ φ₂ : ℝ) {σ ρ : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ) (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ)
    (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ) (f : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (t : ℝ) (i j : Fin 2) (κ : Both Space3 Space3) :
    ∑ l : Fin 3 × Fin 3, ‖∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) with (meet (c.1.1, c.2.1), meet (c.1.2, c.2.2)) = l,
      A₁.way φ₁ σ ρ κ.fst i c.1.1 c.2.1 * A₂.way φ₂ σ ρ κ.snd j c.1.2 c.2.2 * f c.1 κ‖ ^ 2 = modelCount A₁ A₂ φ₁ φ₂ f t i j κ := by
  rw [modelCount, branchProb, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨γ₁, g1, w1⟩ := A₁.way_place φ₁ h₁ k₁ t κ.fst i k
  obtain ⟨γ₂, g2, w2⟩ := A₂.way_place φ₂ h₂ k₂ t κ.snd j l
  have e : ∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) with (meet (c.1.1, c.2.1), meet (c.1.2, c.2.2)) = (k, l),
      A₁.way φ₁ σ ρ κ.fst i c.1.1 c.2.1 * A₂.way φ₂ σ ρ κ.snd j c.1.2 c.2.2 * f c.1 κ =
      ∑ n : Fin 2 × Fin 2, (∑ m with meet (n.1, m) = k, A₁.way φ₁ σ ρ κ.fst i n.1 m) * (∑ m with meet (n.2, m) = l, A₂.way φ₂ σ ρ κ.snd j n.2 m) * f n κ := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    by_cases a : meet (n.1, m) = k <;> by_cases b : meet (n.2, m') = l <;> simp [a, b]
  rw [e, outProb, Complex.normSq_eq_norm_sq]
  simp only [w1, w2]
  have e2 : ∑ n : Fin 2 × Fin 2, γ₁ * (A₁.branches t φ₁ κ.fst k i n.1 * ph (-(t * A₁.kinetic n.1 κ.fst))) *
      (γ₂ * (A₂.branches t φ₂ κ.snd l j n.2 * ph (-(t * A₂.kinetic n.2 κ.snd)))) * f n κ =
      γ₁ * γ₂ * ((Matrix.kroneckerMap (· * ·) (A₁.branches t φ₁ κ.fst k) (A₂.branches t φ₂ κ.snd l)).mulVec (pairAt A₁ A₂ f t κ)) (i, j) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Matrix.kroneckerMap_apply, pairAt]; ring
  rw [e2, norm_mul, norm_mul, g1, g2, one_mul, one_mul]

/-- The mirror pulses of both atoms. -/
noncomputable def pairMirror : Lasers (Fin 2 × Fin 2) (Both Space3 Space3) := pairLasers A₁.mirrorLaser A₂.mirrorLaser

/-- The splitting pulses of both atoms, with their laser phases. -/
noncomputable def pairSplit (φ₁ φ₂ : ℝ) : Lasers (Fin 2 × Fin 2) (Both Space3 Space3) := pairLasers (A₁.splitLaser φ₁) (A₂.splitLaser φ₂)

/-- **The two atoms of a pair fly through their pulses.** `a` are the four amplitudes, without their free phases, during the mirror pulses, which start at the time `t`
after the collision and are over within `σ`. `b` are the amplitudes during the splitting pulses, which come between the times `2t + ρ₀` and `2t + ρ₁`. Before and
between the pulses the atoms fly freely. -/
structure PairFlight (t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ) (a b : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : Prop where
  mirror : (pairMirror A₁ A₂).Moves t 0 σ a
  split : (pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy n κ))) (a σ n)

variable {A₁ A₂}

variable (A₁ A₂) in
/-- The velocities of both atoms. -/
noncomputable def pairVelocity (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : Both Space3 Space3 := WithLp.toLp 2 (A₁.velocity i.1 κ.fst, A₂.velocity i.2 κ.snd)

variable (A₁ A₂) in
/-- What the mirror pulses do to a pair from the states `c`. -/
noncomputable def pairMirrorTurn (c : Fin 2 × Fin 2) (s : ℝ) (κ : Both Space3 Space3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => A₁.mirrorTurn c.1 s κ.fst i.1 j.1 * A₂.mirrorTurn c.2 s κ.snd i.2 j.2

variable (A₁ A₂) in
/-- What the splitting pulses do to the part of a pair that goes from `c.1` to `c.2`. -/
noncomputable def pairSplitTurn (φ₁ φ₂ : ℝ) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (s : ℝ) (κ : Both Space3 Space3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => A₁.splitTurn φ₁ (c.1.1, c.2.1) s κ.fst i.1 j.1 * A₂.splitTurn φ₂ (c.1.2, c.2.2) s κ.snd i.2 j.2

lemma pairMirror_turns (c : Fin 2 × Fin 2) (σ₀ σ₁ : ℝ) : (pairMirror A₁ A₂).Turns (pairVelocity A₁ A₂ c) σ₀ σ₁ (pairMirrorTurn A₁ A₂ c) :=
  pairLasers_turns (A₁.mirror_turns c.1 σ₀ σ₁) (A₂.mirror_turns c.2 σ₀ σ₁) (beam_diagonal _ _ _ _ _) (beam_diagonal _ _ _ _ _)

lemma pairSplit_turns (φ₁ φ₂ : ℝ) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (σ₀ σ₁ : ℝ) :
    (pairSplit A₁ A₂ φ₁ φ₂).Turns (fun κ => (1 / 2 : ℝ) • (pairVelocity A₁ A₂ c.1 κ + pairVelocity A₁ A₂ c.2 κ)) σ₀ σ₁ (pairSplitTurn A₁ A₂ φ₁ φ₂ c) :=
  pairLasers_turns (A₁.split_turns φ₁ (c.1.1, c.2.1) σ₀ σ₁) (A₂.split_turns φ₂ (c.1.2, c.2.2) σ₀ σ₁) (beam_diagonal _ _ _ _ _) (beam_diagonal _ _ _ _ _)

lemma pair_one (x y : Fin 2 × Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℂ) x.1 y.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) x.2 y.2 = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [Matrix.one_apply_ne hxy]
    rcases eq_or_ne x.1 y.1 with h1 | h1
    · rw [Matrix.one_apply_ne fun h2 => hxy (Prod.ext h1 h2), mul_zero]
    · rw [Matrix.one_apply_ne h1, zero_mul]

lemma pairMirrorTurn_start (c : Fin 2 × Fin 2) (κ : Both Space3 Space3) : pairMirrorTurn A₁ A₂ c 0 κ = 1 := by
  ext x y
  rw [pairMirrorTurn, Matrix.of_apply, FlyingAtom.mirrorTurn, FlyingAtom.mirrorTurn, beamMatrix_start _ le_rfl, beamMatrix_start _ le_rfl, pair_one]

lemma pairSplitTurn_start {φ₁ φ₂ ρ₀ : ℝ} (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (κ : Both Space3 Space3) :
    pairSplitTurn A₁ A₂ φ₁ φ₂ c ρ₀ κ = 1 := by
  ext x y
  rw [pairSplitTurn, Matrix.of_apply, FlyingAtom.splitTurn, FlyingAtom.splitTurn, beamMatrix_start _ j₁, beamMatrix_start _ j₂, pair_one]

/-- The place of a pair: the places of both atoms. -/
def pairMeet (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Fin 3 × Fin 3 := (meet (c.1.1, c.2.1), meet (c.1.2, c.2.2))

/-- **The parts of a pair, counted place by place, are what the model says.** -/
theorem sum_countIn_places (φ₁ φ₂ : ℝ) {σ ρ₀ ρ₁ : ℝ} (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ₁) (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁) (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁)
    (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (i j : Fin 2) (τ : ℝ) :
    ∑ l, countIn D (∑ c with pairMeet c = l, pathPart (fun j => pairMirrorTurn A₁ A₂ j σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c ρ₁) f (i, j) c) =
      ∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) τ i j κ := by
  have ae : ∀ l : Fin 3 × Fin 3, (∑ c with pairMeet c = l, pathPart (fun j => pairMirrorTurn A₁ A₂ j σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c ρ₁) f (i, j) c : Packet (Both Space3 Space3)) =ᵐ[volume]
      fun κ => ∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) with (meet (c.1.1, c.2.1), meet (c.1.2, c.2.2)) = l,
          A₁.way φ₁ σ ρ₁ κ.fst i c.1.1 c.2.1 * A₂.way φ₂ σ ρ₁ κ.snd j c.1.2 c.2.2 * f c.1 κ := fun l => by
    have c1 := Lp.coeFn_finsetSum (s := Finset.univ.filter fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => pairMeet c = l)
      (f := pathPart (fun j => pairMirrorTurn A₁ A₂ j σ) (fun c => pairSplitTurn A₁ A₂ φ₁ φ₂ c ρ₁) f (i, j))
    have c2 := ae_all_iff.2 fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => coeFn_mult ((pairSplit_turns (A₁ := A₁) (A₂ := A₂) φ₁ φ₂ c ρ₀ ρ₁).tame (right_mem_Icc.2 R0) (i, j) c.2)
      (mult (fun κ => pairMirrorTurn A₁ A₂ c.1 σ κ c.2 c.1) (f c.1))
    have c3 := ae_all_iff.2 fun c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => coeFn_mult ((pairMirror_turns (A₁ := A₁) (A₂ := A₂) c.1 0 σ).tame (right_mem_Icc.2 T0) c.2 c.1) (f c.1)
    filter_upwards [c1, c2, c3] with κ d1 d2 d3
    rw [d1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [pathPart, d2, d3]
    simp only [FlyingAtom.way, pairMirrorTurn, pairSplitTurn, Matrix.of_apply]
    ring
  simp only [countIn]
  rw [← integral_finsetSum _ fun l _ => (integrable_norm_sq_packet _).integrableOn]
  refine setIntegral_congr_ae mD ?_
  filter_upwards [ae_all_iff.2 ae] with κ hκ _
  simp only [hκ]
  exact sum_places_eq φ₁ φ₂ h₁ h₂ k₁ k₂ (fun n => f n) τ i j κ

variable (A₁ A₂) in
/-- The phase of all paths that end at the place `l`. -/
noncomputable def placePhase (l : Fin 3 × Fin 3) (κ : Both Space3 Space3) : ℝ := A₁.placeEnergy l.1 κ.fst + A₂.placeEnergy l.2 κ.snd

lemma measurable_placePhase (l : Fin 3 × Fin 3) : Measurable (placePhase A₁ A₂ l) := by
  have mP : ∀ (A : FlyingAtom) k, Measurable (A.placeEnergy k) := fun A k => by
    have := A.continuous_energy 0
    have := A.continuous_energy 1
    unfold FlyingAtom.placeEnergy FlyingAtom.detuning
    fun_prop
  obtain ⟨m1, m2⟩ := measurable_both (S₁ := Space3) (S₂ := Space3)
  exact ((mP A₁ l.1).comp m1).add ((mP A₂ l.2).comp m2)

lemma pair_energy_eq (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (κ : Both Space3 Space3) :
    (pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ = placePhase A₁ A₂ (pairMeet c) κ := by
  have e1 := A₁.energy_place (c.1.1, c.2.1) κ.fst
  have e2 := A₂.energy_place (c.1.2, c.2.2) κ.snd
  change A₁.energy c.1.1 κ.fst + A₂.energy c.1.2 κ.snd + (A₁.energy c.2.1 κ.fst + A₂.energy c.2.2 κ.snd) = _
  rw [placePhase, pairMeet]
  linear_combination e1 + e2

/-- The paths of a pair, place by place. -/
lemma sum_paths_eq (t : ℝ) (X : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → Packet (Both Space3 Space3)) :
    (∑ c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2), mult (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)))) (X c)) =
      ∑ l, mult (fun κ => ph (-(t * placePhase A₁ A₂ l κ))) (∑ c with pairMeet c = l, X c) := by
  have e : ∀ c, mult (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)))) (X c) = mult (fun κ => ph (-(t * placePhase A₁ A₂ (pairMeet c) κ))) (X c) :=
    fun c => by rw [show (fun κ => ph (-(t * ((pairMirror A₁ A₂).energy c.1 κ + (pairMirror A₁ A₂).energy c.2 κ)))) = fun κ => ph (-(t * placePhase A₁ A₂ (pairMeet c) κ)) from
      funext fun κ => by rw [pair_energy_eq]]
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_fiberwise (s := Finset.univ) (g := pairMeet)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]

/-- The energies at two places part with at least the velocity `w₀`. -/
lemma places_apart {w₀ : ℝ} (h₁ : w₀ ≤ 2 * A₁.c * ‖A₁.p - A₁.p'‖) (h₂ : w₀ ≤ 2 * A₂.c * ‖A₂.p - A₂.p'‖) (l l' : Fin 3 × Fin 3) (hl : l ≠ l') :
    ∃ w : Both Space3 Space3, w₀ ≤ ‖w‖ ∧ ∃ e : ℝ, ∀ κ : Both Space3 Space3,
      placePhase A₁ A₂ l κ - placePhase A₁ A₂ l' κ = ⟪κ, w⟫_ℝ + e := by
  have ne : ∀ k l : Fin 3, k ≠ l → 1 ≤ |(![0, 1, -1] : Fin 3 → ℝ) k - (![0, 1, -1] : Fin 3 → ℝ) l| := fun k l hkl => by
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | (norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
  have big : ∀ (A : FlyingAtom), w₀ ≤ 2 * A.c * ‖A.p - A.p'‖ → ∀ x : ℝ, 1 ≤ |x| → w₀ ≤ ‖x • ((2 * A.c) • (A.p - A.p'))‖ := fun A b x hx => by
    have := A.c_pos
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact b.trans (le_mul_of_one_le_left (by positivity) hx)
  obtain ⟨w, hw⟩ : ∃ w : Both Space3 Space3, w = WithLp.toLp 2 (((![0, 1, -1] : Fin 3 → ℝ) l.1 - (![0, 1, -1] : Fin 3 → ℝ) l'.1) • ((2 * A₁.c) • (A₁.p - A₁.p')),
        ((![0, 1, -1] : Fin 3 → ℝ) l.2 - (![0, 1, -1] : Fin 3 → ℝ) l'.2) • ((2 * A₂.c) • (A₂.p - A₂.p'))) := ⟨_, rfl⟩
  refine ⟨w, ?_, ((![0, 1, -1] : Fin 3 → ℝ) l.1 - (![0, 1, -1] : Fin 3 → ℝ) l'.1) * -⟪A₁.κ₀, (2 * A₁.c) • (A₁.p - A₁.p')⟫_ℝ +
          ((![0, 1, -1] : Fin 3 → ℝ) l.2 - (![0, 1, -1] : Fin 3 → ℝ) l'.2) * -⟪A₂.κ₀, (2 * A₂.c) • (A₂.p - A₂.p')⟫_ℝ, fun κ => ?_⟩
  · by_cases h : l.1 = l'.1
    · have h2 : l.2 ≠ l'.2 := fun h2 => hl (Prod.ext h h2)
      refine (big A₂ h₂ _ (ne _ _ h2)).trans ?_
      have := WithLp.norm_snd_le _ w
      rw [hw] at this ⊢; exact this
    · refine (big A₁ h₁ _ (ne _ _ h)).trans ?_
      have := WithLp.norm_fst_le _ w
      rw [hw] at this ⊢; exact this
  · have e1 := A₁.placeEnergy_sub l.1 l'.1 κ.fst
    have e2 := A₂.placeEnergy_sub l.2 l'.2 κ.snd
    rw [A₁.detuning_eq] at e1
    rw [A₂.detuning_eq] at e2
    rw [hw, placePhase, placePhase]
    refine Eq.trans ?_ (congrArg (· + _) (WithLp.prod_inner_apply κ _)).symm
    change _ = ⟪κ.fst, _ • _⟫_ℝ + ⟪κ.snd, _ • _⟫_ℝ + _
    rw [inner_smul_right κ.fst, inner_smul_right κ.snd]
    linear_combination e1 + e2

/-- **The counts of the model follow from the equation of motion.** The amplitudes before the pulses are `e^{-itE}f` with fixed momenta `f`, as they are long after a collision.
Then the number of pairs with momenta in `D` and the outcome `(i, j)` settles to the one of the model: each path sees the beam at its own place, and what the mirror pulses miss
doesn't interfere with the rest. -/
theorem tendsto_pair_counts (n₁ : A₁.p ≠ A₁.p') (n₂ : A₂.p ≠ A₂.p') {B : ℝ} (hB : ∀ κ, A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧
      A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B) {φ₁ φ₂ σ ρ₀ ρ₁ : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
    (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
    (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁) (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁)
    (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {a b : ℕ → ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)}
    (h : ∀ n, PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
    (start : Tendsto (fun n => ‖a n 0 - fun i => mult (fun κ => ph (-(t n * (pairMirror A₁ A₂).energy i κ))) (f i)‖) atTop (𝓝 0))
    {D : Set (Both Space3 Space3)} (mD : MeasurableSet D) (i j : Fin 2) (τ : ℝ) :
    Tendsto (fun n => countIn D (b n ρ₁ (i, j))) atTop (𝓝 (∫ κ in D, modelCount A₁ A₂ φ₁ φ₂ (fun n => f n) τ i j κ)) := by
  have bd := fun (g : Space3 → ℝ) (hg : ∀ κ, g κ ≤ B) (c : ℝ) (v : Space3) => hg (c • v)
  obtain ⟨a1, a1', r1⟩ := beam_regular (P := A₁.mirror) (s₀ := 0) (φ := A₁.χ) A₁.continuous_energy A₁.continuous_mirrorProfile A₁.mirrorProfile_nonneg (B := B)
    (fun v => (hB _).1)
  obtain ⟨a2, a2', r2⟩ := beam_regular (P := A₂.mirror) (s₀ := 0) (φ := A₂.χ) A₂.continuous_energy A₂.continuous_mirrorProfile A₂.mirrorProfile_nonneg (B := B)
    (fun v => (hB _).2.2.1)
  obtain ⟨a3, a3', r3⟩ := beam_regular (P := A₁.split) (s₀ := A₁.mirror.duration + A₁.delay) (φ := φ₁ + A₁.freq * A₁.delay) A₁.continuous_energy A₁.continuous_splitProfile
    A₁.splitProfile_nonneg (B := B) (fun v => (hB _).2.1)
  obtain ⟨a4, a4', r4⟩ := beam_regular (P := A₂.split) (s₀ := A₂.mirror.duration + A₂.delay) (φ := φ₂ + A₂.freq * A₂.delay) A₂.continuous_energy A₂.continuous_splitProfile
    A₂.splitProfile_nonneg (B := B) (fun v => (hB _).2.2.2)
  obtain ⟨M, hM⟩ : ∃ M, M = a1 + a2 + a3 + a4 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have R1 : (pairMirror A₁ A₂).Regular M B := pairLasers_regular M0 (r1.mono (by linarith) le_rfl) (r2.mono (by linarith) le_rfl)
  have R2 : (pairSplit A₁ A₂ φ₁ φ₂).Regular M B := pairLasers_regular M0 (r3.mono (by linarith) le_rfl) (r4.mono (by linarith) le_rfl)
  have T0 : 0 ≤ σ := A₁.mirror.duration_nonneg.trans h₁
  have R0 : ρ₀ ≤ ρ₁ := by linarith [A₁.split.duration_nonneg]
  have w0 : ∀ A : FlyingAtom, A.p ≠ A.p' → 0 < 2 * A.c * ‖A.p - A.p'‖ := fun A hA => by
    have := A.c_pos
    have := norm_pos_iff.2 (sub_ne_zero.2 hA)
    positivity
  have key := tendsto_count_places (place := pairMeet) (θ := placePhase A₁ A₂) M0 R1 R2 (pairLasers_flies A₁.mirror_flies A₂.mirror_flies) ht T0 R0
    (fun c => pairMirror_turns c 0 σ) pairMirrorTurn_start (fun c => pairSplit_turns φ₁ φ₂ c ρ₀ ρ₁) (pairSplitTurn_start j₁ j₂) f (fun n => (h n).mirror) start (fun n => (h n).split)
    (fun n => (h n).flight) measurable_placePhase pair_energy_eq (fun l l' hl => by
      obtain ⟨w, hw, e⟩ := places_apart (min_le_left _ _) (min_le_right (2 * A₁.c * ‖A₁.p - A₁.p'‖) (2 * A₂.c * ‖A₂.p - A₂.p'‖)) l l' hl
      exact ⟨w, norm_pos_iff.1 ((lt_min (w0 A₁ n₁) (w0 A₂ n₂)).trans_le hw), e⟩) mD (i, j)
  rwa [sum_countIn_places φ₁ φ₂ T0 R0 h₁ h₂ k₁ k₂ f mD i j τ] at key

end Pair

end PhyslibColdAtoms.Scattering
