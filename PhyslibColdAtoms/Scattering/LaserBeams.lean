/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PathPulses

/-!
# Laser beams with a profile

## Overview

A laser beam is strongest in its middle. Long after the collision the place of an atom follows from its momentum. So a laser beam has another
strength for every atom, and also for the two paths of one atom, which are far apart when the mirror pulse comes. This file has a general sequence of
pulses for the two atoms of a pair, bounds what it costs by a list of errors, and shows that beams with a profile are an example.

## Key results

* `PulseSequence` : what the lasers do to each atom, as a function of its momentum. `PulseSequence.PriceAt` says that they cost one pair at most `c`.
* `BraggLasers.sequence` : lasers with the same strength everywhere.
* `PulseErrors` : the numbers that decide what pulses cost in `S`. `PulseErrors.Covers` says that they hold for given pulses.
* `PulseErrors.small`, `BraggLasers.exists_cheap_errors` : small errors cost as little as one likes.
* `PulseSequence.Fits` : the pulses cost at most what a list of errors says, for all pairs in a window. `BraggLasers.fits` has it for equal strengths.
* `BeamProfile`, `BraggBeams` : four pulses, each with a profile. `BeamProfile.gaussian` is an example.
* `BraggBeams.sequence` : **each path of an atom sees the strength at its own place**, for the mirror pulse and for the splitting pulse.
* `BraggBeams.fits` : **such beams cost at most what their errors at the places of the atoms say**. The difference between the two paths enters by half
  the difference of the two mirror areas, and only its square counts.
* `BraggBeams.covered_of_strength` : strengths that are right within a small part `e` at all places make small errors.
* `BraggBeams.exists_wide_enough` : so do Gaussian beams that are much wider than the distance between the two paths and the spread of the atoms.

## Hypotheses

When the mirror pulse comes, an atom is at the place of its momentum since the collision. When the splitting pulse comes, about as long after the mirror pulse, it is
at the place of its mean momentum. So the time of flight is long, and the difference of the two flights short against it. What a mirror pulse misses is then far from
the rest, and doesn't interfere with it. `MotionBell` derives these three statements from the equation of motion, as limits for a long flight. The shape of a pulse in time and its laser phase are the same everywhere in the beam. A width in momentum is a width in space
over the time of flight, so a beam of a given width `b` here is the wider in space the longer the atoms fly.
-/

namespace PhyslibColdAtoms.Scattering

open MeasureTheory Set Filter
open PhyslibQuantumMechanics PhyslibQuantumMechanics.Bell PhyslibQuantumMechanics.Bragg
open scoped Topology ComplexConjugate

/-! ## A. The profile of a beam -/

/-- **The strength of a laser beam where an atom is**, over the one that the pulse is made for, as a function of the momentum of the atom. -/
structure BeamProfile where
  strength : Space3 → ℝ
  cont : Continuous strength
  nonneg : ∀ κ, 0 ≤ strength κ

namespace BeamProfile

/-- The same strength everywhere. -/
def flat : BeamProfile := ⟨fun _ => 1, continuous_const, fun _ => zero_le_one⟩

/-- **A Gaussian beam** with its middle at the atoms with the momentum `κ₀`. Its strength falls to `1/e` for the momenta a distance `b` away. -/
noncomputable def gaussian (κ₀ : Space3) (b : ℝ) : BeamProfile :=
  ⟨fun κ => Real.exp (-(‖κ - κ₀‖ ^ 2 / b ^ 2)), by fun_prop, fun _ => (Real.exp_pos _).le⟩

/-- Near its middle a Gaussian beam has nearly its full strength. -/
lemma abs_gaussian_sub_one_le (κ₀ : Space3) (b : ℝ) (κ : Space3) : |(gaussian κ₀ b).strength κ - 1| ≤ ‖κ - κ₀‖ ^ 2 / b ^ 2 := by
  have h0 : 0 ≤ ‖κ - κ₀‖ ^ 2 / b ^ 2 := by positivity
  have h1 := Real.add_one_le_exp (-(‖κ - κ₀‖ ^ 2 / b ^ 2))
  have h2 : Real.exp (-(‖κ - κ₀‖ ^ 2 / b ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_le]
  simp only [gaussian]
  constructor <;> linarith

end BeamProfile

section Continuity

variable {α : Type*} [TopologicalSpace α]

/-- The matrix of a pulse changes continuously with its strength and its detuning. -/
lemma continuous_wholePulse_scale (S : PulseShape) {r Δ : α → ℝ} (cr : Continuous r) (r0 : ∀ a, 0 ≤ r a) (hΔ : Continuous Δ) (φ : ℝ) (i j : Fin 2) :
    Continuous fun a => wholePulse (S.scale (r0 a)) (Δ a) φ i j := by
  obtain ⟨c1, c2⟩ := S.continuous_end_scale cr r0 hΔ
  have c3 := Complex.continuous_conj.comp c1
  have c4 := Complex.continuous_conj.comp c2
  fin_cases i <;> fin_cases j
  · exact c1
  · exact (continuous_const.mul c4).neg
  · exact continuous_const.mul c2
  · exact c3

end Continuity

/-! ## B. What a sequence of pulses does to a pair -/

/-- **A sequence of laser pulses for the two atoms**: what it does to each atom, as a function of the atom's own momentum `κ` up to `p` or `p'`, and `-p` or
`-p'` for the second one. The lasers are on resonance for the total momentum `P₀`, the flight after the mirror pulse takes the time `t`, and the splitting
pulse has the laser phase `φ`. `phase` is the sum of the laser phases of the two mirror pulses. -/
structure PulseSequence (M : TwoMasses) where
  first : Space3 → Space3 → Space3 → ℝ → ℝ → Space3 → Branches
  second : Space3 → Space3 → Space3 → ℝ → ℝ → Space3 → Branches
  phase : ℝ
  complete₁ : ∀ P₀ p p' t φ κ, (first P₀ p p' t φ κ).Complete
  complete₂ : ∀ P₀ p p' t φ κ, (second P₀ p p' t φ κ).Complete
  cont₁ : ∀ P₀ p p' t φ k i j, Continuous fun κ => first P₀ p p' t φ κ k i j
  cont₂ : ∀ P₀ p p' t φ k i j, Continuous fun κ => second P₀ p p' t φ κ k i j

namespace PulseSequence

variable {M : TwoMasses} (B : PulseSequence M)

/-- **The pulses cost a pair at most `c`**, for the total momentum `P` and the offset `x`: the CHSH sum of this pair with crossed pairs and two delays of the
splitting pulses, as in `four_point_ge`. `κ` shares the mismatch of the two splitting pulses between the contrast and the price. -/
def PriceAt (P₀ p p' P x : Space3) (κ c : ℝ) : Prop :=
  ∀ σ > (0 : ℝ), ∀ τ > (0 : ℝ), ∀ (t T₁ T₂ : ℝ) (u v v' w : ℂ) (α : ℝ),
    2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * (2 * (ph (α + M.flightPhase T₁ T₂ P₀ p p') * (ph (-(2 * B.phase)) *
        (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)))).re) -
          (κ + σ + κ * σ) * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        ((1 + τ) * c + turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x)) * (‖u‖ ^ 2 + ‖w‖ ^ 2) - (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => corr (branchProb (B.first P₀ p p' (t + T₁) φ₁ (M.μ₁ • P + x)) (B.second P₀ p p' (t + T₂) φ₂ (M.μ₂ • P - x)) (fourPair u v v' w))) α
        (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)

variable {B}

lemma PriceAt.mono {P₀ p p' P x : Space3} {κ c c' : ℝ} (h : B.PriceAt P₀ p p' P x κ c) (hc : c ≤ c') : B.PriceAt P₀ p p' P x κ c' := by
  intro σ hσ τ hτ t T₁ T₂ u v v' w α
  refine le_trans ?_ (h σ hσ τ hτ t T₁ T₂ u v v' w α)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 + τ)) (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2)
  linarith

/-- From the Bell pairs and the biases of the two measurements to the price. -/
theorem priceAt_of (L : BraggLasers) (hL : B.phase = L.phase₁ + L.phase₂) {P₀ p p' P x : Space3} {κ c : ℝ} (hκ : 0 < κ) {βA βB : ℝ} (hβ : (βA + βB) ^ 2 ≤ c)
    (bA : ∀ t φ, |(B.first P₀ p p' t φ (M.μ₁ • P + x)).bias₀| ≤ βA ∧ |(B.first P₀ p p' t φ (M.μ₁ • P + x)).bias₁| ≤ βA)
    (bB : ∀ t φ, |(B.second P₀ p p' t φ (M.μ₂ • P - x)).bias₀| ≤ βB ∧ |(B.second P₀ p p' t φ (M.μ₂ • P - x)).bias₁| ≤ βB)
    (point : ∀ (t₁ t₂ : ℝ) (u w : ℂ) (α : ℝ), 2 * Real.sqrt 2 * ((1 + κ) * (2 * (ph α * (conj (energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p' + x)‖) *
        energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p + x)‖ * ph (-(2 * L.phase₁)) *
          (conj (energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p' + x)‖) *
            energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p + x)‖ * ph (-(2 * L.phase₂))) * (conj u * w))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        c * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => (B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).bias₀ * (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).bias₀ * ‖u‖ ^ 2 +
          (B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).bias₁ * (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).bias₁ * ‖w‖ ^ 2 +
          2 * ((B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).turn * (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).turn * (conj u * w)).re) α (α + Real.pi / 2)
        (3 * Real.pi / 4) (5 * Real.pi / 4)) : B.PriceAt P₀ p p' P x κ c := by
  intro σ hσ τ hτ t T₁ T₂ u v v' w α
  have k1 := point (t + T₁) (t + T₂) u w α
  rw [pair_phase_delay, ← hL] at k1
  have k2 := chsh_branch_ge (UA := fun φ => B.first P₀ p p' (t + T₁) φ (M.μ₁ • P + x)) (UB := fun φ => B.second P₀ p p' (t + T₂) φ (M.μ₂ • P - x))
    (fun φ => B.complete₁ _ _ _ _ _ _) (fun φ => B.complete₂ _ _ _ _ _ _) hτ (bA (t + T₁)) (bB (t + T₂)) u v v' w α (α + Real.pi / 2) (3 * Real.pi / 4)
    (5 * Real.pi / 4)
  have k4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ hτ.le) (by positivity : 0 ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2)
  -- the turn of the phase
  obtain ⟨z, hz⟩ : ∃ z, z = ph (-(2 * B.phase)) *
    (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = M.flightTurn T₁ T₂ P₀ (p' - p) P x := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = M.flightPhase T₁ T₂ P₀ p p' := ⟨_, rfl⟩
  have nz : 2 * ‖ph (α + A) * z‖ ≤ ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [hz]
    simp only [norm_mul, RCLike.norm_conj, norm_energyPhase, norm_ph, one_mul]
    linarith only [sq_nonneg (‖u‖ - ‖w‖)]
  have k5 := mul_le_mul_of_nonneg_left (turn_ge hσ θ nz) (by positivity : 0 ≤ 2 * Real.sqrt 2 * (1 + κ))
  have e1 : ph α * (ph (A + θ) * z) = ph θ * (ph (α + A) * z) := by rw [ph_add, ph_add]; ring
  rw [← hz, ← hA, ← hθ, e1] at k1
  rw [← hz, ← hA, ← hθ, turnPrice]
  clear hz hθ hA nz e1 bA bB point
  linear_combination k1 + k2 + k4 + k5

end PulseSequence

/-- The detunings of the two atoms from their own momenta. -/
lemma doppler_own (M : TwoMasses) (P₀ q P x : Space3) : M.doppler₁ P₀ q 0 (M.μ₁ • P + x) = M.doppler₁ P₀ q P x ∧
    M.doppler₂ P₀ q 0 (-(M.μ₂ • P - x)) = M.doppler₂ P₀ q P x := by
  constructor
  · rw [TwoMasses.doppler₁, TwoMasses.doppler₁]; congr 3; module
  · rw [TwoMasses.doppler₂, TwoMasses.doppler₂]; congr 2; module

lemma continuous_doppler_own (M : TwoMasses) (P₀ q : Space3) : Continuous (fun κ => M.doppler₁ P₀ q 0 κ) ∧ Continuous fun κ => M.doppler₂ P₀ q 0 (-κ) :=
  ⟨(continuous_doppler M continuous_const continuous_id P₀ q).1, (continuous_doppler M continuous_const continuous_neg P₀ q).2⟩

namespace BraggLasers

variable (B : BraggLasers) (M : TwoMasses)

/-- **Lasers with the same strength everywhere.** All parts of an atom see the same pulses. So the sequence is one matrix for each momentum, and the missed parts may
interfere with the rest. -/
noncomputable def sequence : PulseSequence M where
  first P₀ p p' t φ κ := .single (atomPulses B.split₁ B.mirror₁ B.phase₁ (M.doppler₁ P₀ (p' - p) 0 κ) (energyPhase (M.ħ / (2 * M.m₁)) t ‖κ + p‖)
    (energyPhase (M.ħ / (2 * M.m₁)) t ‖κ + p'‖) φ)
  second P₀ p p' t φ κ := .single (atomPulses B.split₂ B.mirror₂ B.phase₂ (M.doppler₂ P₀ (p' - p) 0 (-κ)) (energyPhase (M.ħ / (2 * M.m₂)) t ‖κ - p‖)
    (energyPhase (M.ħ / (2 * M.m₂)) t ‖κ - p'‖) φ)
  phase := B.phase₁ + B.phase₂
  complete₁ _ _ _ _ _ _ := Branches.single_complete (atomPulses_mem _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _)
  complete₂ _ _ _ _ _ _ := Branches.single_complete (atomPulses_mem _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _)
  cont₁ P₀ p p' t φ k i j := by
    have h := continuous_atomPulses (continuous_doppler_own M P₀ (p' - p)).1 (d₀ := fun κ : Space3 => energyPhase (M.ħ / (2 * M.m₁)) t ‖κ + p‖)
      (d₁ := fun κ : Space3 => energyPhase (M.ħ / (2 * M.m₁)) t ‖κ + p'‖) ((continuous_energyPhase _ _).comp (by fun_prop))
      ((continuous_energyPhase _ _).comp (by fun_prop)) B.split₁ B.mirror₁ B.phase₁ φ i j
    fin_cases k <;> simp only [Branches.single, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.zero_apply] <;> first | exact h | exact continuous_const
  cont₂ P₀ p p' t φ k i j := by
    have h := continuous_atomPulses (continuous_doppler_own M P₀ (p' - p)).2 (d₀ := fun κ : Space3 => energyPhase (M.ħ / (2 * M.m₂)) t ‖κ - p‖)
      (d₁ := fun κ : Space3 => energyPhase (M.ħ / (2 * M.m₂)) t ‖κ - p'‖) ((continuous_energyPhase _ _).comp (by fun_prop))
      ((continuous_energyPhase _ _).comp (by fun_prop)) B.split₂ B.mirror₂ B.phase₂ φ i j
    fin_cases k <;> simp only [Branches.single, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.zero_apply] <;> first | exact h | exact continuous_const

/-- What they cost a pair. -/
theorem sequence_priceAt (P₀ p p' P x : Space3) {κ : ℝ} (hκ : 0 < κ) : (B.sequence M).PriceAt P₀ p p' P x κ (pairPrice M B κ P₀ (p' - p) P x) := by
  intro σ hσ τ hτ t T₁ T₂ u v v' w α
  have h := four_point_ge M B P₀ p p' t T₁ T₂ hκ hσ hτ P x u v v' w α
  have a : ∀ q : Space3, M.μ₁ • P + x + q = M.μ₁ • P + (q + x) := fun q => by abel
  have b : ∀ q : Space3, M.μ₂ • P - x - q = M.μ₂ • P - (q + x) := fun q => by abel
  simp only [sequence, branchProb_single, (doppler_own M P₀ (p' - p) P x).1, (doppler_own M P₀ (p' - p) P x).2, a, b]
  exact h

end BraggLasers

/-! ## C. The errors of the pulses in numbers -/

/-- **The numbers that decide what four pulses cost in `S`.** `miss₁`, `miss₂` bound the amplitudes `|cos(A/2)|` that the mirror pulses miss on resonance, and
`time₁`, `time₂` their `missTime`. `bias₁`, `bias₂` bound the biases `|cos A|` of the splitting pulses on resonance, and `tip₁`, `tip₂` their
`tipArea`. `mismatch` bounds the difference of the two splitting pulses, and `duration` their duration. -/
structure PulseErrors where
  duration : ℝ
  mismatch : ℝ
  miss₁ : ℝ
  miss₂ : ℝ
  time₁ : ℝ
  time₂ : ℝ
  bias₁ : ℝ
  bias₂ : ℝ
  tip₁ : ℝ
  tip₂ : ℝ
  nonneg : ((0 ≤ duration ∧ 0 ≤ mismatch) ∧ (0 ≤ miss₁ ∧ 0 ≤ miss₂) ∧ (0 ≤ time₁ ∧ 0 ≤ time₂)) ∧ (0 ≤ bias₁ ∧ 0 ≤ bias₂) ∧ 0 ≤ tip₁ ∧ 0 ≤ tip₂

namespace PulseErrors

variable (E : PulseErrors)

/-- **What pulses with these errors cost in `S`** at most, for the size `D` of the Doppler shift, as in `BraggLasers.cost`. -/
noncomputable def cost (D : ℝ) : ℝ := 18 * ((E.miss₁ + |D| * E.time₁) ^ 2 + (E.miss₂ + |D| * E.time₂) ^ 2) +
  22 * ((E.bias₁ + D ^ 2 * E.tip₁) ^ 2 + (E.bias₂ + D ^ 2 * E.tip₂) ^ 2)

/-- The errors of the pulses `B` are at most `E`. -/
structure Covers (B : BraggLasers) : Prop where
  duration : B.split₁.duration ≤ E.duration
  mismatch : B.mismatch ≤ E.mismatch
  miss₁ : |Real.cos (B.mirror₁.area / 2)| ≤ E.miss₁
  miss₂ : |Real.cos (B.mirror₂.area / 2)| ≤ E.miss₂
  time₁ : B.mirror₁.missTime ≤ E.time₁
  time₂ : B.mirror₂.missTime ≤ E.time₂
  bias₁ : |Real.cos B.split₁.area| ≤ E.bias₁
  bias₂ : |Real.cos B.split₂.area| ≤ E.bias₂
  tip₁ : B.split₁.tipArea ≤ E.tip₁
  tip₂ : B.split₂.tipArea ≤ E.tip₂

/-- **What pulses with these errors cost a pair** at most, for the total momentum `P` and the offset `x`, as in `pairPrice`. -/
noncomputable def pairPrice (M : TwoMasses) (κ : ℝ) (P₀ q P x : Space3) : ℝ :=
  pulsePrice κ (|M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * E.duration + E.mismatch) (E.bias₁ + M.doppler₁ P₀ q P x ^ 2 * E.tip₁)
    (E.bias₂ + M.doppler₂ P₀ q P x ^ 2 * E.tip₂) (E.miss₁ + |M.doppler₁ P₀ q P x| * E.time₁) (E.miss₂ + |M.doppler₂ P₀ q P x| * E.time₂)

variable {E}

/-- The amplitudes that the mirror pulses miss, and the biases of the splitting pulses. -/
lemma Covers.parts {B : BraggLasers} (h : E.Covers B) (D : ℝ) :
    (mirrorMiss B.mirror₁ D ≤ E.miss₁ + |D| * E.time₁ ∧ mirrorMiss B.mirror₂ D ≤ E.miss₂ + |D| * E.time₂) ∧
      splitBias B.split₁ D ≤ E.bias₁ + D ^ 2 * E.tip₁ ∧ splitBias B.split₂ D ≤ E.bias₂ + D ^ 2 * E.tip₂ :=
  ⟨⟨add_le_add h.miss₁ (mul_le_mul_of_nonneg_left h.time₁ (abs_nonneg D)), add_le_add h.miss₂ (mul_le_mul_of_nonneg_left h.time₂ (abs_nonneg D))⟩,
    add_le_add h.bias₁ (mul_le_mul_of_nonneg_left h.tip₁ (sq_nonneg D)), add_le_add h.bias₂ (mul_le_mul_of_nonneg_left h.tip₂ (sq_nonneg D))⟩

/-- The pulses cost at most what the numbers say. -/
lemma Covers.cost_le {B : BraggLasers} (h : E.Covers B) (D : ℝ) : B.cost D ≤ E.cost D := by
  obtain ⟨⟨a, a'⟩, b, b'⟩ := h.parts D
  have a := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) a 2
  have a' := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) a' 2
  have b := pow_le_pow_left₀ (splitBias_nonneg _ _) b 2
  have b' := pow_le_pow_left₀ (splitBias_nonneg _ _) b' 2
  rw [BraggLasers.cost, cost]
  linarith

/-- The same for one pair. -/
lemma Covers.pairPrice_le {B : BraggLasers} (hB : E.Covers B) (M : TwoMasses) {κ : ℝ} (hκ : 0 < κ) (P₀ q P x : Space3) :
    Scattering.pairPrice M B κ P₀ q P x ≤ E.pairPrice M κ P₀ q P x := by
  have a := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) (hB.parts (M.doppler₁ P₀ q P x)).1.1 2
  have a' := pow_le_pow_left₀ (mirrorMiss_nonneg _ _) (hB.parts (M.doppler₂ P₀ q P x)).1.2 2
  have b := pow_le_pow_left₀ (splitBias_nonneg _ _) (hB.parts (M.doppler₁ P₀ q P x)).2.1 2
  have b' := pow_le_pow_left₀ (splitBias_nonneg _ _) (hB.parts (M.doppler₂ P₀ q P x)).2.2 2
  have f : |M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * B.split₁.duration + B.mismatch ≤
      |M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * E.duration + E.mismatch :=
    add_le_add (mul_le_mul_of_nonneg_left hB.duration (abs_nonneg _)) hB.mismatch
  have f' := pow_le_pow_left₀ (add_nonneg (mul_nonneg (abs_nonneg _) B.split₁.duration_nonneg) B.mismatch_nonneg) f 2
  rw [Scattering.pairPrice, PulseErrors.pairPrice, pulsePrice, pulsePrice]
  gcongr

/-- **The errors from the areas and the mean square durations.** The areas of the mirror pulses are off by at most `a₁`, `a₂`, those of the splitting
pulses by at most `a`, `a'`, and `V₁`, `V₂`, `V`, `V'` are the mean square durations. -/
noncomputable def ofDurations {T G a₁ a₂ a a' V₁ V₂ V V' : ℝ} (h : (0 ≤ T ∧ 0 ≤ G) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a') (hV : 0 ≤ V ∧ 0 ≤ V') : PulseErrors where
  duration := T
  mismatch := G
  miss₁ := a₁ / 2
  miss₂ := a₂ / 2
  time₁ := 5 / 4 * Real.sqrt V₁
  time₂ := 5 / 4 * Real.sqrt V₂
  bias₁ := a
  bias₂ := a'
  tip₁ := 3 / 2 * V
  tip₂ := 3 / 2 * V'
  nonneg := by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
    obtain ⟨h7, h8⟩ := hV
    refine ⟨⟨⟨h1, h2⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨h5, h6⟩, ?_, ?_⟩ <;> positivity

lemma ofDurations_covers {T G a₁ a₂ a a' V₁ V₂ V V' : ℝ} (h : (0 ≤ T ∧ 0 ≤ G) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a') (hV : 0 ≤ V ∧ 0 ≤ V')
    (s₁ : a₁ ≤ 3 / 10) (s₂ : a₂ ≤ 3 / 10) (s : a ≤ 3 / 20) (s' : a' ≤ 3 / 20) {B : BraggLasers} (hT : B.split₁.duration ≤ T) (hG : B.mismatch ≤ G)
    (e₁ : |B.mirror₁.area - Real.pi| ≤ a₁) (e₂ : |B.mirror₂.area - Real.pi| ≤ a₂) (e : |B.split₁.area - Real.pi / 2| ≤ a)
    (e' : |B.split₂.area - Real.pi / 2| ≤ a') (v₁ : B.mirror₁.meanSquare ≤ V₁) (v₂ : B.mirror₂.meanSquare ≤ V₂) (v : B.split₁.meanSquare ≤ V)
    (v' : B.split₂.meanSquare ≤ V') : (ofDurations (V₁ := V₁) (V₂ := V₂) h hV).Covers B where
  duration := hT
  mismatch := hG
  miss₁ := B.mirror₁.abs_cos_area_le.1.trans (div_le_div_of_nonneg_right e₁ zero_le_two)
  miss₂ := B.mirror₂.abs_cos_area_le.1.trans (div_le_div_of_nonneg_right e₂ zero_le_two)
  time₁ := (BraggLasers.missTime_le_duration (e₁.trans s₁)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v₁) (by norm_num))
  time₂ := (BraggLasers.missTime_le_duration (e₂.trans s₂)).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt v₂) (by norm_num))
  bias₁ := B.split₁.abs_cos_area_le.2.trans e
  bias₂ := B.split₂.abs_cos_area_le.2.trans e'
  tip₁ := (BraggLasers.tipArea_le_duration (e.trans s)).trans (mul_le_mul_of_nonneg_left v (by norm_num))
  tip₂ := (BraggLasers.tipArea_le_duration (e'.trans s')).trans (mul_le_mul_of_nonneg_left v' (by norm_num))

/-- **Errors of the areas and the mismatch of at most `a`, and mean square durations of at most `V`.** The splitting pulses take at most the time `T`. -/
noncomputable def tight {T a V : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hV : 0 ≤ V) : PulseErrors := ofDurations (T := T) (G := a) (a₁ := a) (a₂ := a) (a := a) (a' := a) (V₁ := V) (V₂ := V)
  (V := V) (V' := V) ⟨⟨hT, ha⟩, ⟨ha, ha⟩, ha, ha⟩ ⟨hV, hV⟩

/-- **Small errors**: all errors of the areas, the mean square durations and the mismatch are at most `ε`, and the splitting pulses take at most the time `T`. -/
noncomputable def small (T ε : ℝ) : PulseErrors := tight (abs_nonneg T) (abs_nonneg ε) (abs_nonneg ε)

lemma small_covers {T ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (3 / 20)) {B : BraggLasers} (hB : B.split₁.duration ≤ T) (h : B.Within ε) : (small T ε).Covers B := by
  have e := abs_of_pos hε.1
  have h2 := hε.2
  unfold small tight
  refine ofDurations_covers _ _ (by rw [e]; linarith) (by rw [e]; linarith) (by rw [e]; linarith) (by rw [e]; linarith) (hB.trans (le_abs_self T)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ <;> rw [e]
  exacts [h.match_split.le, h.mirror₁_area.le, h.mirror₂_area.le, h.split₁_area.le, h.split₂_area.le, h.mirror₁_short.le, h.mirror₂_short.le, h.split₁_short.le,
    h.split₂_short.le]

end PulseErrors

namespace BraggLasers

/-- The errors of four given pulses. -/
noncomputable def errors (B : BraggLasers) : PulseErrors where
  duration := B.split₁.duration
  mismatch := B.mismatch
  miss₁ := |Real.cos (B.mirror₁.area / 2)|
  miss₂ := |Real.cos (B.mirror₂.area / 2)|
  time₁ := B.mirror₁.missTime
  time₂ := B.mirror₂.missTime
  bias₁ := |Real.cos B.split₁.area|
  bias₂ := |Real.cos B.split₂.area|
  tip₁ := B.split₁.tipArea
  tip₂ := B.split₂.tipArea
  nonneg := ⟨⟨⟨B.split₁.duration_nonneg, B.mismatch_nonneg⟩, ⟨abs_nonneg _, abs_nonneg _⟩, B.mirror₁.missTime_nonneg, B.mirror₂.missTime_nonneg⟩,
    ⟨abs_nonneg _, abs_nonneg _⟩, B.split₁.tipArea_nonneg, B.split₂.tipArea_nonneg⟩

lemma covers_errors (B : BraggLasers) : B.errors.Covers B := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

lemma cost_errors (B : BraggLasers) (D : ℝ) : B.errors.cost D = B.cost D := rfl

/-- **Small errors are cheap**, whatever the shapes of the pulses, and however long the splitting pulses are. -/
theorem exists_cheap_errors {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F) (D0 : 0 ≤ D) : ∃ V₀ ∈ Ioo (0 : ℝ) (3 / 20), ∀ T : ℝ,
    F * (PulseErrors.small T V₀).cost D ≤ ε ∧ (PulseErrors.small T V₀).mismatch ^ 2 ≤ ε := by
  obtain ⟨C, hC⟩ : ∃ C, C = 36 * (1 + 2 * D) ^ 2 + 44 * (1 + 2 * D ^ 2) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = min (1 / 10) (ε / (F * C + 1)) := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : V ≤ 1 / 10 := by rw [hV]; exact min_le_left _ _
  have V2 : V * (F * C + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity), hV]; exact min_le_right _ _
  have FC : 0 ≤ V * (F * C) := by positivity
  refine ⟨V, ⟨V0, by linarith⟩, fun T => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt V := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
    have r2 : r ^ 2 = V := by rw [hr, Real.sq_sqrt V0.le]
    have Vr : V ≤ r := by nlinarith
    have mir : (V / 2 + D * (5 / 4 * r)) ^ 2 ≤ V * (1 + 2 * D) ^ 2 := by
      have h5 : V / 2 + D * (5 / 4 * r) ≤ r * (1 + 2 * D) := by linarith [mul_nonneg r0 D0]
      refine (pow_le_pow_left₀ (by positivity) h5 2).trans (le_of_eq ?_)
      rw [mul_pow, r2]
    have spl : (V + D ^ 2 * (3 / 2 * V)) ^ 2 ≤ V * (1 + 2 * D ^ 2) ^ 2 := by
      have h5 : V + D ^ 2 * (3 / 2 * V) ≤ r * (1 + 2 * D ^ 2) := by
        have := mul_le_mul_of_nonneg_left Vr (by positivity : 0 ≤ 3 / 2 * D ^ 2)
        linarith [mul_nonneg r0 (sq_nonneg D)]
      refine (pow_le_pow_left₀ (by positivity) h5 2).trans (le_of_eq ?_)
      rw [mul_pow, r2]
    have h1 : (18 : ℝ) * ((V / 2 + D * (5 / 4 * r)) ^ 2 + (V / 2 + D * (5 / 4 * r)) ^ 2) +
        22 * ((V + D ^ 2 * (3 / 2 * V)) ^ 2 + (V + D ^ 2 * (3 / 2 * V)) ^ 2) ≤ V * C := by rw [hC]; linarith
    simp only [PulseErrors.cost, PulseErrors.small, PulseErrors.tight, PulseErrors.ofDurations, abs_of_nonneg D0, abs_of_pos V0, ← hr]
    have := mul_le_mul_of_nonneg_left h1 F0
    linarith
  · simp only [PulseErrors.small, PulseErrors.tight, PulseErrors.ofDurations, abs_of_pos V0]
    nlinarith

/-- The same for one set of pulses. -/
theorem exists_cheap {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F) (D0 : 0 ≤ D) :
    ∃ V₀ > (0 : ℝ), ∀ B : BraggLasers, B.Within V₀ → F * B.cost D ≤ ε ∧ B.mismatch ^ 2 ≤ ε := by
  obtain ⟨V₀, hV₀, h⟩ := exists_cheap_errors hε F0 D0
  refine ⟨V₀, hV₀.1, fun B hB => ?_⟩
  obtain ⟨h1, h2⟩ := h B.split₁.duration
  have c := PulseErrors.small_covers hV₀ le_rfl hB
  exact ⟨(mul_le_mul_of_nonneg_left (c.cost_le D) F0).trans h1, (pow_le_pow_left₀ B.mismatch_nonneg c.mismatch 2).trans h2⟩

end BraggLasers

/-! ## D. Sequences with small errors -/

namespace PulseSequence

/-- **The pulses cost at most what the list `E` of errors says**, for every pair with a total momentum in `W` and an offset below `r`. `χ` is their laser phase. -/
structure Fits {M : TwoMasses} (B : PulseSequence M) (E : PulseErrors) (χ : ℝ) (P₀ p p' : Space3) (W : Set Space3) (r : ℝ) : Prop where
  phase : B.phase = χ
  price : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → ∀ κ > (0 : ℝ), B.PriceAt P₀ p p' P x κ (E.pairPrice M κ P₀ (p' - p) P x)

end PulseSequence

/-- **Lasers with the same strength everywhere** cost at most what their errors say. -/
theorem BraggLasers.fits {B : BraggLasers} {E : PulseErrors} (h : E.Covers B) (M : TwoMasses) (P₀ p p' : Space3) (W : Set Space3) (r : ℝ) :
    (B.sequence M).Fits E (B.phase₁ + B.phase₂) P₀ p p' W r :=
  ⟨rfl, fun P _ x _ _κ hκ =>
    PulseSequence.PriceAt.mono (B.sequence_priceAt M P₀ p p' P x hκ) (h.pairPrice_le M hκ P₀ (p' - p) P x)⟩

/-- **Pulses with equal splitting pulses, errors of the areas of at most `a`, `a₁`, `a₂`, and mean square durations of at most `V`, `V₁`, `V₂`.** -/
structure BraggLasers.Regular (B : BraggLasers) (a a₁ a₂ V V₁ V₂ : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : |B.split₁.area - Real.pi / 2| ≤ a
  mirror₁ : |B.mirror₁.area - Real.pi| ≤ a₁
  mirror₂ : |B.mirror₂.area - Real.pi| ≤ a₂
  split_short : B.split₁.meanSquare ≤ V
  mirror₁_short : B.mirror₁.meanSquare ≤ V₁
  mirror₂_short : B.mirror₂.meanSquare ≤ V₂

/-- Their errors in the list of `PulseErrors.ofDurations`, for areas that are right within a tenth. -/
lemma BraggLasers.Regular.covers {B : BraggLasers} {a a₁ a₂ V V₁ V₂ u : ℝ} (h : B.Regular a a₁ a₂ V V₁ V₂) (hu : B.split₁.duration ≤ u)
    (hn : (0 ≤ u ∧ (0 : ℝ) ≤ 0) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a) (hV : 0 ≤ V ∧ 0 ≤ V) (ha : a ≤ 3 / 20) (ha₁ : a₁ ≤ 3 / 10) (ha₂ : a₂ ≤ 3 / 10) :
    (PulseErrors.ofDurations (V₁ := V₁) (V₂ := V₂) hn hV).Covers B := by
  refine PulseErrors.ofDurations_covers hn hV ha₁ ha₂ ha ha hu ?_ h.mirror₁ h.mirror₂ h.split (h.same ▸ h.split) h.mirror₁_short h.mirror₂_short h.split_short
    (h.same ▸ h.split_short)
  rw [BraggLasers.mismatch, h.same, PulseShape.mismatch_self]

/-! ## E. Beams with a profile -/

/-- **Four laser pulses with a profile each.** The place of an atom in a beam is its mean momentum since the collision, times the time and over the mass. So the
profiles are functions of this mean momentum: the pulses of the first and of the second atom. -/
structure BraggBeams where
  lasers : BraggLasers
  split₁ : BeamProfile
  split₂ : BeamProfile
  mirror₁ : BeamProfile
  mirror₂ : BeamProfile

namespace BraggBeams

/-- The pulses with the strengths at the places `a₁`, `a₂` of the splitting pulses and `c₁`, `c₂` of the mirror pulses. -/
def seen (B : BraggBeams) (a₁ a₂ c₁ c₂ : Space3) : BraggLasers :=
  B.lasers.scale (B.split₁.nonneg a₁) (B.split₂.nonneg a₂) (B.mirror₁.nonneg c₁) (B.mirror₂.nonneg c₂)

/-- What a beam pair does to one atom with the momentum `κ + p` or `κ + p'`. When the mirror pulse comes, the atom is at the place of its momentum. When the splitting
pulse comes, the moved parts have had one momentum for half of the time and the other one for the other half, and the missed parts are still at the place of their
momentum. -/
noncomputable def atom (S S' : PulseShape) (r r' : BeamProfile) (χ c : ℝ) (Δ : Space3 → ℝ) (p p' : Space3) (t φ : ℝ) (κ : Space3) : Branches :=
  pathPulses (S.scale (r.nonneg (κ + (1 / 2 : ℝ) • (p + p')))) (S.scale (r.nonneg (κ + p))) (S.scale (r.nonneg (κ + p'))) (S'.scale (r'.nonneg (κ + p)))
    (S'.scale (r'.nonneg (κ + p'))) χ (Δ κ) (energyPhase c t ‖κ + p‖) (energyPhase c t ‖κ + p'‖) φ

lemma continuous_atom (S S' : PulseShape) (r r' : BeamProfile) (χ c : ℝ) {Δ : Space3 → ℝ} (hΔ : Continuous Δ) (p p' : Space3) (t φ : ℝ) (k : Fin 3) (i j : Fin 2) :
    Continuous fun κ => atom S S' r r' χ c Δ p p' t φ κ k i j := by
  have w : ∀ (S : PulseShape) (r : BeamProfile) (a : Space3) (φ : ℝ) (i j : Fin 2), Continuous fun κ => wholePulse (S.scale (r.nonneg (κ + a))) (Δ κ) φ i j :=
    fun S r a φ i j => continuous_wholePulse_scale S (r.cont.comp (by fun_prop : Continuous fun κ : Space3 => κ + a)) (fun κ => r.nonneg _) hΔ φ i j
  have e : ∀ a : Space3, Continuous fun κ : Space3 => energyPhase c t ‖κ + a‖ := fun a => (continuous_energyPhase _ _).comp (by fun_prop)
  fin_cases k <;> simp only [atom, pathPulses, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.mul_apply,
      Fin.sum_univ_two] <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
        Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero] <;>
    first | exact continuous_const | exact (w _ _ _ _ _ _).mul ((e _).mul (w _ _ _ _ _ _))

variable (B : BraggBeams) (M : TwoMasses)

/-- **The sequence of pulses of beams with a profile.** Each path of an atom sees the strength at its own place, and the missed parts are far from the rest when the
splitting pulse comes. -/
noncomputable def sequence : PulseSequence M where
  first P₀ p p' t φ κ := atom B.lasers.split₁ B.lasers.mirror₁ B.split₁ B.mirror₁ B.lasers.phase₁ (M.ħ / (2 * M.m₁)) (M.doppler₁ P₀ (p' - p) 0) p p' t φ κ
  second P₀ p p' t φ κ := atom B.lasers.split₂ B.lasers.mirror₂ B.split₂ B.mirror₂ B.lasers.phase₂ (M.ħ / (2 * M.m₂)) (fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ))
    (-p) (-p') t φ κ
  phase := B.lasers.phase₁ + B.lasers.phase₂
  complete₁ _ _ _ _ _ _ := pathPulses_complete _ _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _
  complete₂ _ _ _ _ _ _ := pathPulses_complete _ _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _
  cont₁ P₀ p p' _ _ _ _ _ := continuous_atom _ _ _ _ _ _ (continuous_doppler_own M P₀ (p' - p)).1 _ _ _ _ _ _ _
  cont₂ P₀ p p' _ _ _ _ _ := continuous_atom _ _ _ _ _ _ (continuous_doppler_own M P₀ (p' - p)).2 _ _ _ _ _ _ _

lemma sequence_first (P₀ p p' : Space3) (t φ : ℝ) (κ : Space3) : (B.sequence M).first P₀ p p' t φ κ =
    atom B.lasers.split₁ B.lasers.mirror₁ B.split₁ B.mirror₁ B.lasers.phase₁ (M.ħ / (2 * M.m₁)) (M.doppler₁ P₀ (p' - p) 0) p p' t φ κ := rfl

lemma sequence_second (P₀ p p' : Space3) (t φ : ℝ) (κ : Space3) : (B.sequence M).second P₀ p p' t φ κ =
    atom B.lasers.split₂ B.lasers.mirror₂ B.split₂ B.mirror₂ B.lasers.phase₂ (M.ħ / (2 * M.m₂)) (fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ)) (-p) (-p') t φ κ := rfl

end BraggBeams

/-- The three places of an atom with the momentum `κ + p` or `κ + p'`: those of its two paths, and the one where they meet. -/
noncomputable def places (κ p p' : Space3) : Set Space3 := {κ + p, κ + p', κ + (1 / 2 : ℝ) • (p + p')}

/-- **The errors of the pulses are at most `E`** for a first atom with its places in `K₁` and a second one with its places in `K₂`. The amplitude that a mirror pulse misses
and half the difference of the areas at two places are at most `miss₁` and `miss₂` together. -/
structure BraggBeams.Covered (B : BraggBeams) (E : PulseErrors) (K₁ K₂ : Set Space3) : Prop where
  seen : ∀ a₁ ∈ K₁, ∀ a₂ ∈ K₂, ∀ c₁ ∈ K₁, ∀ c₂ ∈ K₂, E.Covers (B.seen a₁ a₂ c₁ c₂)
  gap₁ : ∀ c ∈ K₁, ∀ c' ∈ K₁, ∀ d ∈ K₁, |Real.cos (B.mirror₁.strength d * B.lasers.mirror₁.area / 2)| +
    |B.mirror₁.strength c - B.mirror₁.strength c'| * B.lasers.mirror₁.area / 2 ≤ E.miss₁
  gap₂ : ∀ c ∈ K₂, ∀ c' ∈ K₂, ∀ d ∈ K₂, |Real.cos (B.mirror₂.strength d * B.lasers.mirror₂.area / 2)| +
    |B.mirror₂.strength c - B.mirror₂.strength c'| * B.lasers.mirror₂.area / 2 ≤ E.miss₂

/-- The numbers of `BraggBeams.fits`. -/
lemma path_price {κ θ Θ b b' β β' a a' : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ θ) (hθ : θ ≤ Θ) (hb : |b| ≤ β) (hb' : |b'| ≤ β') :
    2 * Real.sqrt 2 * (a ^ 2 + a' ^ 2) + (β ^ 2 + β' ^ 2) + 2 * Real.sqrt 2 * (((b ^ 2 + b' ^ 2) / 2 + θ ^ 2 / 2) + θ ^ 2 / (2 * κ)) ≤ pulsePrice κ Θ β β' a a' ∧
      (β + β') ^ 2 ≤ pulsePrice κ Θ β β' a a' := by
  have hr2 : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
  have h1 := pow_le_pow_left₀ h0 hθ 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hb' 2
  rw [sq_abs] at h2 h3
  rw [pulsePrice]
  constructor
  · have e : 2 * Real.sqrt 2 * (((b ^ 2 + b' ^ 2) / 2 + θ ^ 2 / 2) + θ ^ 2 / (2 * κ)) = Real.sqrt 2 * (b ^ 2 + b' ^ 2) + Real.sqrt 2 * (1 + 1 / κ) * θ ^ 2 := by
      field_simp; ring
    rw [e]
    have k1 : Real.sqrt 2 * (1 + 1 / κ) * θ ^ 2 ≤ Real.sqrt 2 * (1 + 1 / κ) * Θ ^ 2 := by gcongr
    clear e
    generalize Real.sqrt 2 * (1 + 1 / κ) = c at *
    have k2 : Real.sqrt 2 * (b ^ 2 + b' ^ 2) ≤ 1.415 * (β ^ 2 + β' ^ 2) := by gcongr
    have k3 : 2 * Real.sqrt 2 * (a ^ 2 + a' ^ 2) ≤ 2 * 1.415 * (a ^ 2 + a' ^ 2) := by gcongr
    linarith [sq_nonneg a, sq_nonneg a', sq_nonneg β, sq_nonneg β']
  · have : 0 ≤ Real.sqrt 2 * (1 + 1 / κ) * Θ ^ 2 := by positivity
    generalize Real.sqrt 2 * (1 + 1 / κ) = c at *
    linarith [sq_nonneg a, sq_nonneg a', sq_nonneg β, sq_nonneg β', sq_nonneg (β - β')]

/-- What the beams do to one atom. -/
lemma atom_facts {S S' : PulseShape} {r r' : BeamProfile} (hS' : S'.IsSymmetric) {χ c Δ : ℝ} {p p' κ : Space3} {η τ b J : ℝ} (hη : ∀ x ∈ places κ p p', ∀ x' ∈ places κ p p',
      ∀ y ∈ places κ p p', |Real.cos (r'.strength y * S'.area / 2)| + |r'.strength x - r'.strength x'| * S'.area / 2 ≤ η)
    (hτ : ∀ x ∈ places κ p p', (S'.scale (r'.nonneg x)).missTime ≤ τ) (hb : ∀ x ∈ places κ p p', splitBias (S.scale (r.nonneg x)) Δ ≤ b + Δ ^ 2 * J) (t φ : ℝ)
    {Δ' : Space3 → ℝ} (hΔ : Δ' κ = Δ) :
    (|(BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ).bias₀| ≤ b + Δ ^ 2 * J ∧ |(BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ).bias₁| ≤ b + Δ ^ 2 * J) ∧
      ‖(BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ).turn - Complex.I * ph φ * conj ((S.scale (r.nonneg (κ + (1 / 2 : ℝ) • (p + p')))).turn Δ) *
        (conj (energyPhase c t ‖κ + p'‖) * energyPhase c t ‖κ + p‖ * ph (-(2 * χ)))‖ ≤ (η + |Δ| * τ) ^ 2 := by
  have m1 : κ + p ∈ places κ p p' := Set.mem_insert _ _
  have m2 : κ + p' ∈ places κ p p' := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have m3 : κ + (1 / 2 : ℝ) • (p + p') ∈ places κ p p' := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have mis : ∀ y ∈ places κ p p', mirrorMiss (S'.scale (r'.nonneg y)) Δ + (S'.scale (r'.nonneg (κ + p))).mismatch (S'.scale (r'.nonneg (κ + p'))) / 2 ≤ η + |Δ| * τ :=
    fun y hy => by
      have h1 := hη _ m1 _ m2 y hy
      have h2 := mul_le_mul_of_nonneg_left (hτ y hy) (abs_nonneg Δ)
      rw [mirrorMiss, PulseShape.mismatch_scale, PulseShape.area_scale]
      linarith
  have key := pathPulses_facts (S.scale (r.nonneg (κ + (1 / 2 : ℝ) • (p + p')))) (S.scale (r.nonneg (κ + p))) (S.scale (r.nonneg (κ + p')))
    (S₀' := S'.scale (r'.nonneg (κ + p))) (S₁' := S'.scale (r'.nonneg (κ + p'))) χ Δ (norm_energyPhase c t ‖κ + p‖) (norm_energyPhase c t ‖κ + p'‖) φ
    (S'.isSymmetric_scale _ hS') (S'.isSymmetric_scale _ hS') rfl (mis _ m1) (mis _ m2) (hb _ m3) (hb _ m1) (hb _ m2)
  have e : BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ = pathPulses (S.scale (r.nonneg (κ + (1 / 2 : ℝ) • (p + p')))) (S.scale (r.nonneg (κ + p)))
      (S.scale (r.nonneg (κ + p'))) (S'.scale (r'.nonneg (κ + p))) (S'.scale (r'.nonneg (κ + p'))) χ Δ (energyPhase c t ‖κ + p‖) (energyPhase c t ‖κ + p'‖) φ := by
    rw [BraggBeams.atom, hΔ]
  rw [e]
  exact key

/-- **Beams with a profile cost at most what their errors at the places of the atoms say**, although the two paths of an atom see different strengths. -/
theorem BraggBeams.fits {B : BraggBeams} {E : PulseErrors} (M : TwoMasses) {P₀ p p' : Space3} {W : Set Space3} {r : ℝ}
    (h : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → B.Covered E (places (M.μ₁ • P + x) p p') (places (M.μ₂ • P - x) (-p) (-p'))) :
    (B.sequence M).Fits E (B.lasers.phase₁ + B.lasers.phase₂) P₀ p p' W r := by
  refine ⟨rfl, fun P hP x hx κ hκ => ?_⟩
  obtain ⟨hs, g₁, g₂⟩ := h P hP x hx
  obtain ⟨e₁, e₂⟩ := doppler_own M P₀ (p' - p) P x
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = M.doppler₁ P₀ (p' - p) P x := ⟨_, rfl⟩
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ, Δ = M.doppler₂ P₀ (p' - p) P x := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = M.μ₁ • P + x + (1 / 2 : ℝ) • (p + p') := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = M.μ₂ • P - x + (1 / 2 : ℝ) • (-p + -p') := ⟨_, rfl⟩
  have m₁ : a₁ ∈ places (M.μ₁ • P + x) p p' := by rw [ha₁]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have m₂ : a₂ ∈ places (M.μ₂ • P - x) (-p) (-p') := by rw [ha₂]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have fA := fun t φ => atom_facts (S := B.lasers.split₁) (S' := B.lasers.mirror₁) (r := B.split₁) (r' := B.mirror₁) B.lasers.mirror₁_symm (χ := B.lasers.phase₁)
    (c := M.ħ / (2 * M.m₁)) (Δ := Δ) (Δ' := M.doppler₁ P₀ (p' - p) 0) (η := E.miss₁) (τ := E.time₁) (b := E.bias₁) (J := E.tip₁) g₁
    (fun y hy => (hs _ m₁ _ m₂ y hy _ m₂).time₁) (fun y hy => ((hs y hy _ m₂ _ m₁ _ m₂).parts Δ).2.1) t φ (by rw [e₁, hΔ])
  have fB := fun t φ => atom_facts (S := B.lasers.split₂) (S' := B.lasers.mirror₂) (r := B.split₂) (r' := B.mirror₂) B.lasers.mirror₂_symm (χ := B.lasers.phase₂)
    (c := M.ħ / (2 * M.m₂)) (Δ := Δ') (Δ' := fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ)) (η := E.miss₂) (τ := E.time₂) (b := E.bias₂) (J := E.tip₂) g₂
    (fun y hy => (hs _ m₁ _ m₂ _ m₁ y hy).time₂) (fun y hy => ((hs _ m₁ y hy _ m₁ _ m₂).parts Δ').2.2) t φ (by rw [e₂, hΔ'])
  have hc := hs _ m₁ _ m₂ _ m₁ _ m₂
  obtain ⟨S, hS⟩ : ∃ S, S = B.lasers.split₁.scale (B.split₁.nonneg a₁) := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S, S = B.lasers.split₂.scale (B.split₂.nonneg a₂) := ⟨_, rfl⟩
  have hbS : splitBias S Δ ≤ E.bias₁ + Δ ^ 2 * E.tip₁ := by rw [hS]; exact (hc.parts Δ).2.1
  have hbS' : splitBias S' Δ' ≤ E.bias₂ + Δ' ^ 2 * E.tip₂ := by rw [hS']; exact (hc.parts Δ').2.2
  have num := path_price (a := E.miss₁ + |Δ| * E.time₁) (a' := E.miss₂ + |Δ'| * E.time₂) (b := S.bias Δ) (b' := S'.bias Δ')
    (θ := |Δ + Δ'| * S.duration + S.mismatch S') (Θ := |Δ + Δ'| * E.duration + E.mismatch) hκ
    (add_nonneg (mul_nonneg (abs_nonneg _) S.duration_nonneg) (S.mismatch_nonneg S'))
    (by rw [hS, hS']; exact add_le_add (mul_le_mul_of_nonneg_left hc.duration (abs_nonneg _)) hc.mismatch)
    ((S.abs_bias_le Δ).trans hbS) ((S'.abs_bias_le Δ').trans hbS')
  have hd : S.duration = S'.duration := by rw [hS, hS']; exact (B.seen a₁ a₂ a₁ a₂).split_duration
  have a : ∀ q : Space3, M.μ₁ • P + x + q = M.μ₁ • P + (q + x) := fun q => by abel
  have b : ∀ q : Space3, M.μ₂ • P - x + -q = M.μ₂ • P - (q + x) := fun q => by abel
  simp only [← ha₁, ← hS, ← BraggBeams.sequence_first B M P₀, a] at fA
  simp only [← ha₂, ← hS', ← BraggBeams.sequence_second B M P₀, b] at fB
  rw [PulseErrors.pairPrice, ← hΔ, ← hΔ']
  refine PulseSequence.priceAt_of B.lasers rfl hκ num.2 (fun t φ => (fA t φ).1) (fun t φ => (fB t φ).1) fun t₁ t₂ u w α => ?_
  have n : ∀ (c c' t k k' χ : ℝ), ‖conj (energyPhase c t k) * energyPhase c' t k' * ph (-(2 * χ))‖ = 1 := fun c c' t k k' χ => by
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_energyPhase, norm_energyPhase, norm_ph]; norm_num
  have key := branches_point_ge hd hκ (n _ _ _ _ _ _) (n _ _ _ _ _ _) (fun φ => (fA t₁ φ).2) (fun φ => (fB t₂ φ).2)
    (fun φ => (B.sequence M).complete₂ P₀ p p' t₂ φ (M.μ₂ • P - x)) (fun φ => (fA t₁ φ).1) (fun φ => (fB t₂ φ).1) num.1 u w α
  exact key

namespace BraggBeams

/-- Lasers with the exact areas `π/2` and `π`, equal splitting pulses, and mean square durations of at most `V`. -/
structure Exact (B : BraggLasers) (V : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : B.split₁.area = Real.pi / 2
  mirror₁ : B.mirror₁.area = Real.pi
  mirror₂ : B.mirror₂.area = Real.pi
  split_short : B.split₁.meanSquare ≤ V
  mirror₁_short : B.mirror₁.meanSquare ≤ V
  mirror₂_short : B.mirror₂.meanSquare ≤ V

/-- **Strengths that are right within a small part `e`** at all places of the two atoms make small errors. `V` bounds the mean square durations. -/
theorem covered_of_strength {B : BraggBeams} {a V e T : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hV : 0 ≤ V) (h20 : a ≤ 3 / 20) (h : Exact B.lasers V) (hd : B.lasers.split₁.duration ≤ T) (he : 12 * e ≤ a)
    {K₁ K₂ : Set Space3} (s₁ : ∀ κ ∈ K₁, |B.split₁.strength κ - 1| ≤ e) (s₂ : ∀ κ ∈ K₂, |B.split₂.strength κ - 1| ≤ e) (s₁' : ∀ κ ∈ K₁, |B.mirror₁.strength κ - 1| ≤ e)
    (s₂' : ∀ κ ∈ K₂, |B.mirror₂.strength κ - 1| ≤ e) : B.Covered (.tight hT ha hV) K₁ K₂ := by
  have p4 := Real.pi_lt_four
  have p0 := Real.pi_pos
  have pos : ∀ {r : ℝ}, |r - 1| ≤ e → 0 < r := fun {r} hr => by linarith [(abs_le.1 hr).1]
  have err : ∀ {r y : ℝ}, 0 ≤ y → y ≤ 4 → |r - 1| ≤ e → |r * y - y| ≤ a := fun {r y} hy hy' hr => by
    have e0 : 0 ≤ e := (abs_nonneg _).trans hr
    rw [show r * y - y = (r - 1) * y by ring, abs_mul, abs_of_nonneg hy]
    have := mul_le_mul hr hy' hy e0
    linarith
  have gap : ∀ (r r' s : ℝ), |r - 1| ≤ e → |r' - 1| ≤ e → |s - 1| ≤ e → |Real.cos (s * Real.pi / 2)| + |r - r'| * Real.pi / 2 ≤ a / 2 := fun r r' s h1 h2 h3 => by
    have e0 : 0 ≤ e := (abs_nonneg _).trans h1
    have c : |Real.cos (s * Real.pi / 2)| ≤ e * Real.pi / 2 := by
      have k : Real.cos (s * Real.pi / 2) = Real.sin ((1 - s) * Real.pi / 2) := by rw [← Real.cos_pi_div_two_sub]; congr 1; ring
      rw [k]
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_div, abs_mul, abs_of_pos p0, abs_two, abs_sub_comm]
      gcongr
    have d : |r - r'| ≤ 2 * e := by
      rw [show r - r' = (r - 1) - (r' - 1) by ring]; exact (abs_sub _ _).trans (by linarith)
    have d' : |r - r'| * Real.pi ≤ 2 * e * 4 := mul_le_mul d p4.le p0.le (by positivity)
    have c' : e * Real.pi ≤ e * 4 := mul_le_mul_of_nonneg_left p4.le e0
    linarith
  refine ⟨fun a₁ ha₁ a₂ ha₂ c₁ hc₁ c₂ hc₂ => ?_, fun c hc c' hc' d hd => ?_, fun c hc c' hc' d hd => ?_⟩
  · have q₁ := s₁ a₁ ha₁
    have q₂ := s₂ a₂ ha₂
    have e0 : 0 ≤ e := (abs_nonneg _).trans q₁
    have half : 0 ≤ Real.pi / 2 := by positivity
    refine PulseErrors.ofDurations_covers _ _ (h20.trans (by norm_num)) (h20.trans (by norm_num)) h20 h20 hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [BraggBeams.seen, BraggLasers.mismatch, BraggLasers.scale, ← h.same, PulseShape.mismatch_scale, h.split]
      have h3 : |B.split₁.strength a₁ - B.split₂.strength a₂| ≤ 2 * e := by
        rw [show B.split₁.strength a₁ - B.split₂.strength a₂ = (B.split₁.strength a₁ - 1) - (B.split₂.strength a₂ - 1) by ring]; exact (abs_sub _ _).trans (by linarith)
      have h4 : |B.split₁.strength a₁ - B.split₂.strength a₂| * (Real.pi / 2) ≤ 2 * e * 2 := mul_le_mul h3 (by linarith) half (by positivity)
      linarith
    · simp only [BraggBeams.seen, BraggLasers.scale, PulseShape.area_scale, h.mirror₁]; exact err p0.le p4.le (s₁' c₁ hc₁)
    · simp only [BraggBeams.seen, BraggLasers.scale, PulseShape.area_scale, h.mirror₂]; exact err p0.le p4.le (s₂' c₂ hc₂)
    · simp only [BraggBeams.seen, BraggLasers.scale, PulseShape.area_scale, h.split]; exact err half (by linarith) q₁
    · simp only [BraggBeams.seen, BraggLasers.scale, PulseShape.area_scale, ← h.same, h.split]; exact err half (by linarith) q₂
    · exact (B.lasers.mirror₁.meanSquare_scale (pos (s₁' c₁ hc₁))).le.trans h.mirror₁_short
    · exact (B.lasers.mirror₂.meanSquare_scale (pos (s₂' c₂ hc₂))).le.trans h.mirror₂_short
    · exact (B.lasers.split₁.meanSquare_scale (pos q₁)).le.trans h.split_short
    · exact (B.lasers.split₂.meanSquare_scale (pos q₂)).le.trans (h.same ▸ h.split_short)
  · rw [h.mirror₁]; exact gap _ _ _ (s₁' c hc) (s₁' c' hc') (s₁' d hd)
  · rw [h.mirror₂]; exact gap _ _ _ (s₂' c hc) (s₂' c' hc') (s₂' d hd)

/-- Four Gaussian beams with the width `b`. For a pair with the mean total momentum `P₀` the two paths of each atom pass at the same distance from the middle, and meet in it. -/
noncomputable def gaussian (B : BraggLasers) (M : TwoMasses) (P₀ p p' : Space3) (b : ℝ) : BraggBeams :=
  ⟨B, .gaussian (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')) b, .gaussian (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')) b, .gaussian (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')) b,
    .gaussian (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')) b⟩

/-- How far the places of an atom are from the middle of the beam. -/
lemma norm_places_le {y κ₀ p p' κ : Space3} {R : ℝ} (hy : ‖y - κ₀‖ ≤ R) (hκ : κ ∈ places y p p') :
    ‖κ - (κ₀ + (1 / 2 : ℝ) • (p + p'))‖ ≤ R + ‖p' - p‖ / 2 := by
  have half : ∀ s : ℝ, |s| ≤ 1 / 2 → ‖(y - κ₀) + s • (p' - p)‖ ≤ R + ‖p' - p‖ / 2 := fun s hs => by
    refine (norm_add_le _ _).trans (add_le_add hy ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 1 / 2 * ‖p' - p‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ = _ := by ring
  rcases hκ with rfl | rfl | rfl
  · have := half (-(1 / 2)) (by norm_num [abs_of_pos])
    rwa [show (y - κ₀) + (-(1 / 2) : ℝ) • (p' - p) = y + p - (κ₀ + (1 / 2 : ℝ) • (p + p')) by module] at this
  · have := half (1 / 2) (by norm_num [abs_of_pos])
    rwa [show (y - κ₀) + (1 / 2 : ℝ) • (p' - p) = y + p' - (κ₀ + (1 / 2 : ℝ) • (p + p')) by module] at this
  · have := half 0 (by norm_num)
    rwa [show (y - κ₀) + (0 : ℝ) • (p' - p) = y + (1 / 2 : ℝ) • (p + p') - (κ₀ + (1 / 2 : ℝ) • (p + p')) by module] at this

/-- **Gaussian beams that are much wider than the distance between the two paths and the spread of the atoms** make small errors for every pair in the window. The radius
`w + r + |p' - p|/2` holds all places. -/
theorem covered_gaussian {B : BraggLasers} {a V w r b T : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hV : 0 ≤ V) (h20 : a ≤ 3 / 20) (h : Exact B V) (hd : B.split₁.duration ≤ T) (M : TwoMasses) {P₀ p p' : Space3} (hb : 0 < b)
    (h1 : 12 * (w + r + ‖p' - p‖ / 2) ^ 2 ≤ a * b ^ 2) {P x : Space3} (hP : P ∈ Metric.ball P₀ w) (hx : ‖x‖ < r) :
    (gaussian B M P₀ p p' b).Covered (.tight hT ha hV) (places (M.μ₁ • P + x) p p') (places (M.μ₂ • P - x) (-p) (-p')) := by
  have m₁ : 0 < M.μ₁ := div_pos M.m₁_pos M.total_pos
  have m₂ : 0 < M.μ₂ := div_pos M.m₂_pos M.total_pos
  have hm := M.μ_add
  have hw : ‖P - P₀‖ < w := by rwa [Metric.mem_ball, dist_eq_norm] at hP
  have b2 : 0 < b ^ 2 := by positivity
  have k₁ : ‖M.μ₁ • P + x - M.μ₁ • P₀‖ ≤ w + r := by
    rw [show M.μ₁ • P + x - M.μ₁ • P₀ = M.μ₁ • (P - P₀) + x by module]
    refine (norm_add_le _ _).trans (add_le_add ?_ hx.le)
    rw [norm_smul, Real.norm_of_nonneg m₁.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hw.le
  have k₂ : ‖M.μ₂ • P - x - M.μ₂ • P₀‖ ≤ w + r := by
    rw [show M.μ₂ • P - x - M.μ₂ • P₀ = M.μ₂ • (P - P₀) - x by module]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hx.le)
    rw [norm_smul, Real.norm_of_nonneg m₂.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hw.le
  have g : ∀ {κ κ₀ : Space3}, ‖κ - κ₀‖ ≤ w + r + ‖p' - p‖ / 2 → |(BeamProfile.gaussian κ₀ b).strength κ - 1| ≤ (w + r + ‖p' - p‖ / 2) ^ 2 / b ^ 2 := fun {κ κ₀} hκ =>
    (BeamProfile.abs_gaussian_sub_one_le κ₀ b κ).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hκ 2) b2.le)
  have g₁ : ∀ κ ∈ places (M.μ₁ • P + x) p p', |(BeamProfile.gaussian (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')) b).strength κ - 1| ≤ (w + r + ‖p' - p‖ / 2) ^ 2 / b ^ 2 :=
    fun κ hκ => g (norm_places_le k₁ hκ)
  have g₂ : ∀ κ ∈ places (M.μ₂ • P - x) (-p) (-p'), |(BeamProfile.gaussian (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')) b).strength κ - 1| ≤
      (w + r + ‖p' - p‖ / 2) ^ 2 / b ^ 2 := fun κ hκ => g (by
    have := norm_places_le k₂ hκ
    rwa [show M.μ₂ • P₀ + (1 / 2 : ℝ) • (-p + -p') = M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p') by module, neg_sub_neg, norm_sub_rev p] at this)
  exact covered_of_strength (B := gaussian B M P₀ p p' b) hT ha hV h20 h hd (by rw [← mul_div_assoc, div_le_iff₀ b2]; exact h1) g₁ g₂ g₁ g₂

/-- **Wide enough Gaussian beams are good enough**, for a window of any radius `w`. `V` bounds the mean square durations of the pulses, and `a` is any error of the areas that is allowed. -/
theorem exists_wide_enough_tight {B : BraggLasers} {a V T : ℝ} (hT : 0 ≤ T) (ha : 0 < a) (hV : 0 ≤ V) (h20 : a ≤ 3 / 20) (h : Exact B V) (hd : B.split₁.duration ≤ T) (M : TwoMasses)
    (P₀ p p' : Space3) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) : ∃ b₀ > (0 : ℝ), ∀ b > b₀, ((gaussian B M P₀ p p' b).sequence M).Fits (.tight hT ha.le hV) (B.phase₁ + B.phase₂) P₀ p p'
      (Metric.ball P₀ w) r := by
  obtain ⟨R, hR⟩ : ∃ R, R = w + r + ‖p' - p‖ / 2 := ⟨_, rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  have s0 := Real.sqrt_pos.2 ha
  refine ⟨4 * R / Real.sqrt a, by positivity, fun b hb => ?_⟩
  have b0 : 0 < b := lt_trans (by positivity) hb
  rw [gt_iff_lt, div_lt_iff₀ s0] at hb
  have h2 := pow_lt_pow_left₀ hb (by positivity) two_ne_zero
  rw [mul_pow b, Real.sq_sqrt ha.le, mul_pow] at h2
  refine BraggBeams.fits (B := gaussian B M P₀ p p' b) M fun P hP x hx => covered_gaussian hT ha.le hV h20 h hd M b0 ?_ hP hx
  rw [← hR]
  linarith [sq_nonneg R]

/-- The same with one number `ε` for all errors. -/
theorem exists_wide_enough {B : BraggLasers} {ε T : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (3 / 20)) (h : Exact B ε) (hT : B.split₁.duration ≤ T) (M : TwoMasses) (P₀ p p' : Space3) {w r : ℝ} (hw : 0 < w)
    (hr : 0 < r) : ∃ b₀ > (0 : ℝ), ∀ b > b₀, ((gaussian B M P₀ p p' b).sequence M).Fits (.small T ε) (B.phase₁ + B.phase₂) P₀ p p'
      (Metric.ball P₀ w) r := by
  have e := abs_of_pos hε.1
  exact exists_wide_enough_tight (abs_nonneg T) (abs_pos.2 hε.1.ne') (abs_nonneg ε) (by rw [e]; exact hε.2.le) (by rw [e]; exact h) (hT.trans (le_abs_self T)) M P₀ p p' hw hr

end BraggBeams

end PhyslibColdAtoms.Scattering
