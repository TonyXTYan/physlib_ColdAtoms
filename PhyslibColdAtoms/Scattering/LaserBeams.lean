/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Scattering.PulsedCollision

/-!
# Laser beams with a profile

## Overview

A laser beam is strongest in its middle. Long after the collision the place of an atom follows from its momentum, so each atom sees a
strength that depends on its own momentum. Both atoms of a pair, and every pair, may then see pulses of different areas. This file
describes such beams, and bounds the errors of the pulses that the atoms see by a list of numbers.

## Key results

* `BeamProfile` : the strength as a function of the momentum of an atom. `BeamProfile.gaussian` is an example.
* `BraggBeams` : four pulses, each with a profile. `BraggBeams.at` has the pulses that one pair sees.
* `continuous_beamPulses` : what the pulses do changes continuously from pair to pair.
* `PulseErrors` : the numbers that decide what pulses cost in `S`. `PulseErrors.Covers` says that they hold for given pulses.
* `BraggLasers.exists_cheap_errors` : good enough pulses cost as little as one likes, with the same numbers for all of them.
* `BraggBeams.within_of_strength` : **strengths that are right within a small part `e` for each atom** are good enough.
* `BraggBeams.within_gaussian` : so are Gaussian beams that are much wider than the spread of the atoms.
* `BraggBeams.exists_wide_enough` : for any window there is a width that is good enough.

## Hypotheses

The momentum of an atom counts up to the momentum that the laser gives: both paths of an atom see the same strength. The shape of
a pulse in time is the same everywhere in the beam. A width in momentum is a width in space over the time of flight, so a beam of a given
width `b` here is the wider in space the longer the atoms fly.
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

/-- **Four laser pulses with a profile each**: the pulses of the first and of the second atom, as a function of the atom's own momentum. -/
structure BraggBeams where
  lasers : BraggLasers
  split₁ : BeamProfile
  split₂ : BeamProfile
  mirror₁ : BeamProfile
  mirror₂ : BeamProfile

namespace BraggBeams

/-- The same pulses for all atoms. -/
def uniform (B : BraggLasers) : BraggBeams := ⟨B, .flat, .flat, .flat, .flat⟩

variable (B : BraggBeams)

/-- The pulses that two atoms with the momenta `κ₁` and `κ₂` see. -/
def seen (κ₁ κ₂ : Space3) : BraggLasers :=
  B.lasers.scale (B.split₁.nonneg κ₁) (B.split₂.nonneg κ₂) (B.mirror₁.nonneg κ₁) (B.mirror₂.nonneg κ₂)

/-- **The pulses that one pair sees**, with the total momentum `P` and the offset `x`. -/
noncomputable def «at» (M : TwoMasses) (P x : Space3) : BraggLasers := B.seen (M.μ₁ • P + x) (M.μ₂ • P - x)

/-- The sum of the laser phases of the two mirror pulses. It is the same for all atoms. -/
noncomputable def phase : ℝ := B.lasers.phase₁ + B.lasers.phase₂

end BraggBeams

lemma scale_one (S : PulseShape) {r : ℝ} (hr : 0 ≤ r) (h : r = 1) : S.scale hr = S := by
  subst h
  cases S
  simp [PulseShape.scale]

/-- Beams without a profile are the lasers themselves. -/
@[simp] lemma BraggBeams.at_uniform (B : BraggLasers) (M : TwoMasses) (P x : Space3) : (uniform B).at M P x = B := by
  cases B
  simp only [BraggBeams.at, BraggBeams.seen, uniform, BraggLasers.scale, scale_one _ _ (rfl : BeamProfile.flat.strength _ = 1)]

/-! ## B. What the pulses do from pair to pair -/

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

/-- The same for a mirror pulse, a flight and a splitting pulse. -/
lemma continuous_atomPulses_scale (S S' : PulseShape) {r r' Δ : α → ℝ} (cr : Continuous r) (r0 : ∀ a, 0 ≤ r a) (cr' : Continuous r')
    (r0' : ∀ a, 0 ≤ r' a) (hΔ : Continuous Δ) {d₀ d₁ : α → ℂ} (h₀ : Continuous d₀) (h₁ : Continuous d₁) (χ φ : ℝ) (i j : Fin 2) :
    Continuous fun a => atomPulses (S.scale (r0 a)) (S'.scale (r0' a)) χ (Δ a) (d₀ a) (d₁ a) φ i j := by
  have c1 := fun i j => continuous_wholePulse_scale S cr r0 hΔ φ i j
  have c2 := fun i j => continuous_wholePulse_scale S' cr' r0' hΔ χ i j
  have e : ∀ a k, (!![d₀ a, 0; 0, d₁ a] * wholePulse (S'.scale (r0' a)) (Δ a) χ) k j = ![d₀ a, d₁ a] k * wholePulse (S'.scale (r0' a)) (Δ a) χ k j :=
    fun a k => by fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [atomPulses, Matrix.mul_apply (M := wholePulse _ _ _), Fin.sum_univ_two, e, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact ((c1 i 0).mul (h₀.mul (c2 0 j))).add ((c1 i 1).mul (h₁.mul (c2 1 j)))

variable (M : TwoMasses) (B : BraggBeams) (P₀ p p' : Space3) (t φ : ℝ)

/-- **What the beams do to an atom changes continuously from pair to pair.** -/
theorem continuous_beamPulses {f g : α → Space3} (hf : Continuous f) (hg : Continuous g) (i j : Fin 2) :
    Continuous (fun a => pulses₁ M (B.at M (f a) (g a)) P₀ p p' t φ (f a) (g a) i j) ∧
      Continuous fun a => pulses₂ M (B.at M (f a) (g a)) P₀ p p' t φ (f a) (g a) i j := by
  obtain ⟨c1, c2⟩ := continuous_doppler M hf hg P₀ (p' - p)
  have k1 : Continuous fun a => M.μ₁ • f a + g a := by fun_prop
  have k2 : Continuous fun a => M.μ₂ • f a - g a := by fun_prop
  constructor
  · refine continuous_atomPulses_scale B.lasers.split₁ B.lasers.mirror₁ (B.split₁.cont.comp k1) (fun a => B.split₁.nonneg _) (B.mirror₁.cont.comp k1)
      (fun a => B.mirror₁.nonneg _) c1 ?_ ?_ _ _ i j <;> exact (continuous_energyPhase _ _).comp (by fun_prop)
  · refine continuous_atomPulses_scale B.lasers.split₂ B.lasers.mirror₂ (B.split₂.cont.comp k2) (fun a => B.split₂.nonneg _) (B.mirror₂.cont.comp k2)
      (fun a => B.mirror₂.nonneg _) c2 ?_ ?_ _ _ i j <;> exact (continuous_energyPhase _ _).comp (by fun_prop)

end Continuity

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

/-- **Good enough pulses are cheap**, whatever their shapes, with one list of errors for all of them. -/
theorem exists_cheap_errors {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F) (D0 : 0 ≤ D) : ∃ V₀ > (0 : ℝ), ∀ T : ℝ, 0 ≤ T → ∃ E : PulseErrors,
    F * E.cost D ≤ ε ∧ E.mismatch ^ 2 ≤ ε ∧ ∀ B : BraggLasers, B.split₁.duration ≤ T → B.Within V₀ → E.Covers B := by
  obtain ⟨C, hC⟩ : ∃ C, C = 36 * (1 + 2 * D) ^ 2 + 44 * (1 + 2 * D ^ 2) ^ 2 := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = min (1 / 10) (ε / (F * C + 1)) := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  have V1 : V ≤ 1 / 10 := by rw [hV]; exact min_le_left _ _
  have V2 : V * (F * C + 1) ≤ ε := by rw [← le_div_iff₀ (by positivity), hV]; exact min_le_right _ _
  have FC : 0 ≤ V * (F * C) := by positivity
  refine ⟨V, V0, fun T hT => ⟨PulseErrors.ofDurations (T := T) (G := V) (a₁ := V) (a₂ := V) (a := V) (a' := V) (V₁ := V) (V₂ := V) (V := V) (V' := V)
    ⟨⟨hT, V0.le⟩, ⟨V0.le, V0.le⟩, V0.le, V0.le⟩ ⟨V0.le, V0.le⟩, ?_, ?_, fun B hB h => PulseErrors.ofDurations_covers _ _ (by linarith) (by linarith)
      (by linarith) (by linarith) hB h.match_split.le h.mirror₁_area.le h.mirror₂_area.le h.split₁_area.le h.split₂_area.le h.mirror₁_short.le
      h.mirror₂_short.le h.split₁_short.le h.split₂_short.le⟩⟩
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
    simp only [PulseErrors.cost, PulseErrors.ofDurations, abs_of_nonneg D0, ← hr]
    have := mul_le_mul_of_nonneg_left h1 F0
    linarith
  · simp only [PulseErrors.ofDurations]
    nlinarith

/-- The same for one set of pulses. -/
theorem exists_cheap {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F) (D0 : 0 ≤ D) :
    ∃ V₀ > (0 : ℝ), ∀ B : BraggLasers, B.Within V₀ → F * B.cost D ≤ ε ∧ B.mismatch ^ 2 ≤ ε := by
  obtain ⟨V₀, hV₀, h⟩ := exists_cheap_errors hε F0 D0
  refine ⟨V₀, hV₀, fun B hB => ?_⟩
  obtain ⟨E, h1, h2, h3⟩ := h B.split₁.duration B.split₁.duration_nonneg
  have c := h3 B le_rfl hB
  exact ⟨(mul_le_mul_of_nonneg_left (c.cost_le D) F0).trans h1, (pow_le_pow_left₀ B.mismatch_nonneg c.mismatch 2).trans h2⟩

end BraggLasers

/-! ## D. Beams that are good enough -/

/-- **Pulses with equal splitting pulses, errors of the areas of at most `a`, `a₁`, `a₂`, and mean square durations of at most `V`, `V₁`, `V₂`.** -/
structure BraggLasers.Regular (B : BraggLasers) (a a₁ a₂ V V₁ V₂ : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : |B.split₁.area - Real.pi / 2| ≤ a
  mirror₁ : |B.mirror₁.area - Real.pi| ≤ a₁
  mirror₂ : |B.mirror₂.area - Real.pi| ≤ a₂
  split_short : B.split₁.meanSquare ≤ V
  mirror₁_short : B.mirror₁.meanSquare ≤ V₁
  mirror₂_short : B.mirror₂.meanSquare ≤ V₂


namespace BraggBeams

/-- **Beams with errors of at most `E`** for every pair with a total momentum in `W` and an offset below `r`. `χ` is their laser phase. -/
structure Fits (B : BraggBeams) (M : TwoMasses) (E : PulseErrors) (χ : ℝ) (W : Set Space3) (r : ℝ) : Prop where
  phase : B.phase = χ
  covers : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → E.Covers (B.at M P x)

/-- **Beams that are good enough within `ε`** for every pair with a total momentum in `W` and an offset below `r`. The splitting pulses take at most
the time `u`, and `χ` is the laser phase. -/
structure Good (B : BraggBeams) (M : TwoMasses) (ε u χ : ℝ) (W : Set Space3) (r : ℝ) : Prop where
  phase : B.phase = χ
  duration : B.lasers.split₁.duration ≤ u
  within : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → (B.at M P x).Within ε

/-- Lasers with the exact areas `π/2` and `π`, equal splitting pulses, and mean square durations below `ε`. -/
structure Exact (B : BraggLasers) (ε : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : B.split₁.area = Real.pi / 2
  mirror₁ : B.mirror₁.area = Real.pi
  mirror₂ : B.mirror₂.area = Real.pi
  split_short : B.split₁.meanSquare < ε
  mirror₁_short : B.mirror₁.meanSquare < ε
  mirror₂_short : B.mirror₂.meanSquare < ε

/-- **Strengths that are right within a small part `e`** where the two atoms are make good enough pulses for this pair. -/
theorem within_of_strength {B : BraggBeams} {ε e : ℝ} (h : Exact B.lasers ε) (he : 4 * e < ε) (he1 : e < 1) {κ₁ κ₂ : Space3}
    (e₁ : |B.split₁.strength κ₁ - 1| ≤ e) (e₂ : |B.split₂.strength κ₂ - 1| ≤ e) (e₁' : |B.mirror₁.strength κ₁ - 1| ≤ e)
    (e₂' : |B.mirror₂.strength κ₂ - 1| ≤ e) : (B.seen κ₁ κ₂).Within ε := by
  have pos : ∀ {r : ℝ}, |r - 1| ≤ e → 0 < r := fun {r} hr => by linarith [(abs_le.1 hr).1]
  exact B.lasers.within_scale h.same h.split h.mirror₁ h.mirror₂ h.split_short h.mirror₁_short h.mirror₂_short (pos e₁) (pos e₂) (pos e₁') (pos e₂')
    e₁ e₂ e₁' e₂' he

/-- Four Gaussian beams with the width `b`, with their middles at the mean momenta of the atoms for the mean total momentum `P₀`. -/
noncomputable def gaussian (B : BraggLasers) (M : TwoMasses) (P₀ : Space3) (b : ℝ) : BraggBeams :=
  ⟨B, .gaussian (M.μ₁ • P₀) b, .gaussian (M.μ₂ • P₀) b, .gaussian (M.μ₁ • P₀) b, .gaussian (M.μ₂ • P₀) b⟩

/-- **Gaussian beams that are much wider than the spread of the atoms are good enough** for every pair in the window. -/
theorem within_gaussian {B : BraggLasers} {ε w r b : ℝ} (h : Exact B ε) (hb : 0 < b) (h1 : (w + r) ^ 2 < b ^ 2) (h4 : 4 * (w + r) ^ 2 < ε * b ^ 2)
    (M : TwoMasses) {P₀ P x : Space3} (hP : P ∈ Metric.ball P₀ w) (hx : ‖x‖ < r) : ((gaussian B M P₀ b).at M P x).Within ε := by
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
  have g : ∀ {κ κ₀ : Space3}, ‖κ - κ₀‖ ≤ w + r → |(BeamProfile.gaussian κ₀ b).strength κ - 1| ≤ (w + r) ^ 2 / b ^ 2 := fun {κ κ₀} hκ =>
    (BeamProfile.abs_gaussian_sub_one_le κ₀ b κ).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hκ 2) b2.le)
  exact within_of_strength (B := gaussian B M P₀ b) h (by rw [← mul_div_assoc, div_lt_iff₀ b2]; exact h4) ((div_lt_one b2).2 h1) (g k₁) (g k₂) (g k₁) (g k₂)

/-- **Wide enough Gaussian beams are good enough**, for a window of any radius `w`. -/
theorem exists_wide_enough {B : BraggLasers} {ε : ℝ} (h : Exact B ε) (hε : 0 < ε) (M : TwoMasses) (P₀ : Space3) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    ∃ b₀ > (0 : ℝ), ∀ b > b₀, (gaussian B M P₀ b).Good M ε B.split₁.duration (B.phase₁ + B.phase₂) (Metric.ball P₀ w) r := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 2 / Real.sqrt ε := ⟨_, rfl⟩
  have s0 := Real.sqrt_pos.2 hε
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : 1 ≤ c := by rw [hc]; linarith [div_pos two_pos s0]
  have c2 : 4 ≤ ε * c ^ 2 := by
    have h1 : 2 ≤ Real.sqrt ε * c := by rw [hc, mul_add, mul_div_cancel₀ _ s0.ne']; linarith
    have h2 := pow_le_pow_left₀ zero_le_two h1 2
    rw [mul_pow, Real.sq_sqrt hε.le] at h2
    linarith
  refine ⟨(w + r) * c, by positivity, fun b hb => ⟨rfl, le_rfl, fun P hP x hx => ?_⟩⟩
  have b0 : 0 < b := lt_trans (by positivity) hb
  have h2 := pow_lt_pow_left₀ hb (by positivity) two_ne_zero
  rw [mul_pow] at h2
  have wr : 0 < (w + r) ^ 2 := by positivity
  refine within_gaussian h b0 ?_ ?_ M hP hx
  · exact lt_of_le_of_lt (le_mul_of_one_le_right wr.le (one_le_pow₀ c1)) h2
  · have h3 := mul_lt_mul_of_pos_left h2 hε
    have h4 := mul_le_mul_of_nonneg_left c2 wr.le
    linarith

end BraggBeams

end PhyslibColdAtoms.Scattering
