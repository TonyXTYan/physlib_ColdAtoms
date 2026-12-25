# Laser beams with a profile

Module `PhyslibColdAtoms.Scattering.LaserBeams`, source [`PhyslibColdAtoms/Scattering/LaserBeams.lean`](../../../PhyslibColdAtoms/Scattering/LaserBeams.lean).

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

## A. The profile of a beam

### `PhyslibColdAtoms.Scattering.BeamProfile`

**The strength of a laser beam where an atom is**, over the one that the pulse is made for, as a function of the momentum of the atom.

```lean
structure PhyslibColdAtoms.Scattering.BeamProfile : Type
```

Definition:

```lean
structure BeamProfile where
  strength : Space3 → ℝ
  cont : Continuous strength
  nonneg : ∀ κ, 0 ≤ strength κ
```

### `PhyslibColdAtoms.Scattering.BeamProfile.flat`

The same strength everywhere.

```lean
def PhyslibColdAtoms.Scattering.BeamProfile.flat : PhyslibColdAtoms.Scattering.BeamProfile
```

Definition:

```lean
def flat : BeamProfile := ⟨fun _ => 1, continuous_const, fun _ => zero_le_one⟩
```

### `PhyslibColdAtoms.Scattering.BeamProfile.gaussian`

**A Gaussian beam** with its middle at the atoms with the momentum `κ₀`. Its strength falls to `1/e` for the momenta a distance `b` away.

```lean
def PhyslibColdAtoms.Scattering.BeamProfile.gaussian (κ₀ : PhyslibColdAtoms.Scattering.Space3) (b : ℝ) :
  PhyslibColdAtoms.Scattering.BeamProfile
```

Definition:

```lean
noncomputable def gaussian (κ₀ : Space3) (b : ℝ) : BeamProfile :=
  ⟨fun κ => Real.exp (-(‖κ - κ₀‖ ^ 2 / b ^ 2)), by fun_prop, fun _ => (Real.exp_pos _).le⟩
```

### `PhyslibColdAtoms.Scattering.BeamProfile.abs_gaussian_sub_one_le`

Near its middle a Gaussian beam has nearly its full strength.

```lean
theorem PhyslibColdAtoms.Scattering.BeamProfile.abs_gaussian_sub_one_le
  (κ₀ : PhyslibColdAtoms.Scattering.Space3) (b : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) :
  |(PhyslibColdAtoms.Scattering.BeamProfile.gaussian κ₀ b).strength κ - 1| ≤ ‖κ - κ₀‖ ^ 2 / b ^ 2
```

### `PhyslibColdAtoms.Scattering.BraggBeams`

**Four laser pulses with a profile each**: the pulses of the first and of the second atom, as a function of the atom's own momentum.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams : Type
```

Definition:

```lean
structure BraggBeams where
  lasers : BraggLasers
  split₁ : BeamProfile
  split₂ : BeamProfile
  mirror₁ : BeamProfile
  mirror₂ : BeamProfile
```

### `PhyslibColdAtoms.Scattering.BraggBeams.uniform`

The same pulses for all atoms.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.uniform (B : PhyslibColdAtoms.Scattering.BraggLasers) :
  PhyslibColdAtoms.Scattering.BraggBeams
```

Definition:

```lean
def uniform (B : BraggLasers) : BraggBeams := ⟨B, .flat, .flat, .flat, .flat⟩
```

### `PhyslibColdAtoms.Scattering.BraggBeams.seen`

The pulses that two atoms with the momenta `κ₁` and `κ₂` see.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.seen (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (κ₁ κ₂ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.BraggLasers
```

Definition:

```lean
def seen (κ₁ κ₂ : Space3) : BraggLasers :=
  B.lasers.scale (B.split₁.nonneg κ₁) (B.split₂.nonneg κ₂) (B.mirror₁.nonneg κ₁) (B.mirror₂.nonneg κ₂)
```

### `PhyslibColdAtoms.Scattering.BraggBeams.at`

**The pulses that one pair sees**, with the total momentum `P` and the offset `x`.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.at (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.BraggLasers
```

Definition:

```lean
noncomputable def «at» (M : TwoMasses) (P x : Space3) : BraggLasers := B.seen (M.μ₁ • P + x) (M.μ₂ • P - x)
```

### `PhyslibColdAtoms.Scattering.BraggBeams.phase`

The sum of the laser phases of the two mirror pulses. It is the same for all atoms.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.phase (B : PhyslibColdAtoms.Scattering.BraggBeams) : ℝ
```

Definition:

```lean
noncomputable def phase : ℝ := B.lasers.phase₁ + B.lasers.phase₂
```

### `PhyslibColdAtoms.Scattering.scale_one`

```lean
theorem PhyslibColdAtoms.Scattering.scale_one (S : PhyslibQuantumMechanics.Bragg.PulseShape) {r : ℝ}
  (hr : 0 ≤ r) (h : r = 1) : S.scale hr = S
```

Hypotheses:

- `hr : 0 ≤ r`
- `h : r = 1`

### `PhyslibColdAtoms.Scattering.BraggBeams.at_uniform`

Beams without a profile are the lasers themselves.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.at_uniform (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P x : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.BraggBeams.uniform B).at M P x = B
```

## B. What the pulses do from pair to pair

### `PhyslibColdAtoms.Scattering.continuous_wholePulse_scale`

The matrix of a pulse changes continuously with its strength and its detuning.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_wholePulse_scale.{u_1} {α : Type u_1} [TopologicalSpace α]
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) {r Δ : α → ℝ} (cr : Continuous r)
  (r0 : ∀ (a : α), 0 ≤ r a) (hΔ : Continuous Δ) (φ : ℝ) (i j : Fin 2) :
  Continuous fun a => PhyslibColdAtoms.Scattering.wholePulse (S.scale ⋯) (Δ a) φ i j
```

Hypotheses:

- `cr : Continuous r`
- `r0 : ∀ (a : α), 0 ≤ r a`
- `hΔ : Continuous Δ`

### `PhyslibColdAtoms.Scattering.continuous_atomPulses_scale`

The same for a mirror pulse, a flight and a splitting pulse.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_atomPulses_scale.{u_1} {α : Type u_1} [TopologicalSpace α]
  (S S' : PhyslibQuantumMechanics.Bragg.PulseShape) {r r' Δ : α → ℝ} (cr : Continuous r)
  (r0 : ∀ (a : α), 0 ≤ r a) (cr' : Continuous r') (r0' : ∀ (a : α), 0 ≤ r' a) (hΔ : Continuous Δ)
  {d₀ d₁ : α → ℂ} (h₀ : Continuous d₀) (h₁ : Continuous d₁) (χ φ : ℝ) (i j : Fin 2) :
  Continuous fun a =>
    PhyslibColdAtoms.Scattering.atomPulses (S.scale ⋯) (S'.scale ⋯) χ (Δ a) (d₀ a) (d₁ a) φ i j
```

Hypotheses:

- `cr : Continuous r`
- `r0 : ∀ (a : α), 0 ≤ r a`
- `cr' : Continuous r'`
- `r0' : ∀ (a : α), 0 ≤ r' a`
- `hΔ : Continuous Δ`
- `h₀ : Continuous d₀`
- `h₁ : Continuous d₁`

### `PhyslibColdAtoms.Scattering.continuous_beamPulses`

**What the beams do to an atom changes continuously from pair to pair.**

```lean
theorem PhyslibColdAtoms.Scattering.continuous_beamPulses.{u_1} {α : Type u_1} [TopologicalSpace α]
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (t φ : ℝ)
  {f g : α → PhyslibColdAtoms.Scattering.Space3} (hf : Continuous f) (hg : Continuous g)
  (i j : Fin 2) :
  (Continuous fun a =>
      PhyslibColdAtoms.Scattering.pulses₁ M (B.at M (f a) (g a)) P₀ p p' t φ (f a) (g a) i j) ∧
    Continuous fun a =>
      PhyslibColdAtoms.Scattering.pulses₂ M (B.at M (f a) (g a)) P₀ p p' t φ (f a) (g a) i j
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`

## C. The errors of the pulses in numbers

### `PhyslibColdAtoms.Scattering.PulseErrors`

**The numbers that decide what four pulses cost in `S`.** `miss₁`, `miss₂` bound the amplitudes `|cos(A/2)|` that the mirror pulses miss on resonance, and
`time₁`, `time₂` their `missTime`. `bias₁`, `bias₂` bound the biases `|cos A|` of the splitting pulses on resonance, and `tip₁`, `tip₂` their
`tipArea`. `mismatch` bounds the difference of the two splitting pulses, and `duration` their duration.

```lean
structure PhyslibColdAtoms.Scattering.PulseErrors : Type
```

Definition:

```lean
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
```

### `PhyslibColdAtoms.Scattering.PulseErrors.cost`

**What pulses with these errors cost in `S`** at most, for the size `D` of the Doppler shift, as in `BraggLasers.cost`.

```lean
def PhyslibColdAtoms.Scattering.PulseErrors.cost (E : PhyslibColdAtoms.Scattering.PulseErrors) (D : ℝ) :
  ℝ
```

Definition:

```lean
noncomputable def cost (D : ℝ) : ℝ := 18 * ((E.miss₁ + |D| * E.time₁) ^ 2 + (E.miss₂ + |D| * E.time₂) ^ 2) +
  22 * ((E.bias₁ + D ^ 2 * E.tip₁) ^ 2 + (E.bias₂ + D ^ 2 * E.tip₂) ^ 2)
```

### `PhyslibColdAtoms.Scattering.PulseErrors.Covers`

The errors of the pulses `B` are at most `E`.

```lean
structure PhyslibColdAtoms.Scattering.PulseErrors.Covers (E : PhyslibColdAtoms.Scattering.PulseErrors)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) : Prop
```

Definition:

```lean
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
```

### `PhyslibColdAtoms.Scattering.PulseErrors.Covers.parts`

The amplitudes that the mirror pulses miss, and the biases of the splitting pulses.

```lean
theorem PhyslibColdAtoms.Scattering.PulseErrors.Covers.parts {E : PhyslibColdAtoms.Scattering.PulseErrors}
  {B : PhyslibColdAtoms.Scattering.BraggLasers} (h : E.Covers B) (D : ℝ) :
  (PhyslibColdAtoms.Scattering.mirrorMiss B.mirror₁ D ≤ E.miss₁ + |D| * E.time₁ ∧
      PhyslibColdAtoms.Scattering.mirrorMiss B.mirror₂ D ≤ E.miss₂ + |D| * E.time₂) ∧
    PhyslibColdAtoms.Scattering.splitBias B.split₁ D ≤ E.bias₁ + D ^ 2 * E.tip₁ ∧
      PhyslibColdAtoms.Scattering.splitBias B.split₂ D ≤ E.bias₂ + D ^ 2 * E.tip₂
```

Hypotheses:

- `h : E.Covers B`

### `PhyslibColdAtoms.Scattering.PulseErrors.Covers.cost_le`

The pulses cost at most what the numbers say.

```lean
theorem PhyslibColdAtoms.Scattering.PulseErrors.Covers.cost_le {E : PhyslibColdAtoms.Scattering.PulseErrors}
  {B : PhyslibColdAtoms.Scattering.BraggLasers} (h : E.Covers B) (D : ℝ) : B.cost D ≤ E.cost D
```

Hypotheses:

- `h : E.Covers B`

### `PhyslibColdAtoms.Scattering.PulseErrors.ofDurations`

**The errors from the areas and the mean square durations.** The areas of the mirror pulses are off by at most `a₁`, `a₂`, those of the splitting
pulses by at most `a`, `a'`, and `V₁`, `V₂`, `V`, `V'` are the mean square durations.

```lean
def PhyslibColdAtoms.Scattering.PulseErrors.ofDurations {T G a₁ a₂ a a' V₁ V₂ V V' : ℝ}
  (h : (0 ≤ T ∧ 0 ≤ G) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a') (hV : 0 ≤ V ∧ 0 ≤ V') :
  PhyslibColdAtoms.Scattering.PulseErrors
```

Definition:

```lean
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
```

### `PhyslibColdAtoms.Scattering.PulseErrors.ofDurations_covers`

```lean
theorem PhyslibColdAtoms.Scattering.PulseErrors.ofDurations_covers {T G a₁ a₂ a a' V₁ V₂ V V' : ℝ}
  (h : (0 ≤ T ∧ 0 ≤ G) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a') (hV : 0 ≤ V ∧ 0 ≤ V')
  (s₁ : a₁ ≤ 3 / 10) (s₂ : a₂ ≤ 3 / 10) (s : a ≤ 3 / 20) (s' : a' ≤ 3 / 20)
  {B : PhyslibColdAtoms.Scattering.BraggLasers} (hT : B.split₁.duration ≤ T) (hG : B.mismatch ≤ G)
  (e₁ : |B.mirror₁.area - Real.pi| ≤ a₁) (e₂ : |B.mirror₂.area - Real.pi| ≤ a₂)
  (e : |B.split₁.area - Real.pi / 2| ≤ a) (e' : |B.split₂.area - Real.pi / 2| ≤ a')
  (v₁ : B.mirror₁.meanSquare ≤ V₁) (v₂ : B.mirror₂.meanSquare ≤ V₂) (v : B.split₁.meanSquare ≤ V)
  (v' : B.split₂.meanSquare ≤ V') :
  (PhyslibColdAtoms.Scattering.PulseErrors.ofDurations h hV).Covers B
```

Hypotheses:

- `h : (0 ≤ T ∧ 0 ≤ G) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a'`
- `hV : 0 ≤ V ∧ 0 ≤ V'`
- `s₁ : a₁ ≤ 3 / 10`
- `s₂ : a₂ ≤ 3 / 10`
- `s : a ≤ 3 / 20`
- `s' : a' ≤ 3 / 20`
- `hT : B.split₁.duration ≤ T`
- `hG : B.mismatch ≤ G`
- `e₁ : |B.mirror₁.area - Real.pi| ≤ a₁`
- `e₂ : |B.mirror₂.area - Real.pi| ≤ a₂`
- `e : |B.split₁.area - Real.pi / 2| ≤ a`
- `e' : |B.split₂.area - Real.pi / 2| ≤ a'`
- `v₁ : B.mirror₁.meanSquare ≤ V₁`
- `v₂ : B.mirror₂.meanSquare ≤ V₂`
- `v : B.split₁.meanSquare ≤ V`
- `v' : B.split₂.meanSquare ≤ V'`

### `PhyslibColdAtoms.Scattering.BraggLasers.errors`

The errors of four given pulses.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.errors (B : PhyslibColdAtoms.Scattering.BraggLasers) :
  PhyslibColdAtoms.Scattering.PulseErrors
```

Definition:

```lean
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
```

### `PhyslibColdAtoms.Scattering.BraggLasers.covers_errors`

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.covers_errors
  (B : PhyslibColdAtoms.Scattering.BraggLasers) : B.errors.Covers B
```

### `PhyslibColdAtoms.Scattering.BraggLasers.cost_errors`

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.cost_errors (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (D : ℝ) : B.errors.cost D = B.cost D
```

### `PhyslibColdAtoms.Scattering.BraggLasers.exists_cheap_errors`

**Good enough pulses are cheap**, whatever their shapes, with one list of errors for all of them.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.exists_cheap_errors {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F)
  (D0 : 0 ≤ D) :
  ∃ V₀ > 0,
    ∀ (T : ℝ),
      0 ≤ T →
        ∃ E,
          F * E.cost D ≤ ε ∧
            E.mismatch ^ 2 ≤ ε ∧
              ∀ (B : PhyslibColdAtoms.Scattering.BraggLasers),
                B.split₁.duration ≤ T → B.Within V₀ → E.Covers B
```

Hypotheses:

- `hε : 0 < ε`
- `F0 : 0 ≤ F`
- `D0 : 0 ≤ D`

### `PhyslibColdAtoms.Scattering.BraggLasers.exists_cheap`

The same for one set of pulses.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.exists_cheap {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F)
  (D0 : 0 ≤ D) :
  ∃ V₀ > 0,
    ∀ (B : PhyslibColdAtoms.Scattering.BraggLasers),
      B.Within V₀ → F * B.cost D ≤ ε ∧ B.mismatch ^ 2 ≤ ε
```

Hypotheses:

- `hε : 0 < ε`
- `F0 : 0 ≤ F`
- `D0 : 0 ≤ D`

## D. Beams that are good enough

### `PhyslibColdAtoms.Scattering.BraggLasers.Regular`

**Pulses with equal splitting pulses, errors of the areas of at most `a`, `a₁`, `a₂`, and mean square durations of at most `V`, `V₁`, `V₂`.**

```lean
structure PhyslibColdAtoms.Scattering.BraggLasers.Regular (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (a a₁ a₂ V V₁ V₂ : ℝ) : Prop
```

Definition:

```lean
structure BraggLasers.Regular (B : BraggLasers) (a a₁ a₂ V V₁ V₂ : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : |B.split₁.area - Real.pi / 2| ≤ a
  mirror₁ : |B.mirror₁.area - Real.pi| ≤ a₁
  mirror₂ : |B.mirror₂.area - Real.pi| ≤ a₂
  split_short : B.split₁.meanSquare ≤ V
  mirror₁_short : B.mirror₁.meanSquare ≤ V₁
  mirror₂_short : B.mirror₂.meanSquare ≤ V₂
```

### `PhyslibColdAtoms.Scattering.BraggBeams.Fits`

**Beams with errors of at most `E`** for every pair with a total momentum in `W` and an offset below `r`. `χ` is their laser phase.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams.Fits (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (E : PhyslibColdAtoms.Scattering.PulseErrors) (χ : ℝ)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (r : ℝ) : Prop
```

Definition:

```lean
structure Fits (B : BraggBeams) (M : TwoMasses) (E : PulseErrors) (χ : ℝ) (W : Set Space3) (r : ℝ) : Prop where
  phase : B.phase = χ
  covers : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → E.Covers (B.at M P x)
```

### `PhyslibColdAtoms.Scattering.BraggBeams.Good`

**Beams that are good enough within `ε`** for every pair with a total momentum in `W` and an offset below `r`. The splitting pulses take at most
the time `u`, and `χ` is the laser phase.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams.Good (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (ε u χ : ℝ)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (r : ℝ) : Prop
```

Definition:

```lean
structure Good (B : BraggBeams) (M : TwoMasses) (ε u χ : ℝ) (W : Set Space3) (r : ℝ) : Prop where
  phase : B.phase = χ
  duration : B.lasers.split₁.duration ≤ u
  within : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → (B.at M P x).Within ε
```

### `PhyslibColdAtoms.Scattering.BraggBeams.Exact`

Lasers with the exact areas `π/2` and `π`, equal splitting pulses, and mean square durations below `ε`.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams.Exact (B : PhyslibColdAtoms.Scattering.BraggLasers) (ε : ℝ) :
  Prop
```

Definition:

```lean
structure Exact (B : BraggLasers) (ε : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : B.split₁.area = Real.pi / 2
  mirror₁ : B.mirror₁.area = Real.pi
  mirror₂ : B.mirror₂.area = Real.pi
  split_short : B.split₁.meanSquare < ε
  mirror₁_short : B.mirror₁.meanSquare < ε
  mirror₂_short : B.mirror₂.meanSquare < ε
```

### `PhyslibColdAtoms.Scattering.BraggBeams.within_of_strength`

**Strengths that are right within a small part `e`** where the two atoms are make good enough pulses for this pair.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.within_of_strength
  {B : PhyslibColdAtoms.Scattering.BraggBeams} {ε e : ℝ}
  (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B.lasers ε) (he : 4 * e < ε) (he1 : e < 1)
  {κ₁ κ₂ : PhyslibColdAtoms.Scattering.Space3} (e₁ : |B.split₁.strength κ₁ - 1| ≤ e)
  (e₂ : |B.split₂.strength κ₂ - 1| ≤ e) (e₁' : |B.mirror₁.strength κ₁ - 1| ≤ e)
  (e₂' : |B.mirror₂.strength κ₂ - 1| ≤ e) : (B.seen κ₁ κ₂).Within ε
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B.lasers ε`
- `he : 4 * e < ε`
- `he1 : e < 1`
- `e₁ : |B.split₁.strength κ₁ - 1| ≤ e`
- `e₂ : |B.split₂.strength κ₂ - 1| ≤ e`
- `e₁' : |B.mirror₁.strength κ₁ - 1| ≤ e`
- `e₂' : |B.mirror₂.strength κ₂ - 1| ≤ e`

### `PhyslibColdAtoms.Scattering.BraggBeams.gaussian`

Four Gaussian beams with the width `b`, with their middles at the mean momenta of the atoms for the mean total momentum `P₀`.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.gaussian (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3) (b : ℝ) :
  PhyslibColdAtoms.Scattering.BraggBeams
```

Definition:

```lean
noncomputable def gaussian (B : BraggLasers) (M : TwoMasses) (P₀ : Space3) (b : ℝ) : BraggBeams :=
  ⟨B, .gaussian (M.μ₁ • P₀) b, .gaussian (M.μ₂ • P₀) b, .gaussian (M.μ₁ • P₀) b, .gaussian (M.μ₂ • P₀) b⟩
```

### `PhyslibColdAtoms.Scattering.BraggBeams.within_gaussian`

**Gaussian beams that are much wider than the spread of the atoms are good enough** for every pair in the window.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.within_gaussian {B : PhyslibColdAtoms.Scattering.BraggLasers}
  {ε w r b : ℝ} (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B ε) (hb : 0 < b)
  (h1 : (w + r) ^ 2 < b ^ 2) (h4 : 4 * (w + r) ^ 2 < ε * b ^ 2)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) {P₀ P x : PhyslibColdAtoms.Scattering.Space3}
  (hP : P ∈ Metric.ball P₀ w) (hx : ‖x‖ < r) :
  ((PhyslibColdAtoms.Scattering.BraggBeams.gaussian B M P₀ b).at M P x).Within ε
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B ε`
- `hb : 0 < b`
- `h1 : (w + r) ^ 2 < b ^ 2`
- `h4 : 4 * (w + r) ^ 2 < ε * b ^ 2`
- `hP : P ∈ Metric.ball P₀ w`
- `hx : ‖x‖ < r`

### `PhyslibColdAtoms.Scattering.BraggBeams.exists_wide_enough`

**Wide enough Gaussian beams are good enough**, for a window of any radius `w`.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.exists_wide_enough
  {B : PhyslibColdAtoms.Scattering.BraggLasers} {ε : ℝ}
  (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B ε) (hε : 0 < ε)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3) {w r : ℝ}
  (hw : 0 < w) (hr : 0 < r) :
  ∃ b₀ > 0,
    ∀ b > b₀,
      (PhyslibColdAtoms.Scattering.BraggBeams.gaussian B M P₀ b).Good M ε B.split₁.duration
        (B.phase₁ + B.phase₂) (Metric.ball P₀ w) r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B ε`
- `hε : 0 < ε`
- `hw : 0 < w`
- `hr : 0 < r`
