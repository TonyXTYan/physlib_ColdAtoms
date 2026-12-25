# Laser beams with a profile

Module `PhyslibColdAtoms.Scattering.LaserBeams`, source [`PhyslibColdAtoms/Scattering/LaserBeams.lean`](../../../PhyslibColdAtoms/Scattering/LaserBeams.lean).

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

## B. What a sequence of pulses does to a pair

### `PhyslibColdAtoms.Scattering.PulseSequence`

**A sequence of laser pulses for the two atoms**: what it does to each atom, as a function of the atom's own momentum `κ` up to `p` or `p'`, and `-p` or
`-p'` for the second one. The lasers are on resonance for the total momentum `P₀`, the flight after the mirror pulse takes the time `t`, and the splitting
pulse has the laser phase `φ`. `phase` is the sum of the laser phases of the two mirror pulses.

```lean
structure PhyslibColdAtoms.Scattering.PulseSequence (M : PhyslibColdAtoms.Scattering.TwoMasses) : Type
```

Definition:

```lean
structure PulseSequence (M : TwoMasses) where
  first : Space3 → Space3 → Space3 → ℝ → ℝ → Space3 → Branches
  second : Space3 → Space3 → Space3 → ℝ → ℝ → Space3 → Branches
  phase : ℝ
  complete₁ : ∀ P₀ p p' t φ κ, (first P₀ p p' t φ κ).Complete
  complete₂ : ∀ P₀ p p' t φ κ, (second P₀ p p' t φ κ).Complete
  cont₁ : ∀ P₀ p p' t φ k i j, Continuous fun κ => first P₀ p p' t φ κ k i j
  cont₂ : ∀ P₀ p p' t φ k i j, Continuous fun κ => second P₀ p p' t φ κ k i j
```

### `PhyslibColdAtoms.Scattering.PulseSequence.PriceAt`

**The pulses cost a pair at most `c`**, for the total momentum `P` and the offset `x`: the CHSH sum of this pair with crossed pairs and two delays of the
splitting pulses, as in `four_point_ge`. `κ` shares the mismatch of the two splitting pulses between the contrast and the price.

```lean
def PhyslibColdAtoms.Scattering.PulseSequence.PriceAt {M : PhyslibColdAtoms.Scattering.TwoMasses}
  (B : PhyslibColdAtoms.Scattering.PulseSequence M)
  (P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3) (κ c : ℝ) : Prop
```

Definition:

```lean
def PriceAt (P₀ p p' P x : Space3) (κ c : ℝ) : Prop :=
  ∀ σ > (0 : ℝ), ∀ τ > (0 : ℝ), ∀ (t T₁ T₂ : ℝ) (u v v' w : ℂ) (α : ℝ),
    2 * Real.sqrt 2 * ((1 + (κ + σ + κ * σ)) * (2 * (ph (α + M.flightPhase T₁ T₂ P₀ p p') * (ph (-(2 * B.phase)) *
        (conj (conj (energyPhase M.c t ‖p + x‖) * u) * (conj (energyPhase M.c t ‖p' + x‖) * w)))).re) -
          (κ + σ + κ * σ) * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
        ((1 + τ) * c + turnPrice κ σ (M.flightTurn T₁ T₂ P₀ (p' - p) P x)) * (‖u‖ ^ 2 + ‖w‖ ^ 2) - (4 + 16 / τ) * (‖v‖ ^ 2 + ‖v'‖ ^ 2) ≤
      bellS (fun φ₁ φ₂ => corr (branchProb (B.first P₀ p p' (t + T₁) φ₁ (M.μ₁ • P + x)) (B.second P₀ p p' (t + T₂) φ₂ (M.μ₂ • P - x)) (fourPair u v v' w))) α
        (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

### `PhyslibColdAtoms.Scattering.PulseSequence.PriceAt.mono`

```lean
theorem PhyslibColdAtoms.Scattering.PulseSequence.PriceAt.mono {M : PhyslibColdAtoms.Scattering.TwoMasses}
  {B : PhyslibColdAtoms.Scattering.PulseSequence M}
  {P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3} {κ c c' : ℝ} (h : B.PriceAt P₀ p p' P x κ c)
  (hc : c ≤ c') : B.PriceAt P₀ p p' P x κ c'
```

Hypotheses:

- `h : B.PriceAt P₀ p p' P x κ c`
- `hc : c ≤ c'`

### `PhyslibColdAtoms.Scattering.PulseSequence.priceAt_of`

From the Bell pairs and the biases of the two measurements to the price.

```lean
theorem PhyslibColdAtoms.Scattering.PulseSequence.priceAt_of {M : PhyslibColdAtoms.Scattering.TwoMasses}
  {B : PhyslibColdAtoms.Scattering.PulseSequence M} (L : PhyslibColdAtoms.Scattering.BraggLasers)
  (hL : B.phase = L.phase₁ + L.phase₂) {P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3} {κ c : ℝ}
  (hκ : 0 < κ) {βA βB : ℝ} (hβ : (βA + βB) ^ 2 ≤ c)
  (bA :
    ∀ (t φ : ℝ),
      |(B.first P₀ p p' t φ (M.μ₁ • P + x)).bias₀| ≤ βA ∧
        |(B.first P₀ p p' t φ (M.μ₁ • P + x)).bias₁| ≤ βA)
  (bB :
    ∀ (t φ : ℝ),
      |(B.second P₀ p p' t φ (M.μ₂ • P - x)).bias₀| ≤ βB ∧
        |(B.second P₀ p p' t φ (M.μ₂ • P - x)).bias₁| ≤ βB)
  (point :
    ∀ (t₁ t₂ : ℝ) (u w : ℂ) (α : ℝ),
      2 * √2 *
            ((1 + κ) *
                (2 *
                  (PhyslibQuantumMechanics.Bragg.ph α *
                      ((starRingEnd ℂ)
                                (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t₁
                                  ‖M.μ₁ • P + (p' + x)‖) *
                              PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t₁
                                ‖M.μ₁ • P + (p + x)‖ *
                            PhyslibQuantumMechanics.Bragg.ph (-(2 * L.phase₁)) *
                          ((starRingEnd ℂ)
                                (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t₂
                                  ‖M.μ₂ • P - (p' + x)‖) *
                              PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t₂
                                ‖M.μ₂ • P - (p + x)‖ *
                            PhyslibQuantumMechanics.Bragg.ph (-(2 * L.phase₂))) *
                        ((starRingEnd ℂ) u * w))).re) -
              κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
          c * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
        PhyslibQuantumMechanics.Bell.bellS
          (fun φ₁ φ₂ =>
            (B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).bias₀ *
                    (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).bias₀ *
                  ‖u‖ ^ 2 +
                (B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).bias₁ *
                    (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).bias₁ *
                  ‖w‖ ^ 2 +
              2 *
                ((B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).turn *
                      (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).turn *
                    ((starRingEnd ℂ) u * w)).re)
          α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)) :
  B.PriceAt P₀ p p' P x κ c
```

Hypotheses:

- `hL : B.phase = L.phase₁ + L.phase₂`
- `hκ : 0 < κ`
- `hβ : (βA + βB) ^ 2 ≤ c`
- `bA : ∀ (t φ : ℝ), |(B.first P₀ p p' t φ (M.μ₁ • P + x)).bias₀| ≤ βA ∧ |(B.first P₀ p p' t φ (M.μ₁ • P + x)).bias₁| ≤ βA`
- `bB : ∀ (t φ : ℝ), |(B.second P₀ p p' t φ (M.μ₂ • P - x)).bias₀| ≤ βB ∧ |(B.second P₀ p p' t φ (M.μ₂ • P - x)).bias₁| ≤ βB`
- `point : ∀ (t₁ t₂ : ℝ) (u w : ℂ) (α : ℝ), 2 * √2 * ((1 + κ) * (2 * (PhyslibQuantumMechanics.Bragg.ph α * ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p' + x)‖) * PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t₁ ‖M.μ₁ • P + (p + x)‖ * PhyslibQuantumMechanics.Bragg.ph (-(2 * L.phase₁)) * ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p' + x)‖) * PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t₂ ‖M.μ₂ • P - (p + x)‖ * PhyslibQuantumMechanics.Bragg.ph (-(2 * L.phase₂))) * ((starRingEnd ℂ) u * w))).re) - κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) - c * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤ PhyslibQuantumMechanics.Bell.bellS (fun φ₁ φ₂ => (B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).bias₀ * (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).bias₀ * ‖u‖ ^ 2 + (B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).bias₁ * (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).bias₁ * ‖w‖ ^ 2 + 2 * ((B.first P₀ p p' t₁ φ₁ (M.μ₁ • P + x)).turn * (B.second P₀ p p' t₂ φ₂ (M.μ₂ • P - x)).turn * ((starRingEnd ℂ) u * w)).re) α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)`

### `PhyslibColdAtoms.Scattering.doppler_own`

The detunings of the two atoms from their own momenta.

```lean
theorem PhyslibColdAtoms.Scattering.doppler_own (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) :
  M.doppler₁ P₀ q 0 (M.μ₁ • P + x) = M.doppler₁ P₀ q P x ∧
    M.doppler₂ P₀ q 0 (-(M.μ₂ • P - x)) = M.doppler₂ P₀ q P x
```

### `PhyslibColdAtoms.Scattering.continuous_doppler_own`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_doppler_own (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q : PhyslibColdAtoms.Scattering.Space3) :
  (Continuous fun κ => M.doppler₁ P₀ q 0 κ) ∧ Continuous fun κ => M.doppler₂ P₀ q 0 (-κ)
```

### `PhyslibColdAtoms.Scattering.BraggLasers.sequence`

**Lasers with the same strength everywhere.** All parts of an atom see the same pulses. So the sequence is one matrix for each momentum, and the missed parts may
interfere with the rest.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.sequence (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) : PhyslibColdAtoms.Scattering.PulseSequence M
```

Definition:

```lean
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
```

### `PhyslibColdAtoms.Scattering.BraggLasers.sequence_priceAt`

What they cost a pair.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.sequence_priceAt
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3) {κ : ℝ} (hκ : 0 < κ) :
  (B.sequence M).PriceAt P₀ p p' P x κ (PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x)
```

Hypotheses:

- `hκ : 0 < κ`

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

### `PhyslibColdAtoms.Scattering.PulseErrors.pairPrice`

**What pulses with these errors cost a pair** at most, for the total momentum `P` and the offset `x`, as in `pairPrice`.

```lean
def PhyslibColdAtoms.Scattering.PulseErrors.pairPrice (E : PhyslibColdAtoms.Scattering.PulseErrors)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (κ : ℝ)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def pairPrice (M : TwoMasses) (κ : ℝ) (P₀ q P x : Space3) : ℝ :=
  pulsePrice κ (|M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * E.duration + E.mismatch) (E.bias₁ + M.doppler₁ P₀ q P x ^ 2 * E.tip₁)
    (E.bias₂ + M.doppler₂ P₀ q P x ^ 2 * E.tip₂) (E.miss₁ + |M.doppler₁ P₀ q P x| * E.time₁) (E.miss₂ + |M.doppler₂ P₀ q P x| * E.time₂)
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

### `PhyslibColdAtoms.Scattering.PulseErrors.Covers.pairPrice_le`

The same for one pair.

```lean
theorem PhyslibColdAtoms.Scattering.PulseErrors.Covers.pairPrice_le
  {E : PhyslibColdAtoms.Scattering.PulseErrors} {B : PhyslibColdAtoms.Scattering.BraggLasers}
  (hB : E.Covers B) (M : PhyslibColdAtoms.Scattering.TwoMasses) {κ : ℝ} (hκ : 0 < κ)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ q P x ≤ E.pairPrice M κ P₀ q P x
```

Hypotheses:

- `hB : E.Covers B`
- `hκ : 0 < κ`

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

### `PhyslibColdAtoms.Scattering.PulseErrors.tight`

**Errors of the areas and the mismatch of at most `a`, and mean square durations of at most `V`.** The splitting pulses take at most the time `T`.

```lean
def PhyslibColdAtoms.Scattering.PulseErrors.tight {T a V : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hV : 0 ≤ V) :
  PhyslibColdAtoms.Scattering.PulseErrors
```

Definition:

```lean
noncomputable def tight {T a V : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hV : 0 ≤ V) : PulseErrors := ofDurations (T := T) (G := a) (a₁ := a) (a₂ := a) (a := a) (a' := a) (V₁ := V) (V₂ := V)
  (V := V) (V' := V) ⟨⟨hT, ha⟩, ⟨ha, ha⟩, ha, ha⟩ ⟨hV, hV⟩
```

### `PhyslibColdAtoms.Scattering.PulseErrors.small`

**Small errors**: all errors of the areas, the mean square durations and the mismatch are at most `ε`, and the splitting pulses take at most the time `T`.

```lean
def PhyslibColdAtoms.Scattering.PulseErrors.small (T ε : ℝ) : PhyslibColdAtoms.Scattering.PulseErrors
```

Definition:

```lean
noncomputable def small (T ε : ℝ) : PulseErrors := tight (abs_nonneg T) (abs_nonneg ε) (abs_nonneg ε)
```

### `PhyslibColdAtoms.Scattering.PulseErrors.small_covers`

```lean
theorem PhyslibColdAtoms.Scattering.PulseErrors.small_covers {T ε : ℝ} (hε : ε ∈ Set.Ioo 0 (3 / 20))
  {B : PhyslibColdAtoms.Scattering.BraggLasers} (hB : B.split₁.duration ≤ T) (h : B.Within ε) :
  (PhyslibColdAtoms.Scattering.PulseErrors.small T ε).Covers B
```

Hypotheses:

- `hε : ε ∈ Set.Ioo 0 (3 / 20)`
- `hB : B.split₁.duration ≤ T`
- `h : B.Within ε`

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

**Small errors are cheap**, whatever the shapes of the pulses, and however long the splitting pulses are.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.exists_cheap_errors {ε F D : ℝ} (hε : 0 < ε) (F0 : 0 ≤ F)
  (D0 : 0 ≤ D) :
  ∃ V₀ ∈ Set.Ioo 0 (3 / 20),
    ∀ (T : ℝ),
      F * (PhyslibColdAtoms.Scattering.PulseErrors.small T V₀).cost D ≤ ε ∧
        (PhyslibColdAtoms.Scattering.PulseErrors.small T V₀).mismatch ^ 2 ≤ ε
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

## D. Sequences with small errors

### `PhyslibColdAtoms.Scattering.PulseSequence.Fits`

**The pulses cost at most what the list `E` of errors says**, for every pair with a total momentum in `W` and an offset below `r`. `χ` is their laser phase.

```lean
structure PhyslibColdAtoms.Scattering.PulseSequence.Fits {M : PhyslibColdAtoms.Scattering.TwoMasses}
  (B : PhyslibColdAtoms.Scattering.PulseSequence M) (E : PhyslibColdAtoms.Scattering.PulseErrors)
  (χ : ℝ) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (r : ℝ) : Prop
```

Definition:

```lean
structure Fits {M : TwoMasses} (B : PulseSequence M) (E : PulseErrors) (χ : ℝ) (P₀ p p' : Space3) (W : Set Space3) (r : ℝ) : Prop where
  phase : B.phase = χ
  price : ∀ P ∈ W, ∀ x : Space3, ‖x‖ < r → ∀ κ > (0 : ℝ), B.PriceAt P₀ p p' P x κ (E.pairPrice M κ P₀ (p' - p) P x)
```

### `PhyslibColdAtoms.Scattering.BraggLasers.fits`

**Lasers with the same strength everywhere** cost at most what their errors say.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.fits {B : PhyslibColdAtoms.Scattering.BraggLasers}
  {E : PhyslibColdAtoms.Scattering.PulseErrors} (h : E.Covers B)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (W : Set PhyslibColdAtoms.Scattering.Space3) (r : ℝ) :
  (B.sequence M).Fits E (B.phase₁ + B.phase₂) P₀ p p' W r
```

Hypotheses:

- `h : E.Covers B`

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

### `PhyslibColdAtoms.Scattering.BraggLasers.Regular.covers`

Their errors in the list of `PulseErrors.ofDurations`, for areas that are right within a tenth.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.Regular.covers {B : PhyslibColdAtoms.Scattering.BraggLasers}
  {a a₁ a₂ V V₁ V₂ u : ℝ} (h : B.Regular a a₁ a₂ V V₁ V₂) (hu : B.split₁.duration ≤ u)
  (hn : (0 ≤ u ∧ 0 ≤ 0) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a) (hV : 0 ≤ V ∧ 0 ≤ V) (ha : a ≤ 3 / 20)
  (ha₁ : a₁ ≤ 3 / 10) (ha₂ : a₂ ≤ 3 / 10) :
  (PhyslibColdAtoms.Scattering.PulseErrors.ofDurations hn hV).Covers B
```

Hypotheses:

- `h : B.Regular a a₁ a₂ V V₁ V₂`
- `hu : B.split₁.duration ≤ u`
- `hn : (0 ≤ u ∧ 0 ≤ 0) ∧ (0 ≤ a₁ ∧ 0 ≤ a₂) ∧ 0 ≤ a ∧ 0 ≤ a`
- `hV : 0 ≤ V ∧ 0 ≤ V`
- `ha : a ≤ 3 / 20`
- `ha₁ : a₁ ≤ 3 / 10`
- `ha₂ : a₂ ≤ 3 / 10`

## E. Beams with a profile

### `PhyslibColdAtoms.Scattering.BraggBeams`

**Four laser pulses with a profile each.** The place of an atom in a beam is its mean momentum since the collision, times the time and over the mass. So the
profiles are functions of this mean momentum: the pulses of the first and of the second atom.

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

### `PhyslibColdAtoms.Scattering.BraggBeams.seen`

The pulses with the strengths at the places `a₁`, `a₂` of the splitting pulses and `c₁`, `c₂` of the mirror pulses.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.seen (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (a₁ a₂ c₁ c₂ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.BraggLasers
```

Definition:

```lean
def seen (B : BraggBeams) (a₁ a₂ c₁ c₂ : Space3) : BraggLasers :=
  B.lasers.scale (B.split₁.nonneg a₁) (B.split₂.nonneg a₂) (B.mirror₁.nonneg c₁) (B.mirror₂.nonneg c₂)
```

### `PhyslibColdAtoms.Scattering.BraggBeams.atom`

What a beam pair does to one atom with the momentum `κ + p` or `κ + p'`. When the mirror pulse comes, the atom is at the place of its momentum. When the splitting
pulse comes, the moved parts have had one momentum for half of the time and the other one for the other half, and the missed parts are still at the place of their
momentum.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.atom (S S' : PhyslibQuantumMechanics.Bragg.PulseShape)
  (r r' : PhyslibColdAtoms.Scattering.BeamProfile) (χ c : ℝ)
  (Δ : PhyslibColdAtoms.Scattering.Space3 → ℝ) (p p' : PhyslibColdAtoms.Scattering.Space3) (t φ : ℝ)
  (κ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Branches
```

Definition:

```lean
noncomputable def atom (S S' : PulseShape) (r r' : BeamProfile) (χ c : ℝ) (Δ : Space3 → ℝ) (p p' : Space3) (t φ : ℝ) (κ : Space3) : Branches :=
  pathPulses (S.scale (r.nonneg (κ + (1 / 2 : ℝ) • (p + p')))) (S.scale (r.nonneg (κ + p))) (S.scale (r.nonneg (κ + p'))) (S'.scale (r'.nonneg (κ + p)))
    (S'.scale (r'.nonneg (κ + p'))) χ (Δ κ) (energyPhase c t ‖κ + p‖) (energyPhase c t ‖κ + p'‖) φ
```

### `PhyslibColdAtoms.Scattering.BraggBeams.continuous_atom`

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.continuous_atom
  (S S' : PhyslibQuantumMechanics.Bragg.PulseShape) (r r' : PhyslibColdAtoms.Scattering.BeamProfile)
  (χ c : ℝ) {Δ : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hΔ : Continuous Δ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (t φ : ℝ) (k : Fin 3) (i j : Fin 2) :
  Continuous fun κ => PhyslibColdAtoms.Scattering.BraggBeams.atom S S' r r' χ c Δ p p' t φ κ k i j
```

Hypotheses:

- `hΔ : Continuous Δ`

### `PhyslibColdAtoms.Scattering.BraggBeams.sequence`

**The sequence of pulses of beams with a profile.** Each path of an atom sees the strength at its own place, and the missed parts are far from the rest when the
splitting pulse comes.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.sequence (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) : PhyslibColdAtoms.Scattering.PulseSequence M
```

Definition:

```lean
noncomputable def sequence : PulseSequence M where
  first P₀ p p' t φ κ := atom B.lasers.split₁ B.lasers.mirror₁ B.split₁ B.mirror₁ B.lasers.phase₁ (M.ħ / (2 * M.m₁)) (M.doppler₁ P₀ (p' - p) 0) p p' t φ κ
  second P₀ p p' t φ κ := atom B.lasers.split₂ B.lasers.mirror₂ B.split₂ B.mirror₂ B.lasers.phase₂ (M.ħ / (2 * M.m₂)) (fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ))
    (-p) (-p') t φ κ
  phase := B.lasers.phase₁ + B.lasers.phase₂
  complete₁ _ _ _ _ _ _ := pathPulses_complete _ _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _
  complete₂ _ _ _ _ _ _ := pathPulses_complete _ _ _ _ _ (norm_energyPhase _ _ _) (norm_energyPhase _ _ _) _
  cont₁ P₀ p p' _ _ _ _ _ := continuous_atom _ _ _ _ _ _ (continuous_doppler_own M P₀ (p' - p)).1 _ _ _ _ _ _ _
  cont₂ P₀ p p' _ _ _ _ _ := continuous_atom _ _ _ _ _ _ (continuous_doppler_own M P₀ (p' - p)).2 _ _ _ _ _ _ _
```

### `PhyslibColdAtoms.Scattering.BraggBeams.sequence_first`

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.sequence_first (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (B.sequence M).first P₀ p p' t φ κ =
    PhyslibColdAtoms.Scattering.BraggBeams.atom B.lasers.split₁ B.lasers.mirror₁ B.split₁ B.mirror₁
      B.lasers.phase₁ (M.ħ / (2 * M.m₁)) (M.doppler₁ P₀ (p' - p) 0) p p' t φ κ
```

### `PhyslibColdAtoms.Scattering.BraggBeams.sequence_second`

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.sequence_second (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (B.sequence M).second P₀ p p' t φ κ =
    PhyslibColdAtoms.Scattering.BraggBeams.atom B.lasers.split₂ B.lasers.mirror₂ B.split₂ B.mirror₂
      B.lasers.phase₂ (M.ħ / (2 * M.m₂)) (fun κ => M.doppler₂ P₀ (p' - p) 0 (-κ)) (-p) (-p') t φ κ
```

### `PhyslibColdAtoms.Scattering.places`

The three places of an atom with the momentum `κ + p` or `κ + p'`: those of its two paths, and the one where they meet.

```lean
def PhyslibColdAtoms.Scattering.places (κ p p' : PhyslibColdAtoms.Scattering.Space3) :
  Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def places (κ p p' : Space3) : Set Space3 := {κ + p, κ + p', κ + (1 / 2 : ℝ) • (p + p')}
```

### `PhyslibColdAtoms.Scattering.BraggBeams.Covered`

**The errors of the pulses are at most `E`** for a first atom with its places in `K₁` and a second one with its places in `K₂`. The amplitude that a mirror pulse misses
and half the difference of the areas at two places are at most `miss₁` and `miss₂` together.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams.Covered (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (E : PhyslibColdAtoms.Scattering.PulseErrors) (K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3) :
  Prop
```

Definition:

```lean
structure BraggBeams.Covered (B : BraggBeams) (E : PulseErrors) (K₁ K₂ : Set Space3) : Prop where
  seen : ∀ a₁ ∈ K₁, ∀ a₂ ∈ K₂, ∀ c₁ ∈ K₁, ∀ c₂ ∈ K₂, E.Covers (B.seen a₁ a₂ c₁ c₂)
  gap₁ : ∀ c ∈ K₁, ∀ c' ∈ K₁, ∀ d ∈ K₁, |Real.cos (B.mirror₁.strength d * B.lasers.mirror₁.area / 2)| +
    |B.mirror₁.strength c - B.mirror₁.strength c'| * B.lasers.mirror₁.area / 2 ≤ E.miss₁
  gap₂ : ∀ c ∈ K₂, ∀ c' ∈ K₂, ∀ d ∈ K₂, |Real.cos (B.mirror₂.strength d * B.lasers.mirror₂.area / 2)| +
    |B.mirror₂.strength c - B.mirror₂.strength c'| * B.lasers.mirror₂.area / 2 ≤ E.miss₂
```

### `PhyslibColdAtoms.Scattering.path_price`

The numbers of `BraggBeams.fits`.

```lean
theorem PhyslibColdAtoms.Scattering.path_price {κ θ Θ b b' β β' a a' : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ θ)
  (hθ : θ ≤ Θ) (hb : |b| ≤ β) (hb' : |b'| ≤ β') :
  2 * √2 * (a ^ 2 + a' ^ 2) + (β ^ 2 + β' ^ 2) +
        2 * √2 * ((b ^ 2 + b' ^ 2) / 2 + θ ^ 2 / 2 + θ ^ 2 / (2 * κ)) ≤
      PhyslibColdAtoms.Scattering.pulsePrice κ Θ β β' a a' ∧
    (β + β') ^ 2 ≤ PhyslibColdAtoms.Scattering.pulsePrice κ Θ β β' a a'
```

Hypotheses:

- `hκ : 0 < κ`
- `h0 : 0 ≤ θ`
- `hθ : θ ≤ Θ`
- `hb : |b| ≤ β`
- `hb' : |b'| ≤ β'`

### `PhyslibColdAtoms.Scattering.atom_facts`

What the beams do to one atom.

```lean
theorem PhyslibColdAtoms.Scattering.atom_facts {S S' : PhyslibQuantumMechanics.Bragg.PulseShape}
  {r r' : PhyslibColdAtoms.Scattering.BeamProfile} (hS' : S'.IsSymmetric) {χ c Δ : ℝ}
  {p p' κ : PhyslibColdAtoms.Scattering.Space3} {η τ b J : ℝ}
  (hη :
    ∀ x ∈ PhyslibColdAtoms.Scattering.places κ p p',
      ∀ x' ∈ PhyslibColdAtoms.Scattering.places κ p p',
        ∀ y ∈ PhyslibColdAtoms.Scattering.places κ p p',
          |Real.cos (r'.strength y * S'.area / 2)| +
              |r'.strength x - r'.strength x'| * S'.area / 2 ≤
            η)
  (hτ : ∀ x ∈ PhyslibColdAtoms.Scattering.places κ p p', (S'.scale ⋯).missTime ≤ τ)
  (hb :
    ∀ x ∈ PhyslibColdAtoms.Scattering.places κ p p',
      PhyslibColdAtoms.Scattering.splitBias (S.scale ⋯) Δ ≤ b + Δ ^ 2 * J)
  (t φ : ℝ) {Δ' : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hΔ : Δ' κ = Δ) :
  (|(PhyslibColdAtoms.Scattering.BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ).bias₀| ≤
        b + Δ ^ 2 * J ∧
      |(PhyslibColdAtoms.Scattering.BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ).bias₁| ≤
        b + Δ ^ 2 * J) ∧
    ‖(PhyslibColdAtoms.Scattering.BraggBeams.atom S S' r r' χ c Δ' p p' t φ κ).turn -
          Complex.I * PhyslibQuantumMechanics.Bragg.ph φ * (starRingEnd ℂ) ((S.scale ⋯).turn Δ) *
            ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t ‖κ + p'‖) *
                PhyslibColdAtoms.Scattering.energyPhase c t ‖κ + p‖ *
              PhyslibQuantumMechanics.Bragg.ph (-(2 * χ)))‖ ≤
      (η + |Δ| * τ) ^ 2
```

Hypotheses:

- `hS' : S'.IsSymmetric`
- `hη : ∀ x ∈ PhyslibColdAtoms.Scattering.places κ p p', ∀ x' ∈ PhyslibColdAtoms.Scattering.places κ p p', ∀ y ∈ PhyslibColdAtoms.Scattering.places κ p p', |Real.cos (r'.strength y * S'.area / 2)| + |r'.strength x - r'.strength x'| * S'.area / 2 ≤ η`
- `hτ : ∀ x ∈ PhyslibColdAtoms.Scattering.places κ p p', (S'.scale ⋯).missTime ≤ τ`
- `hb : ∀ x ∈ PhyslibColdAtoms.Scattering.places κ p p', PhyslibColdAtoms.Scattering.splitBias (S.scale ⋯) Δ ≤ b + Δ ^ 2 * J`
- `hΔ : Δ' κ = Δ`

### `PhyslibColdAtoms.Scattering.BraggBeams.fits`

**Beams with a profile cost at most what their errors at the places of the atoms say**, although the two paths of an atom see different strengths.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.fits {B : PhyslibColdAtoms.Scattering.BraggBeams}
  {E : PhyslibColdAtoms.Scattering.PulseErrors} (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} {W : Set PhyslibColdAtoms.Scattering.Space3}
  {r : ℝ}
  (h :
    ∀ P ∈ W,
      ∀ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖x‖ < r →
          B.Covered E (PhyslibColdAtoms.Scattering.places (M.μ₁ • P + x) p p')
            (PhyslibColdAtoms.Scattering.places (M.μ₂ • P - x) (-p) (-p'))) :
  (B.sequence M).Fits E (B.lasers.phase₁ + B.lasers.phase₂) P₀ p p' W r
```

Hypotheses:

- `h : ∀ P ∈ W, ∀ (x : PhyslibColdAtoms.Scattering.Space3), ‖x‖ < r → B.Covered E (PhyslibColdAtoms.Scattering.places (M.μ₁ • P + x) p p') (PhyslibColdAtoms.Scattering.places (M.μ₂ • P - x) (-p) (-p'))`

### `PhyslibColdAtoms.Scattering.BraggBeams.Exact`

Lasers with the exact areas `π/2` and `π`, equal splitting pulses, and mean square durations of at most `V`.

```lean
structure PhyslibColdAtoms.Scattering.BraggBeams.Exact (B : PhyslibColdAtoms.Scattering.BraggLasers) (V : ℝ) :
  Prop
```

Definition:

```lean
structure Exact (B : BraggLasers) (V : ℝ) : Prop where
  same : B.split₁ = B.split₂
  split : B.split₁.area = Real.pi / 2
  mirror₁ : B.mirror₁.area = Real.pi
  mirror₂ : B.mirror₂.area = Real.pi
  split_short : B.split₁.meanSquare ≤ V
  mirror₁_short : B.mirror₁.meanSquare ≤ V
  mirror₂_short : B.mirror₂.meanSquare ≤ V
```

### `PhyslibColdAtoms.Scattering.BraggBeams.covered_of_strength`

**Strengths that are right within a small part `e`** at all places of the two atoms make small errors. `V` bounds the mean square durations.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.covered_of_strength
  {B : PhyslibColdAtoms.Scattering.BraggBeams} {a V e T : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hV : 0 ≤ V)
  (h20 : a ≤ 3 / 20) (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B.lasers V)
  (hd : B.lasers.split₁.duration ≤ T) (he : 12 * e ≤ a)
  {K₁ K₂ : Set PhyslibColdAtoms.Scattering.Space3} (s₁ : ∀ κ ∈ K₁, |B.split₁.strength κ - 1| ≤ e)
  (s₂ : ∀ κ ∈ K₂, |B.split₂.strength κ - 1| ≤ e) (s₁' : ∀ κ ∈ K₁, |B.mirror₁.strength κ - 1| ≤ e)
  (s₂' : ∀ κ ∈ K₂, |B.mirror₂.strength κ - 1| ≤ e) :
  B.Covered (PhyslibColdAtoms.Scattering.PulseErrors.tight hT ha hV) K₁ K₂
```

Hypotheses:

- `hT : 0 ≤ T`
- `ha : 0 ≤ a`
- `hV : 0 ≤ V`
- `h20 : a ≤ 3 / 20`
- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B.lasers V`
- `hd : B.lasers.split₁.duration ≤ T`
- `he : 12 * e ≤ a`
- `s₁ : ∀ κ ∈ K₁, |B.split₁.strength κ - 1| ≤ e`
- `s₂ : ∀ κ ∈ K₂, |B.split₂.strength κ - 1| ≤ e`
- `s₁' : ∀ κ ∈ K₁, |B.mirror₁.strength κ - 1| ≤ e`
- `s₂' : ∀ κ ∈ K₂, |B.mirror₂.strength κ - 1| ≤ e`

### `PhyslibColdAtoms.Scattering.BraggBeams.gaussian`

Four Gaussian beams with the width `b`. For a pair with the mean total momentum `P₀` the two paths of each atom pass at the same distance from the middle, and meet in it.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.gaussian (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (b : ℝ) : PhyslibColdAtoms.Scattering.BraggBeams
```

Definition:

```lean
noncomputable def gaussian (B : BraggLasers) (M : TwoMasses) (P₀ p p' : Space3) (b : ℝ) : BraggBeams :=
  ⟨B, .gaussian (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')) b, .gaussian (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')) b, .gaussian (M.μ₁ • P₀ + (1 / 2 : ℝ) • (p + p')) b,
    .gaussian (M.μ₂ • P₀ - (1 / 2 : ℝ) • (p + p')) b⟩
```

### `PhyslibColdAtoms.Scattering.BraggBeams.norm_places_le`

How far the places of an atom are from the middle of the beam.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.norm_places_le
  {y κ₀ p p' κ : PhyslibColdAtoms.Scattering.Space3} {R : ℝ} (hy : ‖y - κ₀‖ ≤ R)
  (hκ : κ ∈ PhyslibColdAtoms.Scattering.places y p p') :
  ‖κ - (κ₀ + (1 / 2) • (p + p'))‖ ≤ R + ‖p' - p‖ / 2
```

Hypotheses:

- `hy : ‖y - κ₀‖ ≤ R`
- `hκ : κ ∈ PhyslibColdAtoms.Scattering.places y p p'`

### `PhyslibColdAtoms.Scattering.BraggBeams.covered_gaussian`

**Gaussian beams that are much wider than the distance between the two paths and the spread of the atoms** make small errors for every pair in the window. The radius
`w + r + |p' - p|/2` holds all places.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.covered_gaussian
  {B : PhyslibColdAtoms.Scattering.BraggLasers} {a V w r b T : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a)
  (hV : 0 ≤ V) (h20 : a ≤ 3 / 20) (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B V)
  (hd : B.split₁.duration ≤ T) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} (hb : 0 < b)
  (h1 : 12 * (w + r + ‖p' - p‖ / 2) ^ 2 ≤ a * b ^ 2) {P x : PhyslibColdAtoms.Scattering.Space3}
  (hP : P ∈ Metric.ball P₀ w) (hx : ‖x‖ < r) :
  (PhyslibColdAtoms.Scattering.BraggBeams.gaussian B M P₀ p p' b).Covered
    (PhyslibColdAtoms.Scattering.PulseErrors.tight hT ha hV)
    (PhyslibColdAtoms.Scattering.places (M.μ₁ • P + x) p p')
    (PhyslibColdAtoms.Scattering.places (M.μ₂ • P - x) (-p) (-p'))
```

Hypotheses:

- `hT : 0 ≤ T`
- `ha : 0 ≤ a`
- `hV : 0 ≤ V`
- `h20 : a ≤ 3 / 20`
- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B V`
- `hd : B.split₁.duration ≤ T`
- `hb : 0 < b`
- `h1 : 12 * (w + r + ‖p' - p‖ / 2) ^ 2 ≤ a * b ^ 2`
- `hP : P ∈ Metric.ball P₀ w`
- `hx : ‖x‖ < r`

### `PhyslibColdAtoms.Scattering.BraggBeams.exists_wide_enough_tight`

**Wide enough Gaussian beams are good enough**, for a window of any radius `w`. `V` bounds the mean square durations of the pulses, and `a` is any error of the areas that is allowed.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.exists_wide_enough_tight
  {B : PhyslibColdAtoms.Scattering.BraggLasers} {a V T : ℝ} (hT : 0 ≤ T) (ha : 0 < a) (hV : 0 ≤ V)
  (h20 : a ≤ 3 / 20) (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B V)
  (hd : B.split₁.duration ≤ T) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
  ∃ b₀ > 0,
    ∀ b > b₀,
      ((PhyslibColdAtoms.Scattering.BraggBeams.gaussian B M P₀ p p' b).sequence M).Fits
        (PhyslibColdAtoms.Scattering.PulseErrors.tight hT ⋯ hV) (B.phase₁ + B.phase₂) P₀ p p'
        (Metric.ball P₀ w) r
```

Hypotheses:

- `hT : 0 ≤ T`
- `ha : 0 < a`
- `hV : 0 ≤ V`
- `h20 : a ≤ 3 / 20`
- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B V`
- `hd : B.split₁.duration ≤ T`
- `hw : 0 < w`
- `hr : 0 < r`

### `PhyslibColdAtoms.Scattering.BraggBeams.exists_wide_enough`

The same with one number `ε` for all errors.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.exists_wide_enough
  {B : PhyslibColdAtoms.Scattering.BraggLasers} {ε T : ℝ} (hε : ε ∈ Set.Ioo 0 (3 / 20))
  (h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B ε) (hT : B.split₁.duration ≤ T)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
  ∃ b₀ > 0,
    ∀ b > b₀,
      ((PhyslibColdAtoms.Scattering.BraggBeams.gaussian B M P₀ p p' b).sequence M).Fits
        (PhyslibColdAtoms.Scattering.PulseErrors.small T ε) (B.phase₁ + B.phase₂) P₀ p p'
        (Metric.ball P₀ w) r
```

Hypotheses:

- `hε : ε ∈ Set.Ioo 0 (3 / 20)`
- `h : PhyslibColdAtoms.Scattering.BraggBeams.Exact B ε`
- `hT : B.split₁.duration ≤ T`
- `hw : 0 < w`
- `hr : 0 < r`
