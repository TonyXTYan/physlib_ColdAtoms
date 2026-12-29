# `S > 2√2 - δ` from the equation of motion in the laser beams

Module `PhyslibColdAtoms.Scattering.MotionBell`, source [`PhyslibColdAtoms/Scattering/MotionBell.lean`](../../../PhyslibColdAtoms/Scattering/MotionBell.lean).

## Overview

The bounds on `S` in `CrossedGaussianBell` are for a model of a long flight: each path of an atom sees the beam at its own place, and what a mirror pulse misses doesn't interfere with
the rest. This file derives both from the equation of motion of the two atoms in their beams. The place of an atom is an operator in that equation, and nothing is assumed about it.

## Key results

* `LongTail.tendsto_derived_chsh` : **`S` from the equation of motion settles to the one of the model**, for any laser phases, beams, pulse shapes and masses.
* `LongTail.exists_motion` : every colliding pair has a flight through the beams. It has only one, by `PairFlight.unique`.
* `SixTail.motion_two_gaussian_chsh_near_max` : **two Gaussian atoms that collide and then obey the equation of motion in the beams reach `S > 2√2 - δ`.** `motion_two_gaussian_chsh_cheap` has it
  for any pulses that cost little.

## Hypotheses

The beams are bounded and as wide as a fixed part of the flight distance. Two momentum states per atom and pulse, which `LadderBell` drops, a constant laser frequency during a pulse, which `SweptBell` drops, mirror pulses that are symmetric in time, the
same pulse shape and laser phase everywhere in a beam, and no force between the atoms during the pulses. Between the collision and the pulses the wave is the exact one of the two atoms. This is a limit for long flights, with no rate
for `S`. The input `nearSelected` sets amplitudes outside the selected momenta to zero before
the pulses. The limit uses one pair per trial and positive asymptotic selected weight. It does
not bound leakage into the selection from an unrestricted input.

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_frame`

From the frame at rest to the one that turns with the lasers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_frame (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  {t : ℕ → ℝ}
  {a₀ ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (n : ℕ) (i : Fin 2 × Fin 2),
      a₀ n i =
        PhyslibQuantumMechanics.Bragg.ph (t n * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) • ψ n i)
  (near :
    Filter.Tendsto
      (fun n =>
        ‖ψ n - fun i =>
            (PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.pairPhase A₁ A₂ (t n) i))
              (f i)‖)
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      ‖a₀ n - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `h : ∀ (n : ℕ) (i : Fin 2 × Fin 2), a₀ n i = PhyslibQuantumMechanics.Bragg.ph (t n * (![0, A₁.freq] i.1 + ![0, A₂.freq] i.2)) • ψ n i`
- `near : Filter.Tendsto (fun n => ‖ψ n - fun i => (PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.pairPhase A₁ A₂ (t n) i)) (f i)‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.LongTail.unphase`

A wave with a phase that depends only on the state.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.unphase {c : ℂ} (hc : ‖c‖ = 1)
  {x :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))}
  {g :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  (h : ↑↑x =ᵐ[MeasureTheory.volume] fun κ => c * g κ) :
  x = c • (starRingEnd ℂ) c • x ∧ ↑↑((starRingEnd ℂ) c • x) =ᵐ[MeasureTheory.volume] g
```

Hypotheses:

- `hc : ‖c‖ = 1`
- `h : ↑↑x =ᵐ[MeasureTheory.volume] fun κ => c * g κ`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_start`

**The start of a pair settles** to fixed momenta, in the frame that turns with the lasers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_start {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ)
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {a₀ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (start :
    ∀ (n : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(a₀ n i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t n *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p' (E i) (Φ n) i κ)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯) :
  Filter.Tendsto
    (fun n =>
      ‖a₀ n - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t n *
                    (PhyslibColdAtoms.Scattering.pairMirror (B.flying₁ M P₀ p p' T₁)
                          (B.flying₂ M P₀ p p' T₂)).energy
                      i κ)))
            (f i)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `start : ∀ (n : ℕ) (i : Fin 2 × Fin 2), ↑↑(a₀ n i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (E i) (Φ n) i κ`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_derived_chsh`

**`S` of two atoms that obey the equation of motion in the laser beams is the one of the model**, long after the collision. `Φ n` is the wave of the colliding pair at the time `t n`, when the
mirror pulses start. `a` and `b` are the amplitudes during the mirror pulses and during the splitting pulses for each choice of the two laser phases, and they start as the part of the wave
with the selected momenta, in the frame that turns with the lasers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_derived_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C : ℝ}
  (hC :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      B.mirror₁.strength κ ≤ C ∧
        B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {p p' : PhyslibColdAtoms.Scattering.Space3}
  (hp : p ≠ p') {T₁ T₂ σ ρ₀ ρ₁ : ℝ} (h₁ : B.lasers.mirror₁.duration ≤ σ)
  (h₂ : B.lasers.mirror₂.duration ≤ σ) (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁)
  (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (k₁ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ₁)
  (k₂ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ₁)
  {W V : Set PhyslibColdAtoms.Scattering.Space3} (hW : MeasurableSet W) (hV : MeasurableSet V)
  (held :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W,
        PhyslibColdAtoms.Scattering.selWeight p p' V
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)))
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n))
  {a b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            Fin 2 × Fin 2 →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ),
      PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n)
        σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (i : Fin 2 × Fin 2),
      ↑↑(a φ₁ φ₂ n 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t n *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) (Φ n) i κ)
  (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            PhyslibColdAtoms.Scattering.countIn
              (PhyslibColdAtoms.Scattering.bothIn (M.selected W V)) (b φ₁ φ₂ n ρ₁ (i, j)))
          a₀ a₁ b₀ b₁ -
        PhyslibColdAtoms.Scattering.windowCHSH M (B.sequence M) W P₀ (t n) T₁ T₂
          (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) p p' V a₀
          a₁ b₀ b₁)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hC : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), B.mirror₁.strength κ ≤ C ∧ B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C`
- `hp : p ≠ p'`
- `h₁ : B.lasers.mirror₁.duration ≤ σ`
- `h₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `k₁ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ₁`
- `k₂ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ₁`
- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `held : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3) in W, PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P))`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`
- `fly : ∀ (φ₁ φ₂ : ℝ) (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n)`
- `start : ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (i : Fin 2 × Fin 2), ↑↑(a φ₁ φ₂ n 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t n * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (M.selected W V) (Φ n) i κ`

### `PhyslibColdAtoms.Scattering.LongTail.exists_motion`

**The wave of every colliding pair has a flight through the beams**, for all laser phases. By `PairFlight.unique` it has only one.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_motion {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) {C : ℝ}
  (hC :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      B.mirror₁.strength κ ≤ C ∧
        B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (T₁ T₂ : ℝ) {σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ)
  (hρ : ρ₀ ≤ ρ₁) {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : MeasurableSet E) {t : ℕ → ℝ}
  {Φ : ℕ → PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n)
        (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)) :
  ∃ a b,
    (∀ (φ₁ φ₂ : ℝ) (n : ℕ),
        PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂)
          (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a φ₁ φ₂ n) (b φ₁ φ₂ n)) ∧
      ∀ (φ₁ φ₂ : ℝ) (n : ℕ) (i : Fin 2 × Fin 2),
        ↑↑(a φ₁ φ₂ n 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
          PhyslibQuantumMechanics.Bragg.ph
              (t n *
                (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                  ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
            PhyslibColdAtoms.Scattering.nearSelected p p' E (Φ n) i κ
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hC : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), B.mirror₁.strength κ ≤ C ∧ B.split₁.strength κ ≤ C ∧ B.mirror₂.strength κ ≤ C ∧ B.split₂.strength κ ≤ C`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
- `mE : MeasurableSet E`
- `hΦ : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.IsWaveOfPair M (t n) (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ (t n)) (F P))) (Φ n)`

### `PhyslibColdAtoms.Scattering.SixTail.motion_two_gaussian_chsh_cheap`

**The same as `motion_two_gaussian_chsh_near_max` for any pulses that cost little.** The bound `ε₀` for the cost depends only on `δ`. It also says that some pairs have the selected momenta.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.motion_two_gaussian_chsh_cheap
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ ε₀ > 0,
    ∃ k₀ > 0,
      ∀ k ∈ Set.Ioo 0 k₀,
        ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
          (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
          (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
          0 < w →
            M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
              n ≠ n₀ →
                n' ≠ n₀ →
                  n ≠ n' →
                    (x₁ ≠ x₂ → w < k) →
                      ∃ D₀ > 0,
                        ∃ l₀ > 0,
                          ∀ {l : ℝ} (hl : 0 < l),
                            l₀ < l →
                              ∀ (E : PhyslibColdAtoms.Scattering.PulseErrors),
                                E.cost (M.ħ * ‖k • ↑n' - k • ↑n‖ * w / M.total) ≤ ε₀ →
                                  E.mismatch ^ 2 ≤ ε₀ →
                                    ∀ (χ : ℝ) {r₀ : ℝ},
                                      0 < r₀ →
                                        ∀ (T₁ T₂ : ℝ),
                                          |T₁ - T₂| < D₀ →
                                            ∃ η₀ > 0,
                                              ∀ η ∈ Set.Ioo 0 η₀,
                                                0 <
                                                    ∫ (P : PhyslibColdAtoms.Scattering.Space3) in
                                                      Metric.ball (q₁ + q₂) w,
                                                      PhyslibColdAtoms.Scattering.selWeight (k • ↑n)
                                                        (k • ↑n') (Metric.ball 0 η)
                                                        ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator
                                                                ⋯ ⋯)
                                                              (MeasureTheory.MemLp.toLp
                                                                (PhyslibColdAtoms.Scattering.twoAtomsAt
                                                                  (l * s₁) (l * s₂) M.μ₁ M.μ₂ q₁ q₂
                                                                  x₁ x₂ P)
                                                                ⋯)) ∧
                                                  ∃ α,
                                                    ∀ (B : PhyslibColdAtoms.Scattering.BraggBeams),
                                                      (B.sequence M).Fits E χ (q₁ + q₂) (k • ↑n)
                                                          (k • ↑n') (Metric.ball (q₁ + q₂) w) r₀ →
                                                        ∀ {C : ℝ},
                                                          (∀
                                                              (κ :
                                                                PhyslibColdAtoms.Scattering.Space3),
                                                              B.mirror₁.strength κ ≤ C ∧
                                                                B.split₁.strength κ ≤ C ∧
                                                                  B.mirror₂.strength κ ≤ C ∧
                                                                    B.split₂.strength κ ≤ C) →
                                                            ∀ {σ ρ₀ ρ₁ : ℝ},
                                                              B.lasers.mirror₁.duration ≤ σ →
                                                                B.lasers.mirror₂.duration ≤ σ →
                                                                  ρ₀ ≤
                                                                      B.lasers.mirror₁.duration +
                                                                        T₁ →
                                                                    ρ₀ ≤
                                                                        B.lasers.mirror₂.duration +
                                                                          T₂ →
                                                                      B.lasers.mirror₁.duration +
                                                                              T₁ +
                                                                            B.lasers.split₁.duration ≤
                                                                          ρ₁ →
                                                                        B.lasers.mirror₂.duration +
                                                                                T₂ +
                                                                              B.lasers.split₂.duration ≤
                                                                            ρ₁ →
                                                                          ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.Scattering.SixTail.motion_two_gaussian_chsh_near_max`

**Two Gaussian atoms that collide and then obey the equation of motion in the laser beams reach `2√2`.** For any `δ > 0`, any masses, any beam direction away from two different
selected directions, and total momenta in a window of any radius `w > 0`: a slow enough pair with narrow enough beams, good enough pulses and small enough selections gives
`S > 2√2 - δ` for every long enough time `t n` between the collision and the mirror pulses. `S` comes from the numbers of pairs with the selected momenta and each outcome after the last pulse,
for the amplitudes `b` that solve the equation of motion. That each path of an atom sees the beam at its own place, and that what the mirror pulses miss doesn't interfere, is not
assumed.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.motion_two_gaussian_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
        (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
        (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
        0 < w →
          M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
            n ≠ n₀ →
              n' ≠ n₀ →
                n ≠ n' →
                  (x₁ ≠ x₂ → w < k) →
                    ∃ D₀ > 0,
                      ∃ l₀ > 0,
                        ∀ {l : ℝ} (hl : 0 < l),
                          l₀ < l →
                            ∃ V₀ ∈ Set.Ioo 0 (3 / 20),
                              ∀ (u χ : ℝ) {r₀ : ℝ},
                                0 < r₀ →
                                  ∀ (T₁ T₂ : ℝ),
                                    |T₁ - T₂| < D₀ →
                                      ∃ η₀ > 0,
                                        ∀ η ∈ Set.Ioo 0 η₀,
                                          ∃ α,
                                            ∀ (B : PhyslibColdAtoms.Scattering.BraggBeams),
                                              (B.sequence M).Fits
                                                  (PhyslibColdAtoms.Scattering.PulseErrors.small u
                                                    V₀)
                                                  χ (q₁ + q₂) (k • ↑n) (k • ↑n')
                                                  (Metric.ball (q₁ + q₂) w) r₀ →
                                                ∀ {C : ℝ},
                                                  (∀ (κ : PhyslibColdAtoms.Scattering.Space3),
                                                      B.mirror₁.strength κ ≤ C ∧
                                                        B.split₁.strength κ ≤ C ∧
                                                          B.mirror₂.strength κ ≤ C ∧
                                                            B.split₂.strength κ ≤ C) →
                                                    ∀ {σ ρ₀ ρ₁ : ℝ},
                                                      B.lasers.mirror₁.duration ≤ σ →
                                                        B.lasers.mirror₂.duration ≤ σ →
                                                          ρ₀ ≤ B.lasers.mirror₁.duration + T₁ →
                                                            ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
                                                              B.lasers.mirror₁.duration + T₁ +
                                                                    B.lasers.split₁.duration ≤
                                                                  ρ₁ →
                                                                B.lasers.mirror₂.duration + T₂ +
                                                                      B.lasers.split₂.duration ≤
                                                                    ρ₁ →
                                                                  ∀ {t : ℕ → ℝ},
                                                                    Filter.Tendsto t Filter.atTop
                                                                        Filter.atTop →
                                                                      ∀
                                                                        {Φ :
                                                                          ℕ →
                                                                            PhyslibColdAtoms.Scattering.Space3 →
                                                                              PhyslibColdAtoms.Scattering.Space3 →
                                                                                ℂ},
                                                                        ⋯ → ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
