# The flight time for lasers that are near ideal, up to `S`

Module `PhyslibColdAtoms.Scattering.NearFlightBell`, source [`PhyslibColdAtoms/Scattering/NearFlightBell.lean`](../../../PhyslibColdAtoms/Scattering/NearFlightBell.lean).

## Overview

This file takes the bound of `NearFlightTime` from the wave of the pair to the numbers of pairs, and to `S`. The wave after the collision is that of a smooth beam, as in `BeamFlight`.

## Key results

* `abs_near_count_sub_le` : the number of pairs in each pair of outputs.
* `abs_near_chsh_sub_le` : `S` for a wave that is known.
* `LongTail.exists_near_flight_time` : **after a collision there is a number `C`, and every flight of at least the time `(C (1 + 1/ε))²` has an `S` within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model.** `Z` is how far the lasers are off, and `P` the number of selected pairs per trial.

## Hypotheses

Those of `BeamFlight` and of `NearFlightTime`. There is one pair per trial, and no force between the two atoms after the collision.

## A. How the error falls with the time

### `PhyslibColdAtoms.Scattering.FlightNumbers.nearPath`

What a finite flight adds for lasers with `J` states of the pair, times the flight time.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.nearPath (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (J : ℕ) (Lam : ℝ) : ℝ
```

Definition:

```lean
noncomputable def nearPath (J : ℕ) (Lam : ℝ) : ℝ := 8 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ K.slopeAll 1 Lam
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.nearCost_le`

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.nearCost_le
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  (b : K.Bound A) (o : K.Ordered) (N0 : 0 ≤ K.N) (V0 : 0 ≤ K.V) (J : ℕ) {t s Lam d : ℝ} (hs : 0 < s)
  (hst : s ≤ t) : K.nearCost J t (Lam / s) d ≤ 4 * d + K.nearPath J Lam / s
```

Hypotheses:

- `b : K.Bound A`
- `o : K.Ordered`
- `N0 : 0 ≤ K.N`
- `V0 : 0 ≤ K.V`
- `hs : 0 < s`
- `hst : s ≤ t`

### `PhyslibColdAtoms.Scattering.FlightNumbers.nearLoss`

**What a finite flight costs with such lasers**, times the flight time and up to a factor. `T` is the size of the pair, `d₀/t` how far it is from its final momenta at the start, and `Z` how far the lasers are from ideal ones.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.nearLoss (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (J : ℕ) (Lam d₀ Z T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def nearLoss (J : ℕ) (Lam d₀ Z T : ℝ) : ℝ :=
  Z * T * (2 * d₀ + (4 * d₀ + |K.nearPath J Lam|)) + (4 * d₀ + |K.nearPath J Lam|) * (2 * T + Z * T) + (4 * d₀ + |K.nearPath J Lam|) * (2 * d₀ + (4 * d₀ + |K.nearPath J Lam|)) + 8 * K.N * d₀ + |K.flightCost Lam Lam| / 32
```

## B. The counts

### `PhyslibColdAtoms.Scattering.PairFlight.norm_end_le_size`

No state holds more atoms than the pair has at the start.

```lean
theorem PhyslibColdAtoms.Scattering.PairFlight.norm_end_le_size
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) {t d φ₁ φ₂ : ℝ}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {y z :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ y z)
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  (i : Fin 2 × Fin 2) : ‖z K.ρ₁ i‖ ≤ PhyslibColdAtoms.Scattering.sizeOf₂ f + d
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ y z`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (y 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`

### `PhyslibColdAtoms.Scattering.abs_near_count_sub_le`

**How far the counts of a pair in such lasers are from those of the model** after a flight of the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_near_count_sub_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂)
  (w0 : 0 ≤ w₁ + w₂) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t)
  {Q :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mQ : MeasurableSet Q)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : K.Wave A₁ A₂ Q t lam e f)
  (off :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (ψ - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {a b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hab : k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a b)
  (h0 : a 0 = PhyslibColdAtoms.Scattering.extend ψ) (i j : Fin 2) {x : ℝ}
  (hx :
    (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * PhyslibColdAtoms.Scattering.sizeOf₂ f +
        K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d ≤
      x) :
  |PhyslibColdAtoms.Scattering.countIn Q (b K.ρ₁ (PhyslibColdAtoms.Scattering.rung₂ (i, j))) -
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          Q, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ| ≤
    x * (2 * (PhyslibColdAtoms.Scattering.sizeOf₂ f + d) + x) + K.countError t lam e d
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁`
- `i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂`
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `mQ : MeasurableSet Q`
- `hf : K.Wave A₁ A₂ Q t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (ψ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `hab : k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a b`
- `h0 : a 0 = PhyslibColdAtoms.Scattering.extend ψ`
- `hx : (2 * (z₁ + z₂) + 4 * (w₁ + w₂)) * PhyslibColdAtoms.Scattering.sizeOf₂ f + K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d ≤ x`

### `PhyslibColdAtoms.Scattering.abs_near_chsh_sub_le`

**`S` in such lasers after a flight of a given time**, against the model. `s` is `t` or `√t`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_near_chsh_sub_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ : ℝ} (z0 : 0 ≤ z₁ + z₂)
  (w0 : 0 ≤ w₁ + w₂) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  {t s c d₀ Z : ℝ} (hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z) (d00 : 0 ≤ d₀) (s1 : 1 ≤ s)
  (hst : s ≤ t) (hτ : K.τ ≤ t)
  {Q :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mQ : MeasurableSet Q)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : K.Wave A₁ A₂ Q t (c / s) (c / s) f)
  (off :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {ψ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (ψ - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d₀ / s)
  (hd : 3 * (d₀ / s) ≤ K.N) (long : K.pathCost c ≤ K.N * s)
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn Q f)
  {a b :
    ℝ →
      ℝ →
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  (fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂))
  (h0 : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend ψ) (a₀ a₁ b₀ b₁' : ℝ) :
  |PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            PhyslibColdAtoms.Scattering.countIn Q
              (b φ₁ φ₂ K.ρ₁ (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
          a₀ a₁ b₀ b₁' -
        PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3) in
              Q, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
          a₀ a₁ b₀ b₁'| ≤
    32 *
        (Z * (2 + Z) * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 +
          K.nearLoss (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) c d₀ Z
              (PhyslibColdAtoms.Scattering.sizeOf₂ f) /
            s) /
      PhyslibColdAtoms.Scattering.pairsIn Q f
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁`
- `i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂`
- `hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z`
- `d00 : 0 ≤ d₀`
- `s1 : 1 ≤ s`
- `hst : s ≤ t`
- `hτ : K.τ ≤ t`
- `mQ : MeasurableSet Q`
- `hf : K.Wave A₁ A₂ Q t (c / s) (c / s) f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (ψ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d₀ / s`
- `hd : 3 * (d₀ / s) ≤ K.N`
- `long : K.pathCost c ≤ K.N * s`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn Q f`
- `fly : ∀ (φ₁ φ₂ : ℝ), k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)`
- `h0 : ∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend ψ`

## C. After a collision

### `PhyslibColdAtoms.Scattering.exists_time_constant`

**A flight time that is long enough for a number of errors that fall like `1/√t`.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_time_constant {N P : ℝ} (hN : 0 < N) (hP : 0 < P) (a d Y : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε t : ℝ},
        0 < ε →
          (C * (1 + 1 / ε)) ^ 2 ≤ t →
            1 ≤ √t ∧ √t ≤ t ∧ 3 * (d / √t) ≤ N ∧ a ≤ N * √t ∧ 32 * (Y / √t) / P ≤ ε
```

Hypotheses:

- `hN : 0 < N`
- `hP : 0 < P`

### `PhyslibColdAtoms.Scattering.LongTail.exists_numbers`

The numbers of a flight, with those of a wave from a smooth beam.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_numbers {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {κ₁ κ₂ A : ℝ}
  (hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F)
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ) (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂))
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
  {S :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β)
  (aE :
    ∀ (i : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β)
  (aS : PhyslibColdAtoms.Scattering.EdgeArea S β) :
  ∃ K' c,
    0 < K'.N ∧
      (K'.σ = K.σ ∧ K'.ρ₀ = K.ρ₀ ∧ K'.ρ₁ = K.ρ₁ ∧ K'.τ = K.τ) ∧
        K'.Ordered ∧
          K'.Bound (B.flying₁ M P₀ p p' T₁) ∧
            K'.Bound (B.flying₂ M P₀ p p' T₂) ∧
              (∀ {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ : Type} [inst : Fintype ρ] {B : ℝ}
                  {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B},
                  K.Cover k () → K'.Cover k ()) ∧
                ∀ {t : ℝ},
                  1 ≤ t →
                    K'.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) S t (c / √t) (c / √t)
                      fun i =>
                      MeasureTheory.MemLp.toLp
                        (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F`
- `o : K.Ordered`
- `b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)`
- `b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `mS : MeasurableSet S`
- `hβ : 0 ≤ β`
- `aE : ∀ (i : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β`
- `aS : PhyslibColdAtoms.Scattering.EdgeArea S β`

### `PhyslibColdAtoms.Scattering.LongTail.exists_near_flight_time`

**The flight time for lasers that are near ideal**, by `z₁` and `z₂` in the mirror pulse and by `w₁` and `w₂` in the splitting pulse. For every flight of at least the time `(C (1 + 1/ε))²` the `S` from the numbers of pairs is within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model for the final momenta.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_near_flight_time {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {κ₁ κ₂ A : ℝ}
  (hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F)
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ) (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂))
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
  {S :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β)
  (aE :
    ∀ (i : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β)
  (aS : PhyslibColdAtoms.Scattering.EdgeArea S β)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯)
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂}
  (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ()) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {z₁ z₂ w₁ w₂ Z : ℝ} (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂) (hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z)
  (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  (window :
    ∀ (i : Fin 2 × Fin 2),
      ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε t : ℝ},
        0 < ε →
          K.τ ≤ t →
            (C * (1 + 1 / ε)) ^ 2 ≤ t →
              ∀ {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ},
                PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                    (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ →
                  ∀
                    {ψ :
                      Fin 2 × Fin 2 →
                        ↥(PhyslibColdAtoms.Scattering.Packet
                            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                              PhyslibColdAtoms.Scattering.Space3))},
                    (∀ (i : Fin 2 × Fin 2),
                        ↑↑(ψ i) =ᵐ[MeasureTheory.volume] fun κ =>
                          PhyslibQuantumMechanics.Bragg.ph
                              (t *
                                (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                                  ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                            PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ) →
                      ∀
                        {a b :
                          ℝ →
                            ℝ →
                              ℝ →
                                (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                                  ↥(PhyslibColdAtoms.Scattering.Packet
                                      (PhyslibColdAtoms.Scattering.Both
                                        PhyslibColdAtoms.Scattering.Space3
                                        PhyslibColdAtoms.Scattering.Space3))},
                        (∀ (φ₁ φ₂ : ℝ),
                            k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) →
                          (∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend ψ) →
                            ∀ (a₀ a₁ b₀ b₁ : ℝ),
                              |PhyslibColdAtoms.Scattering.countCHSH
                                      (fun φ₁ φ₂ i j =>
                                        PhyslibColdAtoms.Scattering.countIn S
                                          (b φ₁ φ₂ K.ρ₁ (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                                      a₀ a₁ b₀ b₁ -
                                    PhyslibColdAtoms.Scattering.countCHSH
                                      (fun φ₁ φ₂ i j =>
                                        ∫ (κ :
                                          PhyslibColdAtoms.Scattering.Both
                                            PhyslibColdAtoms.Scattering.Space3
                                            PhyslibColdAtoms.Scattering.Space3) in
                                          S,
                                          PhyslibColdAtoms.Scattering.modelCount
                                            (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂
                                            (fun n => ↑↑(f n)) 0 i j κ)
                                      a₀ a₁ b₀ b₁| ≤
                                ε +
                                  32 * (Z * (2 + Z) * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2) /
                                    PhyslibColdAtoms.Scattering.pairsIn S f
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F`
- `o : K.Ordered`
- `b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)`
- `b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `mS : MeasurableSet S`
- `hβ : 0 ≤ β`
- `aE : ∀ (i : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β`
- `aS : PhyslibColdAtoms.Scattering.EdgeArea S β`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z`
- `i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁`
- `i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂`
- `window : ∀ (i : Fin 2 × Fin 2), ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`
