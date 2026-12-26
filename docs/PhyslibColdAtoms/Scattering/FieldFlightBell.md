# `S` with couplings on the flight between the pulses

Module `PhyslibColdAtoms.Scattering.FieldFlightBell`, source [`PhyslibColdAtoms/Scattering/FieldFlightBell.lean`](../../../PhyslibColdAtoms/Scattering/FieldFlightBell.lean).

## Overview

This file takes `way_flight_le` from the wave of the pair to the numbers of pairs, and to `S`. The wave after the collision is that of a smooth beam, as in `BeamFlight`.

## Key results

* `abs_chsh_sub_le_of_ends` : `S` of any pair that ends near the ideal one.
* `LongTail.exists_way_flight_time` : **there is a number `C`, and every flight of at least the time `(C (1 + 1/ε))²` has an `S` within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model.** `C` holds for all lasers with the same numbers at once.

## Hypotheses

Those of `BeamFlight` and of `FieldFlight`. There is one pair per trial, and no force between the two atoms after the collision.

## A. The counts

### `PhyslibColdAtoms.Scattering.abs_count_sub_le_of_end`

**The counts of a pair that ends within `x` of the ideal one**, up to a phase `γ`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_count_sub_le_of_end {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t)
  (hτ : K.τ ≤ t)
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
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (fly : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (a₂ 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {E :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {γ : ℂ} (g1 : ‖γ‖ = 1) (i j : Fin 2) {x : ℝ}
  (hx :
    PhyslibColdAtoms.Scattering.sizeOf₂ (E - γ • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤
      x) :
  |PhyslibColdAtoms.Scattering.countIn Q (E (PhyslibColdAtoms.Scattering.rung₂ (i, j))) -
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
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `mQ : MeasurableSet Q`
- `hf : K.Wave A₁ A₂ Q t lam e f`
- `fly : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂'`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (a₂ 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `g1 : ‖γ‖ = 1`
- `hx : PhyslibColdAtoms.Scattering.sizeOf₂ (E - γ • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤ x`

### `PhyslibColdAtoms.Scattering.endLoss`

What a finite flight costs, times the flight time, when the pair ends within `Z T + H/s` of the ideal one.

```lean
def PhyslibColdAtoms.Scattering.endLoss (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (Lam d₀ H Z T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def endLoss (K : FlightNumbers) (Lam d₀ H Z T : ℝ) : ℝ := Z * T * (2 * d₀ + H) + H * (2 * T + Z * T) + H * (2 * d₀ + H) + 8 * K.N * d₀ + |K.flightCost Lam Lam| / 32
```

### `PhyslibColdAtoms.Scattering.abs_chsh_sub_le_of_ends`

**`S` of a pair that ends within `Z T + H/s` of the ideal one.**

```lean
theorem PhyslibColdAtoms.Scattering.abs_chsh_sub_le_of_ends {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : K.Bound A₁) (b₂ : K.Bound A₂) (o : K.Ordered) {t s c d₀ H Z : ℝ} (H0 : 0 ≤ H) (d00 : 0 ≤ d₀)
  (s1 : 1 ≤ s) (hst : s ≤ t) (hτ : K.τ ≤ t)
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
  {E :
    ℝ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ends :
    ∀ (φ₁ φ₂ : ℝ)
      (a₂ b₂' :
        ℝ →
          Fin 2 × Fin 2 →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))),
      PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂' →
        a₂ 0 = ψ →
          ∃ γ,
            ‖γ‖ = 1 ∧
              PhyslibColdAtoms.Scattering.sizeOf₂
                  (E φ₁ φ₂ - γ • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤
                Z * PhyslibColdAtoms.Scattering.sizeOf₂ f + H / s)
  (a₀ a₁ b₀ b₁' : ℝ) :
  |PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            PhyslibColdAtoms.Scattering.countIn Q
              (E φ₁ φ₂ (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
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
          PhyslibColdAtoms.Scattering.endLoss K c d₀ H Z (PhyslibColdAtoms.Scattering.sizeOf₂ f) /
            s) /
      PhyslibColdAtoms.Scattering.pairsIn Q f
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `H0 : 0 ≤ H`
- `d00 : 0 ≤ d₀`
- `s1 : 1 ≤ s`
- `hst : s ≤ t`
- `hτ : K.τ ≤ t`
- `mQ : MeasurableSet Q`
- `hf : K.Wave A₁ A₂ Q t (c / s) (c / s) f`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (ψ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d₀ / s`
- `hd : 3 * (d₀ / s) ≤ K.N`
- `long : K.pathCost c ≤ K.N * s`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn Q f`
- `ends : ∀ (φ₁ φ₂ : ℝ) (a₂ b₂' : ℝ → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂' → a₂ 0 = ψ → ∃ γ, ‖γ‖ = 1 ∧ PhyslibColdAtoms.Scattering.sizeOf₂ (E φ₁ φ₂ - γ • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤ Z * PhyslibColdAtoms.Scattering.sizeOf₂ f + H / s`

## B. After a collision

### `PhyslibColdAtoms.Scattering.LongTail.exists_way_flight_time`

**The flight time with couplings that act at all times**, also on the way between the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_way_flight_time
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) (ρ₁ ρ₂ : Type) [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {κ₁ κ₂ A : ℝ}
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
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) (Z : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε t : ℝ},
        0 < ε →
          K.τ ≤ t →
            (C * (1 + 1 / ε)) ^ 2 ≤ t →
              ∀ {B₁ B₂ : ℝ}
                {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁}
                {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂},
                K.Cover k₁ () →
                  K.Cover k₂ () →
                    ∀ {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ y₁ y₂ : ℝ},
                      0 ≤ z₁ + z₂ →
                        0 ≤ w₁ + w₂ →
                          0 ≤ y₁ + y₂ →
                            2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 4 * (y₁ + y₂) ≤ Z →
                              k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁ →
                                k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂ →
                                  (∀ (i : Fin 2 × Fin 2),
                                      ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i),
                                        WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) →
                                    ∀
                                      {F₁ :
                                        PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁)
                                          PhyslibColdAtoms.Scattering.Space3}
                                      {F₂ :
                                        PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂)
                                          PhyslibColdAtoms.Scattering.Space3},
                                      PhyslibColdAtoms.Scattering.WayLasers F₁ →
                                        PhyslibColdAtoms.Scattering.WayLasers F₂ →
                                          PhyslibColdAtoms.Scattering.IdleWay F₁ D₁ K.σ (t + K.ρ₀)
                                              y₁ →
                                            PhyslibColdAtoms.Scattering.IdleWay F₂ D₂ K.σ (t + K.ρ₀)
                                                y₂ →
                                              ∀
                                                {Φ :
                                                  PhyslibColdAtoms.Scattering.Space3 →
                                                    PhyslibColdAtoms.Scattering.Space3 → ℂ},
                                                PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                                                    (fun P =>
                                                      ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                              hR hD ⋯ t)
                                                            (F P)))
                                                    Φ →
                                                  ∀
                                                    {ψ :
                                                      Fin 2 × Fin 2 →
                                                        ↥(PhyslibColdAtoms.Scattering.Packet
                                                            (PhyslibColdAtoms.Scattering.Both
                                                              PhyslibColdAtoms.Scattering.Space3
                                                              PhyslibColdAtoms.Scattering.Space3))},
                                                    (∀ (i : Fin 2 × Fin 2),
                                                        ↑↑(ψ i) =ᵐ[MeasureTheory.volume] fun κ =>
                                                          PhyslibQuantumMechanics.Bragg.ph
                                                              (t *
                                                                (![0, (B.flying₁ M P₀ p p' T₁).freq]
                                                                    i.1 +
                                                                  ![0,
                                                                      (B.flying₂ M P₀ p p' T₂).freq]
                                                                    i.2)) *
                                                            PhyslibColdAtoms.Scattering.nearSelected
                                                              p p' (E i) Φ i κ) →
                                                      ∀
                                                        {a c b :
                                                          ℝ →
                                                            ℝ →
                                                              ℝ →
                                                                (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                                                                  ↥(PhyslibColdAtoms.Scattering.Packet
                                                                      (PhyslibColdAtoms.Scattering.Both
                                                                        PhyslibColdAtoms.Scattering.Space3
                                                                        PhyslibColdAtoms.Scattering.Space3))},
                                                        (∀ (φ₁ φ₂ : ℝ),
                                                            PhyslibColdAtoms.Scattering.WayPulses
                                                              (k₁.mirror ()) F₁ (k₁.split () φ₁)
                                                              (k₂.mirror ()) F₂ (k₂.split () φ₂) t
                                                              (2 * t) K.σ K.ρ₀ K.ρ₁ (a φ₁ φ₂)
                                                              (c φ₁ φ₂) (b φ₁ φ₂)) →
                                                          (∀ (φ₁ φ₂ : ℝ),
                                                              a φ₁ φ₂ 0 =
                                                                PhyslibColdAtoms.Scattering.extend
                                                                  ψ) →
                                                            ∀ (a₀ a₁ b₀ b₁ : ℝ),
                                                              |PhyslibColdAtoms.Scattering.countCHSH
                                                                      (fun φ₁ φ₂ i j =>
                                                                        PhyslibColdAtoms.Scattering.countIn
                                                                          S
                                                                          (b φ₁ φ₂ K.ρ₁
                                                                            (PhyslibColdAtoms.Scattering.rung₂
                                                                              (i, j))))
                                                                      a₀ a₁ b₀ b₁ -
                                                                    PhyslibColdAtoms.Scattering.countCHSH
                                                                      (fun φ₁ φ₂ i j =>
                                                                        ∫ (κ :
                                                                          PhyslibColdAtoms.Scattering.Both
                                                                            PhyslibColdAtoms.Scattering.Space3
                                                                            PhyslibColdAtoms.Scattering.Space3) in
                                                                          S,
                                                                          PhyslibColdAtoms.Scattering.modelCount
                                                                            (B.flying₁ M P₀ p p' T₁)
                                                                            (B.flying₂ M P₀ p p' T₂)
                                                                            φ₁ φ₂ (fun n => ↑↑(f n))
                                                                            0 i j κ)
                                                                      a₀ a₁ b₀ b₁| ≤
                                                                ε +
                                                                  32 *
                                                                      (Z * (2 + Z) *
                                                                        PhyslibColdAtoms.Scattering.sizeOf₂
                                                                            f ^
                                                                          2) /
                                                                    PhyslibColdAtoms.Scattering.pairsIn
                                                                      S f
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
