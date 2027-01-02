# How long the flights must be, the collision included

Module `PhyslibColdAtoms.Scattering.SettledBell`, source [`PhyslibColdAtoms/Scattering/SettledBell.lean`](../../../PhyslibColdAtoms/Scattering/SettledBell.lean).

## Overview

`FlightTimeBell` bounds how long the flights must be for a given loss of `S`, up to the distance `g` of the collision's wave from
its final momenta. `SettlingRate` shows that `g` falls like `1/t` for smooth final momenta, and `MomentaSlopes` that a smooth beam
gives them. Together they give one flight time: `S` stays within `ε + 1536 N Q/P` of the model if `s > (flightCost + 1024 N C A)/(P ε)`.
Here `0 < s ≤ t`. Use `s = t` for inverse-time bounds on both the wave and the selection boundary,
or `s = √t` if a sharp cut gives inverse-square-root bounds. In the latter case `t` must exceed the
square of the threshold. `A` is the size of the amplitude of the incoming beam and of its slopes, summed over the total momenta, and `Q` the size of the part of the beam that isn't smooth.
`C` depends on the potential, the masses and the range of the wave numbers. It is shown to exist and isn't a number to plan with.

`s` also has to be long enough for `pathCost ≤ N s` and `6 (2 C A/s + 3 Q) ≤ N`. `BeamFlight` derives the conditions on the wave from the beam and the selection.

## Key results

* `NearSmooth` : beams that come close to packets with two bounded slopes along each ray, for every total momentum.
* `LongTail.exists_gap_rate` : **how fast the whole wave of a pair settles**.
* `LongTail.exists_flight_time` : **the flight time that keeps `S`**, up to the constant `C`.

## Hypotheses

Those of `FlightTimeBell` and `MomentaSlopes`, among them that the wave is steady and that few pairs are near the edge of the selection, `lam ≤ Lam/s` and `e ≤ E'/s` with fixed `Lam` and `E'`. The part of the incoming beam that isn't covered by smooth packets has the
size `Q` and stays in the result as `1536 N Q/P`. It is zero when the beam is made of such packets. Nothing is asked of the slopes of the final momenta. The constant `C` is shown to exist. It isn't worked out as a number.

### `PhyslibColdAtoms.Scattering.NearSmooth`

**Beams that come close to smooth packets.** For each total momentum `P` the wave `F P` is within `q P` of a packet with
wave numbers from `k₁` to `k₂` that has two slopes along each ray, bounded by `m P`. `A` and `Q` are the sizes of `m` and `q` over all `P`.

```lean
structure PhyslibColdAtoms.Scattering.NearSmooth (k₁ k₂ A Q : ℝ)
  (F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable) : Prop
```

Definition:

```lean
structure NearSmooth (k₁ k₂ A Q : ℝ) (F : Space3 → SquareIntegrable) : Prop where
  A_nonneg : 0 ≤ A
  Q_nonneg : 0 ≤ Q
  exists_packets : ∃ (θ : Space3 → Space3 → ℂ) (h : ∀ P, IsPacket k₁ k₂ (θ P)) (m q : Space3 → ℝ), (∀ P, RayBounds (m P) (θ P)) ∧
    (∀ P, ‖F P - (h P).memLp.toLp (θ P)‖ ≤ q P) ∧ Integrable (fun P => m P ^ 2) ∧ Integrable (fun P => q P ^ 2) ∧ ∫ P, m P ^ 2 ≤ A ^ 2 ∧ ∫ P, q P ^ 2 ≤ Q ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_gap_rate`

**How fast the whole wave of a pair settles** after the collision, all total momenta together. `A` and `Q` belong to the incoming beam.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_gap_rate {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
        {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ},
        PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G →
          ∀ {A Q t : ℝ},
            PhyslibColdAtoms.Scattering.NearSmooth k₁ k₂ A Q F →
              0 < t →
                ∀ {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ},
                  PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P)))
                      Φ →
                    ∫⁻ (y :
                        PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
                        ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1
                              (M.split y).2‖ₑ ^
                          2 ≤
                      ENNReal.ofReal ((2 * C * A / t + 3 * Q) ^ 2)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.exists_flight_time`

**How long the flights must be, the collision included.** The pair collides, flies for the time `t`, and then goes through its laser beams. `S`
from the numbers of pairs is within `ε + 1536 N Q/P` of the `S` of the model for the final momenta of the collision, for every flight with
`s > (flightCost + 1024 N C A)/(P ε)`. `s` is `t` or `√t`, for which `lam ≤ Lam/s` and `e ≤ E'/s` have to hold. `A` and `Q` belong to the incoming beam `F`. For a beam of smooth packets `Q` is zero.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_flight_time {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
        (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
        {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
        (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {A Q : ℝ},
        PhyslibColdAtoms.Scattering.NearSmooth k₁ k₂ A Q F →
          ∀ {K : PhyslibColdAtoms.Scattering.FlightNumbers},
            K.Ordered →
              ∀ (B : PhyslibColdAtoms.Scattering.BraggBeams)
                (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) (T₁ T₂ : ℝ),
                K.Bound (B.flying₁ M P₀ p p' T₁) →
                  K.Bound (B.flying₂ M P₀ p p' T₂) →
                    ∀
                      {E :
                        Fin 2 × Fin 2 →
                          Set
                            (PhyslibColdAtoms.Scattering.Space3 ×
                              PhyslibColdAtoms.Scattering.Space3)}
                      (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
                      {f :
                        Fin 2 × Fin 2 →
                          ↥(PhyslibColdAtoms.Scattering.Packet
                              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                                PhyslibColdAtoms.Scattering.Space3))},
                      (f = fun i =>
                          MeasureTheory.MemLp.toLp
                            (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯) →
                        ∀ {t s lam e Lam E' ε : ℝ},
                          0 < s →
                            s ≤ t →
                              K.τ ≤ t →
                                ∀
                                  {S :
                                    Set
                                      (PhyslibColdAtoms.Scattering.Both
                                        PhyslibColdAtoms.Scattering.Space3
                                        PhyslibColdAtoms.Scattering.Space3)},
                                  MeasurableSet S →
                                    K.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) S t lam
                                        e f →
                                      lam ≤ Lam / s →
                                        e ≤ E' / s →
                                          0 < PhyslibColdAtoms.Scattering.pairsIn S f →
                                            0 < ε →
                                              K.pathCost Lam ≤ K.N * s →
                                                (K.flightCost Lam E' + 1024 * K.N * C * A) /
                                                      (PhyslibColdAtoms.Scattering.pairsIn S f *
                                                        ε) <
                                                    s →
                                                  6 * (2 * C * A / s + 3 * Q) ≤ K.N →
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
                                                          {y z :
                                                            ℝ →
                                                              ℝ →
                                                                ℝ →
                                                                  Fin 2 × Fin 2 →
                                                                    ↥(PhyslibColdAtoms.Scattering.Packet
                                                                        (PhyslibColdAtoms.Scattering.Both
                                                                          PhyslibColdAtoms.Scattering.Space3
                                                                          PhyslibColdAtoms.Scattering.Space3))},
                                                          (∀ (φ₁ φ₂ : ℝ),
                                                              PhyslibColdAtoms.Scattering.PairFlight
                                                                (B.flying₁ M P₀ p p' T₁)
                                                                (B.flying₂ M P₀ p p' T₂) t K.σ K.ρ₀
                                                                K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)) →
                                                            (∀ (φ₁ φ₂ : ℝ) (i : Fin 2 × Fin 2),
                                                                ↑↑(y φ₁ φ₂ 0
                                                                        i) =ᵐ[MeasureTheory.volume]
                                                                  fun κ =>
                                                                  PhyslibQuantumMechanics.Bragg.ph
                                                                      (t *
                                                                        (![0,
                                                                              (B.flying₁ M P₀ p p'
                                                                                  T₁).freq]
                                                                            i.1 +
                                                                          ![0,
                                                                              (B.flying₂ M P₀ p p'
                                                                                  T₂).freq]
                                                                            i.2)) *
                                                                    PhyslibColdAtoms.Scattering.nearSelected
                                                                      p p' (E i) Φ i κ) →
                                                              ∀ (a₀ a₁ b₀ b₁ : ℝ),
                                                                |PhyslibColdAtoms.Scattering.countCHSH
                                                                        (fun φ₁ φ₂ i j =>
                                                                          PhyslibColdAtoms.Scattering.countIn
                                                                            S (z φ₁ φ₂ K.ρ₁ (i, j)))
                                                                        a₀ a₁ b₀ b₁ -
                                                                      PhyslibColdAtoms.Scattering.countCHSH
                                                                        (fun φ₁ φ₂ i j =>
                                                                          ∫ (κ :
                                                                            PhyslibColdAtoms.Scattering.Both
                                                                              PhyslibColdAtoms.Scattering.Space3
                                                                              PhyslibColdAtoms.Scattering.Space3) in
                                                                            S,
                                                                            PhyslibColdAtoms.Scattering.modelCount
                                                                              (B.flying₁ M P₀ p p'
                                                                                T₁)
                                                                              (B.flying₂ M P₀ p p'
                                                                                T₂)
                                                                              φ₁ φ₂
                                                                              (fun n => ↑↑(f n)) 0 i
                                                                              j κ)
                                                                        a₀ a₁ b₀ b₁| ≤
                                                                  ε +
                                                                    1536 * K.N * Q /
                                                                      PhyslibColdAtoms.Scattering.pairsIn
                                                                        S f
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
