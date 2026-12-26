# The flight time from the beam alone

Module `PhyslibColdAtoms.Scattering.BeamFlight`, source [`PhyslibColdAtoms/Scattering/BeamFlight.lean`](../../../PhyslibColdAtoms/Scattering/BeamFlight.lean).

## Overview

A smooth beam of pairs collides, flies for the time `t`, and goes through its laser pulses. `SettledBell` gives the flight time that keeps `S` within `ε` of the model, under conditions on the wave
after the collision. `SmoothPairs` derives these conditions from the beam and the shape of the selections. So here nothing is asked of the wave after the collision any more.

## Key results

* `LongTail.exists_flight_time_of_beam` : **there is a number `C` such that every flight of at least `(C (1 + 1/ε))²` keeps `S` within `ε` of the model.**

## Hypotheses

* The potential is bounded outside a core and `|U| ≤ D/r⁶` from some distance on.
* The beam is smooth (`SmoothBeam`): no pairs of zero relative velocity, two bounded slopes along each ray, and a bounded slope across the rays and in the total momentum.
* The selections have edges of finite area (`EdgeArea`), such as balls, and some pairs are selected.
* The pulses are those of `FlightTimeBell`: finite strength and duration, beams that are sums of plane waves, two momentum states for each atom, one pair per trial.

`C` is shown to exist. It isn't worked out as a number. The square comes from the sharp edges of the selection.

### `PhyslibColdAtoms.Scattering.SmoothBeam.nearSmooth`

```lean
theorem PhyslibColdAtoms.Scattering.SmoothBeam.nearSmooth {k₁ k₂ A : ℝ}
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (h : PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F) :
  PhyslibColdAtoms.Scattering.NearSmooth k₁ k₂ A 0 F
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F`

### `PhyslibColdAtoms.Scattering.LongTail.exists_flight_time_of_beam`

**The flight time from the beam alone.** For a smooth beam, selections with edges of finite area and given pulses there is a number `C`, the same for all `ε` and `t`, such that `S` from the counts of
pairs is within `ε` of the model for every flight with `t ≥ (C (1 + 1/ε))²`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_flight_time_of_beam
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {k₁ k₂ A : ℝ}
  (hF : PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F)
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
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) :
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
                        PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁)
                          (B.flying₂ M P₀ p p' T₂) t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)) →
                      (∀ (φ₁ φ₂ : ℝ) (i : Fin 2 × Fin 2),
                          ↑↑(y φ₁ φ₂ 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
                            PhyslibQuantumMechanics.Bragg.ph
                                (t *
                                  (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                                    ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                              PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ) →
                        ∀ (a₀ a₁ b₀ b₁ : ℝ),
                          |PhyslibColdAtoms.Scattering.countCHSH
                                  (fun φ₁ φ₂ i j =>
                                    PhyslibColdAtoms.Scattering.countIn S (z φ₁ φ₂ K.ρ₁ (i, j)))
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
                            ε
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hF : PhyslibColdAtoms.Scattering.SmoothBeam k₁ k₂ A F`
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
