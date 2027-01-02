# One speed of light for every flight time

Module `PhyslibColdAtoms.Scattering.ShiftFlightTime`, source [`PhyslibColdAtoms/Scattering/ShiftFlightTime.lean`](../../../PhyslibColdAtoms/Scattering/ShiftFlightTime.lean).

## Overview

In `FieldFlightTime` and `PhotonDispersion` the light must be faster for a longer flight, because the bound counts the whole shift of the energy by the quantum field. This file joins `ShiftPulses` and `ShiftCounts`. The shift drops out of `S` when the field acts on both flights, so one speed of light is enough for every flight.

## Key results

* `LongTail.exists_shift_flight_time` : the flight time for any couplings on the two flights that only shift the energies. The shift that is allowed doesn't depend on the flight time.
* `LongTail.exists_field_flight_all` : the same for the quantum field, with one frequency for every flight time.
* `exists_speed_all_flights` : **for any `ε > 0` there are pulses and a number `C`. For each `ε' > 0` there is one speed `c₀`, and for all light that is faster and every flight of at least the time `(C (1 + 1/ε'))²`, `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `PhotonDispersion`, with one change. There the pair enters the mirror pulses without photons, and the field acts from then on. Here the field acts from the time `t₁` before the mirror pulses on, and the pair has no photons at that time. The field is off for the first part `t - t₁` of the first flight, which is at most `h`. `h` is any fixed number,
and `C` and `c₀` depend on it.

The wave at the time `t₁` before the mirror pulses is the one that a free flight takes to the wave of the collision at the mirror pulses. That wave is exact, with the force between the atoms. So the force and the field never act together here: what the tail of the force does after the time `h` is counted as if the field were off.

The speed `c₀` has no value here. Motions with these couplings exist for every start, by `exists_fieldPulses`.

## A. `S` with small shifts

### `PhyslibColdAtoms.Scattering.FlightNumbers.shiftPath`

What the pulses cost for a pair with `J` states, over `1/s + l`.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.shiftPath (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (J : ℕ) (c d₀ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shiftPath (J : ℕ) (c d₀ : ℝ) : ℝ := 4 * d₀ + |K.nearPath J c| + 64 * K.a * (√J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) * K.m * K.N
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.shiftPlaces`

What the interference of the missed parts and the unequal flights cost, over `1/s + l`.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.shiftPlaces
  (K : PhyslibColdAtoms.Scattering.FlightNumbers) (c h : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shiftPlaces (c h : ℝ) : ℝ := |K.overlap 1 c c| + 2048 * K.N ^ 2 * (1 + Real.pi / K.w) + 144 * h * K.N ^ 2
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.shiftLoss`

What both cost together for the counts. `Z` is how far the lasers are off, and `T` the size of the wave.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.shiftLoss (K : PhyslibColdAtoms.Scattering.FlightNumbers)
  (J : ℕ) (c d₀ h Z T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shiftLoss (J : ℕ) (c d₀ h Z T : ℝ) : ℝ :=
  Z * T * (2 * d₀ + (12 * T + 2 * K.shiftPath J c d₀)) + (12 * T + 2 * K.shiftPath J c d₀) * (2 * T + Z * T) + 2 * (12 * T + 2 * K.shiftPath J c d₀) * (2 * d₀ + (12 * T + 2 * K.shiftPath J c d₀)) +
    2 * K.shiftPath J c d₀ * T + 2 * K.shiftPath J c d₀ * (2 * d₀ + K.shiftPath J c d₀) + K.shiftPlaces c h
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.shift_costs_le`

A long flight with a small shift costs little, and not more for a longer flight.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.shift_costs_le
  {A₁ : PhyslibColdAtoms.Scattering.FlyingAtom} {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : K.Bound A₁) (o : K.Ordered) (N0 : 0 ≤ K.N) (V0 : 0 ≤ K.V) (J : ℕ) {t s c d₀ l T : ℝ}
  (hs : 0 < s) (hst : s ≤ t) (d00 : 0 ≤ d₀) (l0 : 0 ≤ l) (hT : T ≤ 4 * t) :
  K.nearCost J t (K.withShift (c / s) l T t) (d₀ / s) ≤ K.shiftPath J c d₀ * (1 / s + l) ∧
    K.overlap t (K.withShift (c / s) l T t) (c / s) ≤
      (|K.overlap 1 c c| + 2048 * K.N ^ 2 * (1 + Real.pi / K.w)) * (1 / s + l)
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `o : K.Ordered`
- `N0 : 0 ≤ K.N`
- `V0 : 0 ≤ K.V`
- `hs : 0 < s`
- `hst : s ≤ t`
- `d00 : 0 ≤ d₀`
- `l0 : 0 ≤ l`
- `hT : T ≤ 4 * t`

### `PhyslibColdAtoms.Scattering.abs_countIn_near_le`

The count in a state near `γ y`, for two sizes of error in turn.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countIn_near_le
  {Q :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mQ : MeasurableSet Q)
  {E y g :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))}
  {γ : ℂ} (g1 : ‖γ‖ = 1) {n x₁ x₂ : ℝ} (ny : ‖y‖ ≤ n) (h₁ : ‖E - γ • y‖ ≤ x₁) (h₂ : ‖y - g‖ ≤ x₂) :
  |PhyslibColdAtoms.Scattering.countIn Q E - PhyslibColdAtoms.Scattering.countIn Q g| ≤
    x₁ * (2 * n + x₁) + x₂ * (2 * n + x₂)
```

Hypotheses:

- `mQ : MeasurableSet Q`
- `g1 : ‖γ‖ = 1`
- `ny : ‖y‖ ≤ n`
- `h₁ : ‖E - γ • y‖ ≤ x₁`
- `h₂ : ‖y - g‖ ≤ x₂`

## B. After a collision

### `PhyslibColdAtoms.Scattering.LongTail.exists_shift_flight_time`

**The flight time with couplings that act at all times and only shift the energies.** For each `ε` there is a number `l`, and shifts up to `l` change `S` by at most `ε`, for every flight that is long enough. `l` doesn't depend on the flight time. The couplings act from the time `t₁` before the mirror pulses on, which begins at most `h` after the
collision.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_shift_flight_time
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
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) {Z h : ℝ} (Z0 : 0 ≤ Z) (h0 : 0 ≤ h) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε : ℝ},
        0 < ε →
          ∃ l > 0,
            ∀ {t t₁ : ℝ},
              K.τ ≤ t →
                (C * (1 + 1 / ε)) ^ 2 ≤ t →
                  0 ≤ t₁ →
                    t₁ ≤ t →
                      t - t₁ ≤ h →
                        ∀ {B₁ B₂ : ℝ}
                          {k₁ :
                            PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit
                              B₁}
                          {k₂ :
                            PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit
                              B₂},
                          K.Cover k₁ () →
                            K.Cover k₂ () →
                              ∀ {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ : ℝ},
                                0 ≤ z₁ + z₂ →
                                  0 ≤ w₁ + w₂ →
                                    2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z →
                                      k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁ →
                                        k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂ →
                                          (∀ (i : Fin 2 × Fin 2),
                                              ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i),
                                                WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) →
                                            ∀
                                              {E₁ F₁ :
                                                PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁)
                                                  PhyslibColdAtoms.Scattering.Space3}
                                              {E₂ F₂ :
                                                PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂)
                                                  PhyslibColdAtoms.Scattering.Space3},
                                              PhyslibColdAtoms.Scattering.WayLasers E₁ →
                                                PhyslibColdAtoms.Scattering.WayLasers E₂ →
                                                  PhyslibColdAtoms.Scattering.WayLasers F₁ →
                                                    PhyslibColdAtoms.Scattering.WayLasers F₂ →
                                                      ∀
                                                        {s₁ s₂ :
                                                          Fin 2 →
                                                            PhyslibColdAtoms.Scattering.Space3 → ℝ},
                                                        PhyslibColdAtoms.Scattering.SmallShift s₁
                                                            l →
                                                          PhyslibColdAtoms.Scattering.SmallShift s₂
                                                              l →
                                                            PhyslibColdAtoms.Scattering.ShiftedWay
                                                                E₁ D₁ (-t₁) 0 s₁ l →
                                                              PhyslibColdAtoms.Scattering.ShiftedWay
                                                                  E₂ D₂ (-t₁) 0 s₂ l →
                                                                PhyslibColdAtoms.Scattering.ShiftedWay
                                                                    F₁ D₁ K.σ (t + K.ρ₀) s₁ l →
                                                                  PhyslibColdAtoms.Scattering.ShiftedWay
                                                                      F₂ D₂ K.σ (t + K.ρ₀) s₂ l →
                                                                    ∀
                                                                      {Φ :
                                                                        PhyslibColdAtoms.Scattering.Space3 →
                                                                          PhyslibColdAtoms.Scattering.Space3 →
                                                                            ℂ},
                                                                      PhyslibColdAtoms.Scattering.IsWaveOfPair
                                                                          M t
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
                                                                              ↑↑(ψ
                                                                                      i) =ᵐ[MeasureTheory.volume]
                                                                                fun κ =>
                                                                                PhyslibQuantumMechanics.Bragg.ph
                                                                                    (t *
                                                                                      (![0,
                                                                                            (B.flying₁
                                                                                                M P₀
                                                                                                p p'
                                                                                                T₁).freq]
                                                                                          i.1 +
                                                                                        ![0,
                                                                                            (B.flying₂
                                                                                                M P₀
                                                                                                p p'
                                                                                                T₂).freq]
                                                                                          i.2)) *
                                                                                  PhyslibColdAtoms.Scattering.nearSelected
                                                                                    p p' (E i) Φ i
                                                                                    κ) →
                                                                            ∀
                                                                              {x a c b :
                                                                                ℝ →
                                                                                  ℝ →
                                                                                    ℝ →
                                                                                      (Fin 2 ⊕ ρ₁) ×
                                                                                          (Fin 2 ⊕
                                                                                            ρ₂) →
                                                                                        ↥(PhyslibColdAtoms.Scattering.Packet
                                                                                            (PhyslibColdAtoms.Scattering.Both
                                                                                              PhyslibColdAtoms.Scattering.Space3
                                                                                              PhyslibColdAtoms.Scattering.Space3))},
                                                                              (∀ (φ₁ φ₂ : ℝ),
                                                                                  PhyslibColdAtoms.Scattering.FieldPulses
                                                                                    E₁
                                                                                    (k₁.mirror ())
                                                                                    F₁
                                                                                    (k₁.split () φ₁)
                                                                                    E₂
                                                                                    (k₂.mirror ())
                                                                                    F₂
                                                                                    (k₂.split () φ₂)
                                                                                    t (2 * t) t₁ K.σ
                                                                                    K.ρ₀ K.ρ₁
                                                                                    (x φ₁ φ₂)
                                                                                    (a φ₁ φ₂)
                                                                                    (c φ₁ φ₂)
                                                                                    (b φ₁ φ₂)) →
                                                                                (∀ (φ₁ φ₂ : ℝ),
                                                                                    x φ₁ φ₂ (-t₁) =
                                                                                      PhyslibColdAtoms.Scattering.extend
                                                                                        ψ) →
                                                                                  ∀
                                                                                    (a₀ a₁ b₀ b₁ :
                                                                                      ℝ),
                                                                                    |PhyslibColdAtoms.Scattering.countCHSH
                                                                                            (fun φ₁
                                                                                                φ₂ i
                                                                                                j =>
                                                                                              ⋯)
                                                                                            a₀ a₁ b₀
                                                                                            b₁ -
                                                                                          PhyslibColdAtoms.Scattering.countCHSH
                                                                                            (fun φ₁
                                                                                                φ₂ i
                                                                                                j =>
                                                                                              ⋯)
                                                                                            a₀ a₁ b₀
                                                                                            b₁| ≤
                                                                                      ε +
                                                                                        32 *
                                                                                            (Z *
                                                                                                (2 +
                                                                                                  Z) *
                                                                                              ⋯) /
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
- `Z0 : 0 ≤ Z`
- `h0 : 0 ≤ h`

### `PhyslibColdAtoms.Scattering.LongTail.exists_field_flight_all`

**The flight time for two atoms that feel the quantum field at all times, with one frequency for every flight time.** The field acts from the time `t₁` before the mirror pulses on, which begins at most `h` after the collision. The light is within `q`, comes in the fields `F₁`, `F₁'`, `F₂` and `F₂'` and is off by at most `ε`. Neither `C` nor
the frequency `ω'` depends on the times `t` and `t₁`, on the momenta of the photons or on the modes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_field_flight_all
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂]
  [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁]
  [DecidableEq K₂] {N₁ N₂ : ℕ}
  [DecidableEq (ρ₁ ⊕ PhyslibColdAtoms.Scattering.Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁)]
  [DecidableEq (ρ₂ ⊕ PhyslibColdAtoms.Scattering.Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂)] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} {κ₁ κ₂ A : ℝ}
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
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) {m₁ n₁ m₂ n₂ : ℝ}
  (l₁ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁)
  (l₂ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂)
  {level₁ : J₁ → PhyslibColdAtoms.Scattering.Level K₁ N₁}
  {level₂ : J₂ → PhyslibColdAtoms.Scattering.Level K₂ N₂} (out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0)
  (out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {R' : ℝ} (hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R') (hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R')
  (window :
    ∀ (i : Fin 2 × Fin 2),
      ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂)
  (F₁ F₁' F₂ F₂' : PhyslibColdAtoms.Scattering.LightFields)
  (q C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ) {ε h : ℝ} (hε : 0 < ε)
  (h0 : 0 ≤ h) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε' : ℝ},
        0 < ε' →
          ∃ ω',
            ∀ {t t₁ : ℝ},
              K.τ ≤ t →
                (C * (1 + 1 / ε')) ^ 2 ≤ t →
                  0 ≤ t₁ →
                    t₁ ≤ t →
                      t - t₁ ≤ h →
                        ∀ ω₁ ≥ ω',
                          ∀ ω₂ ≥ ω',
                            ∀ {M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁}
                              {M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂}
                              {photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3}
                              {ℓ₁ :
                                PhyslibColdAtoms.Scattering.LightAtom (B.flying₁ M P₀ p p' T₁) r₁
                                  (PhyslibColdAtoms.Scattering.dressedRung x₁)}
                              {ℓ₂ :
                                PhyslibColdAtoms.Scattering.LightAtom (B.flying₂ M P₀ p p' T₂) r₂
                                  (PhyslibColdAtoms.Scattering.dressedRung x₂)},
                              ℓ₁.InField M₁ γ₁ photon₁ →
                                ℓ₂.InField M₂ γ₂ photon₂ →
                                  ℓ₁.mirror = F₁ →
                                    ℓ₁.split = F₁' →
                                      ℓ₂.mirror = F₂ →
                                        ℓ₂.split = F₂' →
                                          M₁.Within photon₁ q →
                                            M₂.Within photon₂ q →
                                              ∀
                                                (c₁ :
                                                  (PhyslibColdAtoms.Scattering.LightAtom.whole
                                                        level₁ ℓ₁ M₁ ω₁).Beams
                                                    D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
                                                (c₂ :
                                                  (PhyslibColdAtoms.Scattering.LightAtom.whole
                                                        level₂ ℓ₂ M₂ ω₂).Beams
                                                    D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂)
                                                {z₁ u₁ z₂ u₂ : ℝ},
                                                PhyslibColdAtoms.Scattering.LightAtom.Good γ₁ M₁ ℓ₁
                                                    out₁ ω₁ D₁ K.σ K.ρ₀ K.ρ₁ c₁ z₁ u₁ →
                                                  PhyslibColdAtoms.Scattering.LightAtom.Good γ₂ M₂
                                                      ℓ₂ out₂ ω₂ D₂ K.σ K.ρ₀ K.ρ₁ c₂ z₂ u₂ →
                                                    2 * (z₁ + z₂) + 4 * (u₁ + u₂) ≤ ε →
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
                                                                ↑↑(ψ i) =ᵐ[MeasureTheory.volume]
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
                                                              ∀
                                                                {x a c b :
                                                                  ℝ →
                                                                    ℝ →
                                                                      ℝ →
                                                                        (Fin 2 ⊕
                                                                              ρ₁ ⊕
                                                                                PhyslibColdAtoms.Scattering.Dressed
                                                                                    X₁ Γ₁ K₁ N₁ ⊕
                                                                                  J₁) ×
                                                                            (Fin 2 ⊕
                                                                              ρ₂ ⊕
                                                                                PhyslibColdAtoms.Scattering.Dressed
                                                                                    X₂ Γ₂ K₂ N₂ ⊕
                                                                                  J₂) →
                                                                          ↥(PhyslibColdAtoms.Scattering.Packet
                                                                              (PhyslibColdAtoms.Scattering.Both
                                                                                PhyslibColdAtoms.Scattering.Space3
                                                                                PhyslibColdAtoms.Scattering.Space3))},
                                                                (∀ (φ₁ φ₂ : ℝ),
                                                                    PhyslibColdAtoms.Scattering.FieldPulses
                                                                      (PhyslibColdAtoms.Scattering.LightAtom.onTheWay
                                                                        γ₁ level₁ ℓ₁ M₁ ω₁ (-t₁) 0)
                                                                      ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                            γ₁ out₁ c₁ K.σ K.ρ₀
                                                                            K.ρ₁).mirror
                                                                        ())
                                                                      (PhyslibColdAtoms.Scattering.LightAtom.onTheWay
                                                                        γ₁ level₁ ℓ₁ M₁ ω₁ K.σ
                                                                        (t + K.ρ₀))
                                                                      ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                            γ₁ out₁ c₁ K.σ K.ρ₀
                                                                            K.ρ₁).split
                                                                        () φ₁)
                                                                      (PhyslibColdAtoms.Scattering.LightAtom.onTheWay
                                                                        γ₂ level₂ ℓ₂ M₂ ω₂ (-t₁) 0)
                                                                      ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                            γ₂ out₂ c₂ K.σ K.ρ₀
                                                                            K.ρ₁).mirror
                                                                        ())
                                                                      (PhyslibColdAtoms.Scattering.LightAtom.onTheWay
                                                                        γ₂ level₂ ℓ₂ M₂ ω₂ K.σ
                                                                        (t + K.ρ₀))
                                                                      ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                            γ₂ out₂ c₂ K.σ K.ρ₀
                                                                            K.ρ₁).split
                                                                        () φ₂)
                                                                      t (2 * t) t₁ K.σ K.ρ₀ K.ρ₁
                                                                      (x φ₁ φ₂) (a φ₁ φ₂) (c φ₁ φ₂)
                                                                      (b φ₁ φ₂)) →
                                                                  (∀ (φ₁ φ₂ : ℝ),
                                                                      x φ₁ φ₂ (-t₁) =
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
                                                                                    (B.flying₁ M P₀
                                                                                      p p' T₁)
                                                                                    (B.flying₂ M P₀
                                                                                      p p' T₂)
                                                                                    φ₁ φ₂
                                                                                    (fun n => ↑⋯) 0
                                                                                    i j κ)
                                                                              a₀ a₁ b₀ b₁| ≤
                                                                        ε' +
                                                                          32 *
                                                                              (ε * (2 + ε) *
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
- `l₁ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁`
- `l₂ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂`
- `out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0`
- `out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0`
- `hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R'`
- `hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R'`
- `window : ∀ (i : Fin 2 × Fin 2), ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`
- `hε : 0 < ε`
- `h0 : 0 ≤ h`

## C. Photons with the frequency `ω = c k`

### `PhyslibColdAtoms.Scattering.exists_speed_all_flights`

**One speed of light for every flight time.** Two atoms collide, fly through their mirror pulses and their splitting pulses, and feel the quantum field all the time, on both flights and during the pulses. All photons have the frequency `ω = c k`. The first part is that of `exists_light_beams`. `k₁` and `k₂` are the momenta of a photon at the
resonance of the two atoms, and `D₁` and `D₂` the detunings of their first beams. `C` depends neither on the speed of light nor on the modes. **For each `ε'` there is one `c₀`, and for all light that is faster and for every flight of at least the time `(C (1 + 1/ε'))²`, `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.** The field starts
to act at the time `t₁` before the mirror pulses, at most `h` after the collision, on a pair without photons. `h` is any number that is fixed before `C` and `c₀`. Such beams and modes exist for each `c` above `c₀`, with any couplings and any directions of the modes.

```lean
theorem PhyslibColdAtoms.Scattering.exists_speed_all_flights {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E,
              E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                E.mismatch ^ 2 ≤ ε ∧
                  ∀ {r₀ : ℝ},
                    0 < r₀ →
                      ∀ {η : ℝ},
                        2 * (w + η) ≤ ‖p' - p‖ →
                          ∀ {k₁ k₂ q : ℝ},
                            ‖p' - p‖ < 2 * k₁ →
                              ‖p' - p‖ < 2 * k₂ →
                                0 ≤ q →
                                  ∀ (red₁ red₂ : Bool),
                                    ∃ B,
                                      (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                        ∀ {T₁ T₂ σ ρ₀ ρ' : ℝ},
                                          0 ≤ ρ₀ →
                                            B.lasers.mirror₁.duration ≤ σ →
                                              B.lasers.mirror₂.duration ≤ σ →
                                                ρ₀ ≤ B.lasers.mirror₁.duration + T₁ →
                                                  ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
                                                    B.lasers.mirror₁.duration + T₁ +
                                                          B.lasers.split₁.duration ≤
                                                        ρ' →
                                                      B.lasers.mirror₂.duration + T₂ +
                                                            B.lasers.split₂.duration ≤
                                                          ρ' →
                                                        ∃ D₁ D₂ w₁ V₁ Y w₂ V₂,
                                                          (D₁ < 0 ↔ red₁ = true) ∧
                                                            (D₂ < 0 ↔ red₂ = true) ∧
                                                              ∀
                                                                {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ :
                                                                  Type}
                                                                [inst : Fintype ρ₁]
                                                                [inst_1 : Fintype ρ₂]
                                                                [inst_2 : Fintype X₁]
                                                                [inst_3 : Fintype X₂]
                                                                [inst_4 : Fintype Γ₁]
                                                                [inst_5 : Fintype Γ₂]
                                                                [inst_6 : Fintype K₁]
                                                                [inst_7 : Fintype K₂]
                                                                [inst_8 : Fintype J₁]
                                                                [inst_9 : Fintype J₂], ⋯
```

Hypotheses:

- `hε : 0 < ε`
