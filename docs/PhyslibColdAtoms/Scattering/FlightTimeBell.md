# How long the flights must be

Module `PhyslibColdAtoms.Scattering.FlightTimeBell`, source [`PhyslibColdAtoms/Scattering/FlightTimeBell.lean`](../../../PhyslibColdAtoms/Scattering/FlightTimeBell.lean).

## Overview

The value of `S` after a flight of the time `t` differs from the one of the model by an error that falls like `1/t`, if two bounds on the wave fall like `1/t`: `lam ≤ Lam/t` for how much it changes over a momentum `1/t` (`Steady`), and
`e ≤ E/t` for the pairs that close to the edge of the selection (`Edge`), with fixed `Lam` and `E`. So a flight that is long enough for a given loss `ε` has an explicit length, `flightCost/(P ε)`, with the number `P` of selected pairs per
trial. What the wave lacks of its final momenta when the pulses begin comes on top of `ε`. `flightCost` is a formula in the strengths and durations of the pulses, the widths of the beams, the kick of the lasers, the velocities of the atoms, and the size of the place in which the
pairs start.

A wave that is cut off at the edge of a selection is steady only up to `√e` (`Steady.cut`). If `e` falls like `1/t`, the errors fall like `1/√t`, and the same formula holds with `√t` in place of `t`. That `e` falls like this is a hypothesis on the
edge. It isn't true of every measurable selection. `SelectionEdge` proves it for edges of finite area, and `SmoothPairs` derives both bounds after a collision from the beam.

## Key results

* `abs_countCHSH_sub_le_of_counts` : `S` from counts that are off by at most `x` is off by at most `32 x/P`.
* `flight_time_chsh` : **the flight time that keeps `S` within `ε` of the model.**
* `steady_of_place` : a wave that starts within the distance `X` from the origin has `lam = X/T`.
* `Steady.cut` : the same for a wave that is cut off at the edge of the selection.
* `waveSum_gaussian`, `waveSum_gaussian_profile` : **a Gaussian beam is a sum of plane waves**, with `m = 1 + √6/β` and `n = 6/β²` for the width `β`.
* `LongTail.start_le`, `LongTail.flight_time_chsh` : **the same after a collision** of two atoms with a core and a `1/r⁶` tail.

## Hypotheses

Those of `FlightTime` and `MotionBell`, with one pair per trial and two momentum states for each atom. The distance `g` of the wave of the collision from its final momenta at the time `t` stays in the result. It tends to zero
(`LongTail.tendsto_waveGap`), and `SettledBell` shows how fast. The numbers are far from the best: they are products of worst cases.

## A. `S` from four counts that are nearly right

### `PhyslibColdAtoms.Scattering.abs_corr_div_sub_le`

A correlation from counts that are off by at most `x`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_div_sub_le {N N₀ : Fin 2 → Fin 2 → ℝ} {x P : ℝ}
  (h : ∀ (i j : Fin 2), |N i j - N₀ i j| ≤ x) (hN : ∀ (i j : Fin 2), 0 ≤ N i j) (hP : 0 < P)
  (tot : N₀ 0 0 + N₀ 0 1 + N₀ 1 0 + N₀ 1 1 = P) :
  |PhyslibQuantumMechanics.Bell.corr N / (N 0 0 + N 0 1 + N 1 0 + N 1 1) -
        PhyslibQuantumMechanics.Bell.corr N₀ / (N₀ 0 0 + N₀ 0 1 + N₀ 1 0 + N₀ 1 1)| ≤
    8 * x / P
```

Hypotheses:

- `h : ∀ (i j : Fin 2), |N i j - N₀ i j| ≤ x`
- `hN : ∀ (i j : Fin 2), 0 ≤ N i j`
- `hP : 0 < P`
- `tot : N₀ 0 0 + N₀ 0 1 + N₀ 1 0 + N₀ 1 1 = P`

### `PhyslibColdAtoms.Scattering.abs_countCHSH_sub_le_of_counts`

**`S` from counts that are off by at most `x`**, for `P` selected pairs per trial.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countCHSH_sub_le_of_counts {N N₀ : ℝ → ℝ → Fin 2 → Fin 2 → ℝ}
  {x P : ℝ} (h : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), |N φ₁ φ₂ i j - N₀ φ₁ φ₂ i j| ≤ x)
  (hN : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ N φ₁ φ₂ i j) (hP : 0 < P)
  (tot : ∀ (φ₁ φ₂ : ℝ), N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 = P)
  (a₀ a₁ b₀ b₁ : ℝ) :
  |PhyslibColdAtoms.Scattering.countCHSH N a₀ a₁ b₀ b₁ -
        PhyslibColdAtoms.Scattering.countCHSH N₀ a₀ a₁ b₀ b₁| ≤
    32 * x / P
```

Hypotheses:

- `h : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), |N φ₁ φ₂ i j - N₀ φ₁ φ₂ i j| ≤ x`
- `hN : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ N φ₁ φ₂ i j`
- `hP : 0 < P`
- `tot : ∀ (φ₁ φ₂ : ℝ), N₀ φ₁ φ₂ 0 0 + N₀ φ₁ φ₂ 0 1 + N₀ φ₁ φ₂ 1 0 + N₀ φ₁ φ₂ 1 1 = P`

## B. The flight time

### `PhyslibColdAtoms.Scattering.pairsIn`

The pairs per trial with momenta in `D`.

```lean
def PhyslibColdAtoms.Scattering.pairsIn
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ℝ
```

Definition:

```lean
noncomputable def pairsIn (D : Set (Both Space3 Space3)) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : ℝ :=
  ∫ κ in D, ((‖f (0, 0) κ‖ ^ 2 + ‖f (1, 1) κ‖ ^ 2) + (‖f (0, 1) κ‖ ^ 2 + ‖f (1, 0) κ‖ ^ 2))
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.pathCost`

The error of the paths, times the flight time. `Lam` is how much the wave changes with the momentum.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.pathCost (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (Lam : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pathCost (Lam : ℝ) : ℝ := 16 * F.a * (F.σ + 4 * (F.ρ₁ - F.ρ₀)) * placeRate F.m F.n F.r F.N F.V F.τ F.slope 1 Lam
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.flightCost`

**What a finite flight costs**: `S` loses at most this number over the flight time, for each selected pair per trial. `E` is how many pairs there are near the edge of the selection.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.flightCost (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (Lam E : ℝ) : ℝ
```

Definition:

```lean
noncomputable def flightCost (Lam E : ℝ) : ℝ := 32 * (8 * F.N * F.pathCost Lam + F.overlap 1 Lam E)
```

### `PhyslibColdAtoms.Scattering.countError_le`

The error of the counts falls with the time of flight. `s` is the time `t`, or `√t` for a wave that is cut off at sharp edges.

```lean
theorem PhyslibColdAtoms.Scattering.countError_le {A₁ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (o : F.Ordered)
  {t s lam e d Lam E : ℝ} (hs : 0 < s) (hst : s ≤ t) (N0 : 0 ≤ F.N) (V0 : 0 ≤ F.V) (l0 : 0 ≤ lam)
  (d0 : 0 ≤ d) (hl : lam ≤ Lam / s) (he : e ≤ E / s) (hd : 3 * d ≤ F.N)
  (long : F.pathCost Lam ≤ F.N * s) :
  F.countError t lam e d ≤ 8 * F.N * d + F.flightCost Lam E / 32 / s
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `o : F.Ordered`
- `hs : 0 < s`
- `hst : s ≤ t`
- `N0 : 0 ≤ F.N`
- `V0 : 0 ≤ F.V`
- `l0 : 0 ≤ lam`
- `d0 : 0 ≤ d`
- `hl : lam ≤ Lam / s`
- `he : e ≤ E / s`
- `hd : 3 * d ≤ F.N`
- `long : F.pathCost Lam ≤ F.N * s`

### `PhyslibColdAtoms.Scattering.abs_flight_chsh_sub_le`

**How far `S` is from the one of the model** after a flight of the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_flight_chsh_sub_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂)
  (o : F.Ordered) {t lam e d : ℝ} (ht : 0 < t) (hτ : F.τ ≤ t)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : F.Wave A₁ A₂ D t lam e f) (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn D f)
  {y z :
    ℝ →
      ℝ →
        ℝ →
          Fin 2 × Fin 2 →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (φ₁ φ₂ : ℝ),
      PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂))
  (start :
    ∀ (φ₁ φ₂ : ℝ),
      PhyslibColdAtoms.Scattering.sizeOf₂
          (y φ₁ φ₂ 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)) ≤
        d)
  (a₀ a₁ b₀ b₁' : ℝ) :
  |PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn D (z φ₁ φ₂ F.ρ₁ (i, j))) a₀ a₁ b₀
          b₁' -
        PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3) in
              D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
          a₀ a₁ b₀ b₁'| ≤
    32 * F.countError t lam e d / PhyslibColdAtoms.Scattering.pairsIn D f
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `ht : 0 < t`
- `hτ : F.τ ≤ t`
- `mD : MeasurableSet D`
- `hf : F.Wave A₁ A₂ D t lam e f`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn D f`
- `h : ∀ (φ₁ φ₂ : ℝ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)`
- `start : ∀ (φ₁ φ₂ : ℝ), PhyslibColdAtoms.Scattering.sizeOf₂ (y φ₁ φ₂ 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`

### `PhyslibColdAtoms.Scattering.flight_time_chsh`

**The flight time that keeps `S`.** Any flight of at least `flightCost/(P ε)`, with `P` selected pairs per trial, has an `S` within `ε` of the one of the model, up to the part `d` by which the
collision hasn't settled yet when the mirror pulses begin. The bounds `lam ≤ Lam/s` and `e ≤ E/s` are hypotheses. `s` is the flight time `t` for a wave that satisfies them with `t`, and `√t` for
one that is cut off at an edge near which there are at most `O(1/t)` of the pairs.

```lean
theorem PhyslibColdAtoms.Scattering.flight_time_chsh {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂)
  (o : F.Ordered) {t s lam e d Lam E ε : ℝ} (hs : 0 < s) (hst : s ≤ t) (hτ : F.τ ≤ t)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : F.Wave A₁ A₂ D t lam e f) (hl : lam ≤ Lam / s) (he : e ≤ E / s)
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn D f) (hε : 0 < ε) (hd : 3 * d ≤ F.N)
  (long : F.pathCost Lam ≤ F.N * s)
  (time : F.flightCost Lam E / (PhyslibColdAtoms.Scattering.pairsIn D f * ε) ≤ s)
  {y z :
    ℝ →
      ℝ →
        ℝ →
          Fin 2 × Fin 2 →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (φ₁ φ₂ : ℝ),
      PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂))
  (start :
    ∀ (φ₁ φ₂ : ℝ),
      PhyslibColdAtoms.Scattering.sizeOf₂
          (y φ₁ φ₂ 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)) ≤
        d)
  (a₀ a₁ b₀ b₁' : ℝ) :
  |PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn D (z φ₁ φ₂ F.ρ₁ (i, j))) a₀ a₁ b₀
          b₁' -
        PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3) in
              D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
          a₀ a₁ b₀ b₁'| ≤
    ε + 256 * F.N * d / PhyslibColdAtoms.Scattering.pairsIn D f
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `hs : 0 < s`
- `hst : s ≤ t`
- `hτ : F.τ ≤ t`
- `mD : MeasurableSet D`
- `hf : F.Wave A₁ A₂ D t lam e f`
- `hl : lam ≤ Lam / s`
- `he : e ≤ E / s`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn D f`
- `hε : 0 < ε`
- `hd : 3 * d ≤ F.N`
- `long : F.pathCost Lam ≤ F.N * s`
- `time : F.flightCost Lam E / (PhyslibColdAtoms.Scattering.pairsIn D f * ε) ≤ s`
- `h : ∀ (φ₁ φ₂ : ℝ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)`
- `start : ∀ (φ₁ φ₂ : ℝ), PhyslibColdAtoms.Scattering.sizeOf₂ (y φ₁ φ₂ 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`

## C. When a wave is steady

### `PhyslibColdAtoms.Scattering.steady_of_place`

**A wave that starts near the origin is steady.** Without the free flight the atoms would be at the places `x = 2πy`, with `X²` their mean square distance from the origin, times the number of pairs.
Then `lam = X/T`: the place at the time `T` is `vT` up to where the atom came from.

```lean
theorem PhyslibColdAtoms.Scattering.steady_of_place.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {T X : ℝ}
  (hT : 0 < T) {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h :
    PhyslibColdAtoms.Scattering.Spread (fun y => (2 * Real.pi) • y) X
      (PhyslibColdAtoms.Scattering.inSpace f)) :
  PhyslibColdAtoms.Scattering.Steady T (X / T) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hT : 0 < T`
- `h : PhyslibColdAtoms.Scattering.Spread (fun y => (2 * Real.pi) • y) X (PhyslibColdAtoms.Scattering.inSpace f)`

### `PhyslibColdAtoms.Scattering.Steady.cut`

**A wave that is cut off at the edge of the selection** is still steady, but only as the root of the number of pairs near the edge.

```lean
theorem PhyslibColdAtoms.Scattering.Steady.cut.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {T lam e : ℝ}
  {D : Set S} (mD : MeasurableSet D) {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Steady T lam f) (he : PhyslibColdAtoms.Scattering.Edge D T e f) :
  PhyslibColdAtoms.Scattering.Steady T (lam + √e)
    ((PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.chosen D)) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `h : PhyslibColdAtoms.Scattering.Steady T lam f`
- `he : PhyslibColdAtoms.Scattering.Edge D T e f`

### `PhyslibColdAtoms.Scattering.edge_univ`

Without a selection there is no edge.

```lean
theorem PhyslibColdAtoms.Scattering.edge_univ.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (T : ℝ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : PhyslibColdAtoms.Scattering.Edge Set.univ T 0 f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.WaveSum.mono`

```lean
theorem PhyslibColdAtoms.Scattering.WaveSum.mono.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {g : S → ℂ} {m n m' n' : ℝ}
  (h : PhyslibColdAtoms.Scattering.WaveSum g m n) (hm : m ≤ m') (hn : n ≤ n') :
  PhyslibColdAtoms.Scattering.WaveSum g m' n'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.WaveSum g m n`
- `hm : m ≤ m'`
- `hn : n ≤ n'`

## D. A Gaussian beam

### `PhyslibColdAtoms.Scattering.integral_sq_gaussian`

The mean square of a Gaussian in three dimensions.

```lean
theorem PhyslibColdAtoms.Scattering.integral_sq_gaussian {b : ℝ} (hb : 0 < b) :
  MeasureTheory.Integrable (fun Q => ‖Q‖ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2))) MeasureTheory.volume ∧
    ∫ (Q : PhyslibColdAtoms.Scattering.Space3), ‖Q‖ ^ 2 * Real.exp (-(b * ‖Q‖ ^ 2)) =
      3 / (2 * b) * ∫ (Q : PhyslibColdAtoms.Scattering.Space3), Real.exp (-(b * ‖Q‖ ^ 2))
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibColdAtoms.Scattering.waveSum_gaussian`

**A Gaussian beam as a sum of plane waves.** The wider it is, the smaller are the numbers.

```lean
theorem PhyslibColdAtoms.Scattering.waveSum_gaussian (v₀ : PhyslibColdAtoms.Scattering.Space3) {β : ℝ}
  (hβ : 0 < β) :
  PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(Real.exp (-(‖v - v₀‖ ^ 2 / β ^ 2)))) (1 + √6 / β)
    (6 / β ^ 2)
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibColdAtoms.Scattering.waveSum_gaussian_profile`

The profile of a Gaussian beam of the width `b` in the momentum, for an atom with `ħ/2m = c`.

```lean
theorem PhyslibColdAtoms.Scattering.waveSum_gaussian_profile (κ₀ : PhyslibColdAtoms.Scattering.Space3)
  {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
  PhyslibColdAtoms.Scattering.WaveSum
    (fun v => ↑((PhyslibColdAtoms.Scattering.BeamProfile.gaussian κ₀ b).strength ((2 * c)⁻¹ • v)))
    (1 + √6 / (2 * c * b)) (6 / (2 * c * b) ^ 2)
```

Hypotheses:

- `hb : 0 < b`
- `hc : 0 < c`

## E. After a collision

### `PhyslibColdAtoms.Scattering.LongTail.start_le`

**How far a pair is from its final momenta when the pulses begin**: twice what is left of the settling of the whole wave.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.start_le {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ)
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)) {t g : ℝ} (g0 : 0 ≤ g)
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ)
  (gap :
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤
      ENNReal.ofReal (g ^ 2))
  {y₀ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (start :
    ∀ (i : Fin 2 × Fin 2),
      ↑↑(y₀ i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (y₀ - fun i =>
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t *
                  (PhyslibColdAtoms.Scattering.pairMirror (B.flying₁ M P₀ p p' T₁)
                        (B.flying₂ M P₀ p p' T₂)).energy
                    i κ)))
          (MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯)) ≤
    2 * g
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `g0 : 0 ≤ g`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ`
- `gap : ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤ ENNReal.ofReal (g ^ 2)`
- `start : ∀ (i : Fin 2 × Fin 2), ↑↑(y₀ i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ`

### `PhyslibColdAtoms.Scattering.LongTail.flight_time_chsh`

**How long the flights must be after a collision.** The pair collides, flies for the time `t`, and then goes through its laser beams. `S` from the numbers of pairs is within
`ε + 512 N g/P` of the `S` of the model for the final momenta of the collision, for every flight with `s ≥ flightCost/(P ε)`. Here `g` is how far the wave of the collision still is from its
final momenta at the time `t`, `P` is the number of selected pairs per trial, and `s` is `t` or `√t`, for which `lam ≤ Lam/s` and `e ≤ C/s` have to hold.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flight_time_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ) (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂))
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯)
  {t s lam e Lam C ε g : ℝ} (hs : 0 < s) (hst : s ≤ t) (hτ : K.τ ≤ t)
  {Q :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mQ : MeasurableSet Q)
  (wave : K.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Q t lam e f) (hl : lam ≤ Lam / s)
  (he : e ≤ C / s) (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn Q f) (hε : 0 < ε)
  (long : K.pathCost Lam ≤ K.N * s)
  (time : K.flightCost Lam C / (PhyslibColdAtoms.Scattering.pairsIn Q f * ε) ≤ s) (g0 : 0 ≤ g)
  (hg : 6 * g ≤ K.N)
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ :
    PhyslibColdAtoms.Scattering.IsWaveOfPair M t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ)
  (gap :
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
        ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤
      ENNReal.ofReal (g ^ 2))
  {y z :
    ℝ →
      ℝ →
        ℝ →
          Fin 2 × Fin 2 →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))}
  (fly :
    ∀ (φ₁ φ₂ : ℝ),
      PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) t K.σ
        K.ρ₀ K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂))
  (start :
    ∀ (φ₁ φ₂ : ℝ) (i : Fin 2 × Fin 2),
      ↑↑(y φ₁ φ₂ 0 i) =ᵐ[MeasureTheory.volume] fun κ =>
        PhyslibQuantumMechanics.Bragg.ph
            (t *
              (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
          PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ)
  (a₀ a₁ b₀ b₁' : ℝ) :
  |PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn Q (z φ₁ φ₂ K.ρ₁ (i, j))) a₀ a₁ b₀
          b₁' -
        PhyslibColdAtoms.Scattering.countCHSH
          (fun φ₁ φ₂ i j =>
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3) in
              Q,
              PhyslibColdAtoms.Scattering.modelCount (B.flying₁ M P₀ p p' T₁)
                (B.flying₂ M P₀ p p' T₂) φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
          a₀ a₁ b₀ b₁'| ≤
    ε + 512 * K.N * g / PhyslibColdAtoms.Scattering.pairsIn Q f
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `o : K.Ordered`
- `b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)`
- `b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯`
- `hs : 0 < s`
- `hst : s ≤ t`
- `hτ : K.τ ≤ t`
- `mQ : MeasurableSet Q`
- `wave : K.Wave (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) Q t lam e f`
- `hl : lam ≤ Lam / s`
- `he : e ≤ C / s`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn Q f`
- `hε : 0 < ε`
- `long : K.pathCost Lam ≤ K.N * s`
- `time : K.flightCost Lam C / (PhyslibColdAtoms.Scattering.pairsIn Q f * ε) ≤ s`
- `g0 : 0 ≤ g`
- `hg : 6 * g ≤ K.N`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ`
- `gap : ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), ‖PhyslibColdAtoms.Scattering.LongTail.waveGap M t Φ G (M.split y).1 (M.split y).2‖ₑ ^ 2 ≤ ENNReal.ofReal (g ^ 2)`
- `fly : ∀ (φ₁ φ₂ : ℝ), PhyslibColdAtoms.Scattering.PairFlight (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (y φ₁ φ₂) (z φ₁ φ₂)`
- `start : ∀ (φ₁ φ₂ : ℝ) (i : Fin 2 × Fin 2), ↑↑(y φ₁ φ₂ 0 i) =ᵐ[MeasureTheory.volume] fun κ => PhyslibQuantumMechanics.Bragg.ph (t * (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 + ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) * PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ`
