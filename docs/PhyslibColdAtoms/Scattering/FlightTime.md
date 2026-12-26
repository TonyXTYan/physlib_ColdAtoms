# The counts of a pair after a flight of a given time

Module `PhyslibColdAtoms.Scattering.FlightTime`, source [`PhyslibColdAtoms/Scattering/FlightTime.lean`](../../../PhyslibColdAtoms/Scattering/FlightTime.lean).

## Overview

`AtomPlaces` proves that the counts of a pair after its mirror pulses and its splitting pulses settle to those of the model for long flights. This file bounds the error for a flight of a given time `t`. It has three parts:

* `d` : how far the wave of the pair still is from its final momenta when the mirror pulses begin,
* `offPath` : each path sees the beams at its own place only up to an error that falls with `t`,
* `overlap` : the paths that end at different places still interfere a little.

## Key results

* `Edge D T e f` : at most the part `e (1 + |η|)` of the atoms gets into the selection `D` or out of it when the momentum changes by `η/T`.
* `norm_overlap_le` : **what is left of the interference of two parts** that fly apart with the velocity `w`.
* `abs_countIn_parts_le` : parts at different places are counted one by one, up to this interference.
* `PairFlight.offPath_le` : a pair after both pulses, against the sum over its sixteen paths.
* `PairFlight.abs_count_sub_le` : **each count is within `countError` of the model.**

## Hypotheses

Those of `AtomPlaces`, beams that are sums of plane waves (`FlightNumbers.Bound`), a wave of the pair that is steady and has a mean square velocity, and few pairs near the edge of the selection (`FlightNumbers.Wave`). `d` is a
number here and not worked out.

## A. How fast parts at different places stop interfering

### `PhyslibColdAtoms.Scattering.chosen`

The selected momenta as a function.

```lean
def PhyslibColdAtoms.Scattering.chosen.{u_1} {S : Type u_1} (D : Set S) : S → ℂ
```

Definition:

```lean
noncomputable def chosen (D : Set S) : S → ℂ := D.indicator fun _ => 1
```

### `PhyslibColdAtoms.Scattering.Edge`

**How many atoms are near the edge of the selected momenta** `D`: those that a change of the momentum by `η/T` takes into `D` or out of it are at most `e` times `1 + |η|`.

```lean
def PhyslibColdAtoms.Scattering.Edge.{u_1} {S : Type u_1} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (D : Set S) (T e : ℝ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : Prop
```

Definition:

```lean
def Edge (D : Set S) (T e : ℝ) (f : Packet S) : Prop := ∀ η : S, ∫ κ, ‖chosen D (κ + T⁻¹ • η) - chosen D κ‖ * ‖f κ‖ ^ 2 ≤ e * (1 + ‖η‖)
```

### `PhyslibColdAtoms.Scattering.norm_chosen_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_chosen_le.{u_1} {S : Type u_1} (D : Set S) (κ : S) :
  ‖PhyslibColdAtoms.Scattering.chosen D κ‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.tame_chosen`

```lean
theorem PhyslibColdAtoms.Scattering.tame_chosen.{u_1} {S : Type u_1} [MeasurableSpace S] {D : Set S}
  (mD : MeasurableSet D) : PhyslibColdAtoms.Scattering.Tame (PhyslibColdAtoms.Scattering.chosen D)
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.integrable_mul_packets`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_mul_packets.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f g : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.Integrable (fun κ => ‖↑↑f κ‖ * ‖↑↑g κ‖) MeasureTheory.volume ∧
    ∫ (κ : S), ‖↑↑f κ‖ * ‖↑↑g κ‖ ≤ ‖f‖ * ‖g‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_overlap_le`

**What is left of the interference of two parts** that fly apart with the velocity `w`, among the atoms with momenta in `D`, after the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_overlap_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) {w : S} (hw : w ≠ 0) (e : ℝ) {t : ℝ} (ht : 0 < t)
  {H H' : ↥(PhyslibColdAtoms.Scattering.Packet S)} {l l' d d' : ℝ}
  (hH : PhyslibColdAtoms.Scattering.Steady t l H) (hH' : PhyslibColdAtoms.Scattering.Steady t l' H')
  (dH : PhyslibColdAtoms.Scattering.Edge D t d H)
  (dH' : PhyslibColdAtoms.Scattering.Edge D t d' H') :
  ‖∫ (κ : S),
        PhyslibQuantumMechanics.Bragg.ph (t * (inner ℝ κ w + e)) *
          (PhyslibColdAtoms.Scattering.chosen D κ * ((starRingEnd ℂ) (↑↑H κ) * ↑↑H' κ))‖ ≤
    1 / 2 * ((l * ‖H'‖ + l' * ‖H‖ + (d + d') / 2) * (1 + Real.pi / ‖w‖))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `hw : w ≠ 0`
- `ht : 0 < t`
- `hH : PhyslibColdAtoms.Scattering.Steady t l H`
- `hH' : PhyslibColdAtoms.Scattering.Steady t l' H'`
- `dH : PhyslibColdAtoms.Scattering.Edge D t d H`
- `dH' : PhyslibColdAtoms.Scattering.Edge D t d' H'`

### `PhyslibColdAtoms.Scattering.abs_countIn_parts_le`

**Parts at different places are counted one by one**, up to an interference that falls with the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countIn_parts_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {Λ : Type u_2}
  [Fintype Λ] {θ : Λ → S → ℝ} (mθ : ∀ (l : Λ), Measurable (θ l)) {w₀ : ℝ} (h0 : 0 < w₀)
  (h : ∀ (l l' : Λ), l ≠ l' → ∃ w, w₀ ≤ ‖w‖ ∧ ∃ e, ∀ (κ : S), θ l κ - θ l' κ = inner ℝ κ w + e)
  {H : Λ → ↥(PhyslibColdAtoms.Scattering.Packet S)} {D : Set S} (mD : MeasurableSet D) {t : ℝ}
  (ht : 0 < t) {c d N : Λ → ℝ} (hc : ∀ (l : Λ), PhyslibColdAtoms.Scattering.Steady t (c l) (H l))
  (hd : ∀ (l : Λ), PhyslibColdAtoms.Scattering.Edge D t (d l) (H l)) (hN : ∀ (l : Λ), ‖H l‖ ≤ N l) :
  |PhyslibColdAtoms.Scattering.countIn D
          (∑ l,
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(t * θ l κ)))
              (H l)) -
        ∑ l, PhyslibColdAtoms.Scattering.countIn D (H l)| ≤
    ((∑ l, c l) * ∑ l, N l + (↑(Fintype.card Λ) * ∑ l, d l) / 2) * (1 + Real.pi / w₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : ∀ (l : Λ), Measurable (θ l)`
- `h0 : 0 < w₀`
- `h : ∀ (l l' : Λ), l ≠ l' → ∃ w, w₀ ≤ ‖w‖ ∧ ∃ e, ∀ (κ : S), θ l κ - θ l' κ = inner ℝ κ w + e`
- `mD : MeasurableSet D`
- `ht : 0 < t`
- `hc : ∀ (l : Λ), PhyslibColdAtoms.Scattering.Steady t (c l) (H l)`
- `hd : ∀ (l : Λ), PhyslibColdAtoms.Scattering.Edge D t (d l) (H l)`
- `hN : ∀ (l : Λ), ‖H l‖ ≤ N l`

### Sums of parts

### `PhyslibColdAtoms.Scattering.Steady.sum`

```lean
theorem PhyslibColdAtoms.Scattering.Steady.sum.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {γ : Type u_2}
  {T c : ℝ} {X : γ → ↥(PhyslibColdAtoms.Scattering.Packet S)} (s : Finset γ)
  (h : ∀ i ∈ s, PhyslibColdAtoms.Scattering.Steady T c (X i)) :
  PhyslibColdAtoms.Scattering.Steady T (↑s.card * c) (∑ i ∈ s, X i)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : ∀ i ∈ s, PhyslibColdAtoms.Scattering.Steady T c (X i)`

### `PhyslibColdAtoms.Scattering.integrable_edge`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_edge.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) (a : S) (q : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.Integrable
    (fun κ =>
      ‖PhyslibColdAtoms.Scattering.chosen D (κ + a) - PhyslibColdAtoms.Scattering.chosen D κ‖ *
        ‖↑↑q κ‖ ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.Edge.mono`

A smaller packet has fewer atoms near the edge.

```lean
theorem PhyslibColdAtoms.Scattering.Edge.mono.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) {T e : ℝ} {f g : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Edge D T e f) (hg : ∀ᵐ (κ : S), ‖↑↑g κ‖ ≤ ‖↑↑f κ‖) :
  PhyslibColdAtoms.Scattering.Edge D T e g
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `h : PhyslibColdAtoms.Scattering.Edge D T e f`
- `hg : ∀ᵐ (κ : S), ‖↑↑g κ‖ ≤ ‖↑↑f κ‖`

### `PhyslibColdAtoms.Scattering.Edge.sum`

```lean
theorem PhyslibColdAtoms.Scattering.Edge.sum.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {γ : Type u_2}
  {D : Set S} (mD : MeasurableSet D) {T e : ℝ} {X : γ → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (s : Finset γ) (h : ∀ i ∈ s, PhyslibColdAtoms.Scattering.Edge D T e (X i)) :
  PhyslibColdAtoms.Scattering.Edge D T (↑s.card ^ 2 * e) (∑ i ∈ s, X i)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `h : ∀ i ∈ s, PhyslibColdAtoms.Scattering.Edge D T e (X i)`

## B. The counts after a flight of a given time

### `PhyslibColdAtoms.Scattering.FlightNumbers.slope`

The slope of all pulses of a pair in the momentum.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.slope (F : PhyslibColdAtoms.Scattering.FlightNumbers) : ℝ
```

Definition:

```lean
def slope : ℝ := 2 * (F.σ + (F.ρ₁ - F.ρ₀)) * F.steep
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.offPath`

**How far a pair is from the sum over its paths** after the pulses, when it was within `d` of its final momenta at their start. `t` is the time from the collision to the mirror pulses,
and `lam` says how much the wave changes over a momentum `1/t`.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.offPath (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (t lam d : ℝ) : ℝ
```

Definition:

```lean
noncomputable def offPath (t lam d : ℝ) : ℝ := d + 16 * F.a * (F.σ + 4 * (F.ρ₁ - F.ρ₀)) * placeRate F.m F.n F.r F.N F.V F.τ F.slope t lam
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.overlap`

**How much the missed parts still interfere**, when `e` of the pairs are within a momentum of `1/t` of the edge of the selection.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.overlap (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (t lam e : ℝ) : ℝ
```

Definition:

```lean
noncomputable def overlap (t lam e : ℝ) : ℝ := (256 * (lam + F.slope * F.N / t) * F.N + 162 * e) * (1 + Real.pi / F.w)
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.countError`

**How far each count of pairs is from the model.**

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.countError (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (t lam e d : ℝ) : ℝ
```

Definition:

```lean
noncomputable def countError (t lam e d : ℝ) : ℝ := F.offPath t lam d * (4 * F.N + 3 * F.offPath t lam d) + F.overlap t lam e
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.Wave`

**What the numbers say of the wave** `f` of a pair at the time `t`.

```lean
structure PhyslibColdAtoms.Scattering.FlightNumbers.Wave (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (t lam e : ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
structure Wave (A₁ A₂ : FlyingAtom) (D : Set (Both Space3 Space3)) (t lam e : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : Prop where
  size : ∀ i, ‖f i‖ ≤ F.N
  steady : ∀ i, Steady t lam (f i)
  spread : ∀ i k, Spread (pairVelocity A₁ A₂ k) F.V (f i)
  edge : ∀ i, Edge D t e (f i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.regular`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.regular {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b : F.Bound A) (φ : ℝ) :
  A.mirrorLaser.Regular F.a F.m ∧ (A.splitLaser φ).Regular F.a F.m
```

Hypotheses:

- `b : F.Bound A`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Bound.signs`

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Bound.signs {A₁ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (o : F.Ordered) :
  0 ≤ F.a ∧ 0 ≤ F.m ∧ 0 ≤ F.n ∧ 0 ≤ F.r ∧ 0 ≤ F.σ ∧ 0 ≤ F.steep ∧ 0 ≤ F.slope
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `o : F.Ordered`

### `PhyslibColdAtoms.Scattering.PairFlight.offPath_le`

**A pair after both pulses**, against the sum over its paths.

```lean
theorem PhyslibColdAtoms.Scattering.PairFlight.offPath_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂)
  (o : F.Ordered) {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : F.τ ≤ t)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : F.Wave A₁ A₂ D t lam e f)
  {y z :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z)
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (z F.ρ₁ - fun i =>
        ∑ c,
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t *
                    ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                      (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))))
            (PhyslibColdAtoms.Scattering.pathPart
              (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j F.σ)
              (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c)) ≤
    F.offPath t lam d
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `ht : 0 < t`
- `hτ : F.τ ≤ t`
- `hf : F.Wave A₁ A₂ D t lam e f`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (y 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Wave.path`

One path of a pair is as steady as the wave, but for the slopes of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Wave.path {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂)
  (o : F.Ordered) {t lam e : ℝ} (ht : 0 < t)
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
  (hf : F.Wave A₁ A₂ D t lam e f) (φ₁ φ₂ : ℝ) (i : Fin 2 × Fin 2)
  (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) :
  ‖PhyslibColdAtoms.Scattering.pathPart
          (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j F.σ)
          (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c‖ ≤
      F.N ∧
    PhyslibColdAtoms.Scattering.Steady t (lam + F.slope * F.N / t)
        (PhyslibColdAtoms.Scattering.pathPart
          (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j F.σ)
          (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c) ∧
      PhyslibColdAtoms.Scattering.Edge D t e
        (PhyslibColdAtoms.Scattering.pathPart
          (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j F.σ)
          (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f i c)
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `ht : 0 < t`
- `mD : MeasurableSet D`
- `hf : F.Wave A₁ A₂ D t lam e f`

### `PhyslibColdAtoms.Scattering.card_places`

How many of the sixteen paths of a pair end at each of the nine places.

```lean
theorem PhyslibColdAtoms.Scattering.card_places :
  ∑ l, ↑{c | PhyslibColdAtoms.Scattering.pairMeet c = l}.card = 16 ∧
    ∑ l, ↑{c | PhyslibColdAtoms.Scattering.pairMeet c = l}.card ^ 2 = 36
```

### `PhyslibColdAtoms.Scattering.PairFlight.norm_end_le`

The pulses don't make atoms.

```lean
theorem PhyslibColdAtoms.Scattering.PairFlight.norm_end_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : F.Bound A₁) (b₂ : F.Bound A₂)
  (o : F.Ordered) {t d φ₁ φ₂ : ℝ} (N0 : 0 ≤ F.N)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : ∀ (i : Fin 2 × Fin 2), ‖f i‖ ≤ F.N)
  {y z :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z)
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  (i : Fin 2 × Fin 2) : ‖z F.ρ₁ i‖ ≤ 2 * F.N + d
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `N0 : 0 ≤ F.N`
- `hf : ∀ (i : Fin 2 × Fin 2), ‖f i‖ ≤ F.N`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (y 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Wave.abs_overlap_le`

**The sixteen paths of a pair, counted place by place.**

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Wave.abs_overlap_le
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {F : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : F.Bound A₁) (b₂ : F.Bound A₂) (o : F.Ordered) {t lam e : ℝ} (ht : 0 < t)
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
  (hf : F.Wave A₁ A₂ D t lam e f) (φ₁ φ₂ : ℝ) (i j : Fin 2) (θ : ℝ) :
  |PhyslibColdAtoms.Scattering.countIn D
          (∑ l,
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t * PhyslibColdAtoms.Scattering.placePhase A₁ A₂ l κ)))
              (∑ c with PhyslibColdAtoms.Scattering.pairMeet c = l,
                PhyslibColdAtoms.Scattering.pathPart
                  (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j F.σ)
                  (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c F.ρ₁) f (i, j)
                  c)) -
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) θ i j κ| ≤
    F.overlap t lam e
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `ht : 0 < t`
- `mD : MeasurableSet D`
- `hf : F.Wave A₁ A₂ D t lam e f`

### `PhyslibColdAtoms.Scattering.PairFlight.abs_count_sub_le`

**How far the counts are from those of the model** after a flight of the time `t`. `d` is how far the wave is from its final momenta when the mirror pulses begin.

```lean
theorem PhyslibColdAtoms.Scattering.PairFlight.abs_count_sub_le
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {F : PhyslibColdAtoms.Scattering.FlightNumbers}
  (b₁ : F.Bound A₁) (b₂ : F.Bound A₂) (o : F.Ordered) {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t)
  (hτ : F.τ ≤ t)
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
  (hf : F.Wave A₁ A₂ D t lam e f)
  {y z :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z)
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  (i j : Fin 2) (θ : ℝ) :
  |PhyslibColdAtoms.Scattering.countIn D (z F.ρ₁ (i, j)) -
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3) in
          D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) θ i j κ| ≤
    F.countError t lam e d
```

Hypotheses:

- `b₁ : F.Bound A₁`
- `b₂ : F.Bound A₂`
- `o : F.Ordered`
- `ht : 0 < t`
- `hτ : F.τ ≤ t`
- `mD : MeasurableSet D`
- `hf : F.Wave A₁ A₂ D t lam e f`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t F.σ F.ρ₀ F.ρ₁ φ₁ φ₂ y z`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (y 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
