# One atom joins or leaves a mode of a classical field

Module `PhyslibColdAtoms.ClassicalField.AtomExchange`, source [`PhyslibColdAtoms/ClassicalField/AtomExchange.lean`](../../../PhyslibColdAtoms/ClassicalField/AtomExchange.lean).

## Overview

A classical field `C` describes the strongly occupied modes of a Bose gas: `‖C‖²` is its number of
atoms. Take one normalised mode `χ`, with the amplitude `c = ⟪χ, C⟫` and the content `X = |c|²`.
When an atom joins the mode from outside, or leaves it, the content jumps to `Y = X + 1` or
`Y = X - 1`. The jump fixes the size of the new amplitude but not its phase. If the phase stayed as
it is, the amplitude would on average not follow linear gain and loss, `dc/dt = (G - L)/2 · c`, so
the phase has to turn by some angle `θ`, to either side with equal chance. This file finds the
angle.

## Key results

* `norm_sq_exchange`, `norm_sq_gain`, `norm_sq_loss` : the event changes the number of atoms by
  exactly `Y - X`, so by one atom, whatever the angle.
* `exchange_reverse` : the reverse event, with the opposite turn, restores the field exactly.
* `meanChange_eq_iff` : the average amplitude changes by the fraction `(Y - X)/(X + Y)` for one
  angle in `[0, π/2]` and no other, `sin θ = |Y - X|/(X + Y)`. For one atom this is `1/(X + Y)`.
* `meanDrift_exchangeAngle`, `meanDrift_eq_iff` : with gains at the rate `G(X + 1/2)` and losses at
  `L(X - 1/2)` this angle, and only this one, gives the linear rate `(G - L)/2` at every `X > 1`,
  for all constants `G` and `L`.
* `gain_of_reversible`, `gain_of_reversible_ne` : below one atom no loss is possible, and no angle
  that is right above one atom and the same for an event and its reverse gives `(G - L)/2` there.
* `gain_sq_exchangeAngle`, `loss_sq_exchangeAngle` : the average of `c²` is still off by terms of
  order `1/X²`.

## What is assumed

That a transfer of atoms may be described by such jumps of a classical field, with these rates and
with constant `G` and `L`, is a hypothesis. The rates are the usual `G(n + 1)` and `L n` of a Bose
mode with `n = X - 1/2`, where the half atom is the one of symmetric operator ordering. "Average"
and "rate of the average" are the finite sums written in the definitions `meanChange` and
`meanDrift`: the random process itself is not constructed here.

## The amplitude in one event

### `PhyslibColdAtoms.AtomExchange.exchangeFactor`

The factor by which the amplitude is multiplied when the content of the mode goes from `X` to
`Y` and the phase turns by `θ`: size `√(Y/X)`, angle `θ`.

```lean
def PhyslibColdAtoms.AtomExchange.exchangeFactor (X Y θ : ℝ) : ℂ
```

Definition:

```lean
noncomputable def exchangeFactor (X Y θ : ℝ) : ℂ := (√(Y / X) : ℝ) * Complex.exp (θ * Complex.I)
```

### `PhyslibColdAtoms.AtomExchange.norm_sq_exchangeFactor`

```lean
theorem PhyslibColdAtoms.AtomExchange.norm_sq_exchangeFactor {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (θ : ℝ) :
  ‖PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ‖ ^ 2 = Y / X
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.AtomExchange.exchangeFactor_reverse`

An event followed by its reverse, with the opposite turn, gives the old amplitude back.

```lean
theorem PhyslibColdAtoms.AtomExchange.exchangeFactor_reverse {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (θ : ℝ) :
  PhyslibColdAtoms.AtomExchange.exchangeFactor Y X (-θ) *
      PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ =
    1
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 < Y`

### `PhyslibColdAtoms.AtomExchange.meanChange`

Relative change of the amplitude in one event, averaged over the turns `θ` and `-θ`.

```lean
def PhyslibColdAtoms.AtomExchange.meanChange (X Y θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def meanChange (X Y θ : ℝ) : ℝ := √(Y / X) * cos θ - 1
```

### `PhyslibColdAtoms.AtomExchange.average_exchangeFactor`

`meanChange` is the average over the two turns.

```lean
theorem PhyslibColdAtoms.AtomExchange.average_exchangeFactor (X Y θ : ℝ) :
  (PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ +
          PhyslibColdAtoms.AtomExchange.exchangeFactor X Y (-θ)) /
        2 -
      1 =
    ↑(PhyslibColdAtoms.AtomExchange.meanChange X Y θ)
```

### `PhyslibColdAtoms.AtomExchange.meanChange_zero`

An event that empties the mode takes the whole amplitude away, whatever the angle.

```lean
theorem PhyslibColdAtoms.AtomExchange.meanChange_zero (X θ : ℝ) :
  PhyslibColdAtoms.AtomExchange.meanChange X 0 θ = -1
```

### `PhyslibColdAtoms.AtomExchange.meanChange_eq_meanChange_iff`

```lean
theorem PhyslibColdAtoms.AtomExchange.meanChange_eq_meanChange_iff {X Y θ θ' : ℝ} (hX : 0 < X)
  (hY : 0 < Y) :
  PhyslibColdAtoms.AtomExchange.meanChange X Y θ = PhyslibColdAtoms.AtomExchange.meanChange X Y θ' ↔
    Real.cos θ = Real.cos θ'
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 < Y`

### `PhyslibColdAtoms.AtomExchange.meanChange_strictAntiOn`

The larger the turn, the smaller the average amplitude.

```lean
theorem PhyslibColdAtoms.AtomExchange.meanChange_strictAntiOn {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
  StrictAntiOn (PhyslibColdAtoms.AtomExchange.meanChange X Y) (Set.Icc 0 Real.pi)
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 < Y`

## The angle

### `PhyslibColdAtoms.AtomExchange.exchangeAngle`

The angle by which the phase turns: `sin θ = |Y - X|/(X + Y)`, which is `1/(X + Y)` for one
atom.

```lean
def PhyslibColdAtoms.AtomExchange.exchangeAngle (X Y : ℝ) : ℝ
```

Definition:

```lean
noncomputable def exchangeAngle (X Y : ℝ) : ℝ := arcsin (|Y - X| / (X + Y))
```

### `PhyslibColdAtoms.AtomExchange.exchangeAngle_comm`

An event and its reverse have the same angle.

```lean
theorem PhyslibColdAtoms.AtomExchange.exchangeAngle_comm (X Y : ℝ) :
  PhyslibColdAtoms.AtomExchange.exchangeAngle X Y = PhyslibColdAtoms.AtomExchange.exchangeAngle Y X
```

### `PhyslibColdAtoms.AtomExchange.sin_exchangeAngle`

```lean
theorem PhyslibColdAtoms.AtomExchange.sin_exchangeAngle {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
  Real.sin (PhyslibColdAtoms.AtomExchange.exchangeAngle X Y) = |Y - X| / (X + Y)
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.AtomExchange.sin_exchangeAngle_gain`

**One atom more: `sin θ = 1/(X + Y)`.**

```lean
theorem PhyslibColdAtoms.AtomExchange.sin_exchangeAngle_gain {X : ℝ} (hX : 0 < X) :
  Real.sin (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1)) = 1 / (X + (X + 1))
```

Hypotheses:

- `hX : 0 < X`

### `PhyslibColdAtoms.AtomExchange.sin_exchangeAngle_loss`

**One atom less: `sin θ = 1/(X + Y)`.**

```lean
theorem PhyslibColdAtoms.AtomExchange.sin_exchangeAngle_loss {X : ℝ} (hX : 1 ≤ X) :
  Real.sin (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X - 1)) = 1 / (X + (X - 1))
```

Hypotheses:

- `hX : 1 ≤ X`

### `PhyslibColdAtoms.AtomExchange.exchangeAngle_mem`

```lean
theorem PhyslibColdAtoms.AtomExchange.exchangeAngle_mem {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
  PhyslibColdAtoms.AtomExchange.exchangeAngle X Y ∈ Set.Icc 0 (Real.pi / 2)
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.AtomExchange.meanChange_exchangeAngle`

With this angle the average amplitude changes by exactly the fraction `(Y - X)/(X + Y)`.

```lean
theorem PhyslibColdAtoms.AtomExchange.meanChange_exchangeAngle {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) :
  PhyslibColdAtoms.AtomExchange.meanChange X Y (PhyslibColdAtoms.AtomExchange.exchangeAngle X Y) =
    (Y - X) / (X + Y)
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.AtomExchange.meanChange_eq_iff`

**The angle is forced.** Of all turns in `[0, π/2]` only `exchangeAngle` changes the average
amplitude by the fraction `(Y - X)/(X + Y)`. This needs `Y > 0`: if the event empties the mode, the
angle has no effect (`meanChange_zero`).

```lean
theorem PhyslibColdAtoms.AtomExchange.meanChange_eq_iff {X Y θ : ℝ} (hX : 0 < X) (hY : 0 < Y)
  (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) :
  PhyslibColdAtoms.AtomExchange.meanChange X Y θ = (Y - X) / (X + Y) ↔
    θ = PhyslibColdAtoms.AtomExchange.exchangeAngle X Y
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 < Y`
- `hθ : θ ∈ Set.Icc 0 (Real.pi / 2)`

## The damping it gives

### `PhyslibColdAtoms.AtomExchange.meanDrift`

Rate of change of the average amplitude, divided by the amplitude, for a mode with the content
`X ≥ 1`: gains of one atom at the rate `G(X + 1/2)`, losses of one atom at the rate `L(X - 1/2)`,
each with the turn `angle X Y`.

```lean
def PhyslibColdAtoms.AtomExchange.meanDrift (angle : ℝ → ℝ → ℝ) (G L X : ℝ) : ℝ
```

Definition:

```lean
noncomputable def meanDrift (angle : ℝ → ℝ → ℝ) (G L X : ℝ) : ℝ :=
  G * (X + 1 / 2) * meanChange X (X + 1) (angle X (X + 1))
    + L * (X - 1 / 2) * meanChange X (X - 1) (angle X (X - 1))
```

### `PhyslibColdAtoms.AtomExchange.gain_exchangeAngle`

```lean
theorem PhyslibColdAtoms.AtomExchange.gain_exchangeAngle {X : ℝ} (hX : 0 < X) :
  (X + 1 / 2) *
      PhyslibColdAtoms.AtomExchange.meanChange X (X + 1)
        (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1)) =
    1 / 2
```

Hypotheses:

- `hX : 0 < X`

### `PhyslibColdAtoms.AtomExchange.loss_exchangeAngle`

```lean
theorem PhyslibColdAtoms.AtomExchange.loss_exchangeAngle {X : ℝ} (hX : 1 ≤ X) :
  (X - 1 / 2) *
      PhyslibColdAtoms.AtomExchange.meanChange X (X - 1)
        (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X - 1)) =
    -(1 / 2)
```

Hypotheses:

- `hX : 1 ≤ X`

### `PhyslibColdAtoms.AtomExchange.meanDrift_exchangeAngle`

**Linear gain and loss, exactly:** with `sin θ = 1/(X + Y)` the average amplitude changes at the
rate `(G - L)/2` at every content `X ≥ 1`, not only for a strongly filled mode.

```lean
theorem PhyslibColdAtoms.AtomExchange.meanDrift_exchangeAngle (G L : ℝ) {X : ℝ} (hX : 1 ≤ X) :
  PhyslibColdAtoms.AtomExchange.meanDrift PhyslibColdAtoms.AtomExchange.exchangeAngle G L X =
    (G - L) / 2
```

Hypotheses:

- `hX : 1 ≤ X`

### `PhyslibColdAtoms.AtomExchange.meanDrift_eq_iff`

**No other angle does this.** If the turns lie in `[0, π/2]` and the rate is `(G - L)/2` for
all `G, L ≥ 0`, both turns are those of `exchangeAngle`. At `X = 1` the loss empties the mode and
its angle is free, so `X > 1` here.

```lean
theorem PhyslibColdAtoms.AtomExchange.meanDrift_eq_iff {angle : ℝ → ℝ → ℝ} {X : ℝ} (hX : 1 < X)
  (hg : angle X (X + 1) ∈ Set.Icc 0 (Real.pi / 2))
  (hl : angle X (X - 1) ∈ Set.Icc 0 (Real.pi / 2)) :
  (∀ (G L : ℝ), 0 ≤ G → 0 ≤ L → PhyslibColdAtoms.AtomExchange.meanDrift angle G L X = (G - L) / 2) ↔
    angle X (X + 1) = PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1) ∧
      angle X (X - 1) = PhyslibColdAtoms.AtomExchange.exchangeAngle X (X - 1)
```

Hypotheses:

- `hX : 1 < X`
- `hg : angle X (X + 1) ∈ Set.Icc 0 (Real.pi / 2)`
- `hl : angle X (X - 1) ∈ Set.Icc 0 (Real.pi / 2)`

## Below one atom

For `X < 1` no whole atom can leave the mode, so only the gain is left.

### `PhyslibColdAtoms.AtomExchange.gain_only_exchangeAngle`

Below one atom the gain alone acts, and with `exchangeAngle` the average amplitude grows at the
rate `G/2`, where linear gain and loss would want `(G - L)/2`.

```lean
theorem PhyslibColdAtoms.AtomExchange.gain_only_exchangeAngle (G : ℝ) {X : ℝ} (hX : 0 < X) :
  G * (X + 1 / 2) *
      PhyslibColdAtoms.AtomExchange.meanChange X (X + 1)
        (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1)) =
    G / 2
```

Hypotheses:

- `hX : 0 < X`

### `PhyslibColdAtoms.AtomExchange.gain_of_reversible`

**Reversibility fixes the gain below one atom.** Suppose a gain and its reverse have the same
angle, of any size, and the loss from `X + 1` to `X` changes the average amplitude as linear loss
does. Then the gain at `X` acts at the rate `G/2`.

```lean
theorem PhyslibColdAtoms.AtomExchange.gain_of_reversible {angle : ℝ → ℝ → ℝ} {X : ℝ} (hX : 0 < X)
  (hsymm : angle X (X + 1) = angle (X + 1) X)
  (hloss :
    PhyslibColdAtoms.AtomExchange.meanChange (X + 1) X (angle (X + 1) X) =
      (X - (X + 1)) / (X + 1 + X))
  (G : ℝ) :
  G * (X + 1 / 2) * PhyslibColdAtoms.AtomExchange.meanChange X (X + 1) (angle X (X + 1)) = G / 2
```

Hypotheses:

- `hX : 0 < X`
- `hsymm : angle X (X + 1) = angle (X + 1) X`
- `hloss : PhyslibColdAtoms.AtomExchange.meanChange (X + 1) X (angle (X + 1) X) = (X - (X + 1)) / (X + 1 + X)`

### `PhyslibColdAtoms.AtomExchange.gain_of_reversible_ne`

**So no such angle gives linear gain and loss below one atom:** with `L ≠ 0` the rate `G/2` of
the gain, the only event there, is not `(G - L)/2`.

```lean
theorem PhyslibColdAtoms.AtomExchange.gain_of_reversible_ne {angle : ℝ → ℝ → ℝ} {X : ℝ} (hX : 0 < X)
  (hsymm : angle X (X + 1) = angle (X + 1) X)
  (hloss :
    PhyslibColdAtoms.AtomExchange.meanChange (X + 1) X (angle (X + 1) X) =
      (X - (X + 1)) / (X + 1 + X))
  (G : ℝ) {L : ℝ} (hL : L ≠ 0) :
  G * (X + 1 / 2) * PhyslibColdAtoms.AtomExchange.meanChange X (X + 1) (angle X (X + 1)) ≠
    (G - L) / 2
```

Hypotheses:

- `hX : 0 < X`
- `hsymm : angle X (X + 1) = angle (X + 1) X`
- `hloss : PhyslibColdAtoms.AtomExchange.meanChange (X + 1) X (angle (X + 1) X) = (X - (X + 1)) / (X + 1 + X)`
- `hL : L ≠ 0`

### `PhyslibColdAtoms.AtomExchange.exists_gain_angle`

If reversibility is given up, another angle for the gain alone does give `(G - L)/2`, as long as
`L ≤ 2G(X + 1)`. It depends on `L/G`, not only on the contents `X` and `Y`.

```lean
theorem PhyslibColdAtoms.AtomExchange.exists_gain_angle {G L X : ℝ} (hG : 0 < G) (hL : 0 ≤ L) (hX : 0 < X)
  (hLG : L ≤ 2 * G * (X + 1)) :
  ∃ θ ∈ Set.Icc 0 (Real.pi / 2),
    G * (X + 1 / 2) * PhyslibColdAtoms.AtomExchange.meanChange X (X + 1) θ = (G - L) / 2
```

Hypotheses:

- `hG : 0 < G`
- `hL : 0 ≤ L`
- `hX : 0 < X`
- `hLG : L ≤ 2 * G * (X + 1)`

## What the angle does not touch: detailed balance

### `PhyslibColdAtoms.AtomExchange.exchange_balance`

For one mode with constant `G` and `L` the weight `(G/L)^X` makes each gain as frequent as the
loss that undoes it. No angle enters. That this weight is the only stationary one, or that it is
reached, is not claimed.

```lean
theorem PhyslibColdAtoms.AtomExchange.exchange_balance {G L : ℝ} (hG : 0 < G) (hL : 0 < L) (X : ℝ) :
  (G / L) ^ X * (G * (X + 1 / 2)) = (G / L) ^ (X + 1) * (L * (X + 1 - 1 / 2))
```

Hypotheses:

- `hG : 0 < G`
- `hL : 0 < L`

## What one angle cannot do: the square of the amplitude

Under linear gain and loss without noise in the phase the average of `c²` changes at the rate `G -
L`. The angle that is right for `c` misses this by terms of order `1/X²`.

### `PhyslibColdAtoms.AtomExchange.meanChangeSq`

Relative change of the squared amplitude in one event, averaged over the turns `θ` and `-θ`.

```lean
def PhyslibColdAtoms.AtomExchange.meanChangeSq (X Y θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def meanChangeSq (X Y θ : ℝ) : ℝ := Y / X * cos (2 * θ) - 1
```

### `PhyslibColdAtoms.AtomExchange.average_exchangeFactor_sq`

```lean
theorem PhyslibColdAtoms.AtomExchange.average_exchangeFactor_sq {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y)
  (θ : ℝ) :
  (PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ ^ 2 +
          PhyslibColdAtoms.AtomExchange.exchangeFactor X Y (-θ) ^ 2) /
        2 -
      1 =
    ↑(PhyslibColdAtoms.AtomExchange.meanChangeSq X Y θ)
```

Hypotheses:

- `hX : 0 < X`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.AtomExchange.gain_sq_exchangeAngle`

```lean
theorem PhyslibColdAtoms.AtomExchange.gain_sq_exchangeAngle {X : ℝ} (hX : 0 < X) :
  (X + 1 / 2) *
      PhyslibColdAtoms.AtomExchange.meanChangeSq X (X + 1)
        (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1)) =
    1 - 1 / (2 * X * (2 * X + 1))
```

Hypotheses:

- `hX : 0 < X`

### `PhyslibColdAtoms.AtomExchange.loss_sq_exchangeAngle`

```lean
theorem PhyslibColdAtoms.AtomExchange.loss_sq_exchangeAngle {X : ℝ} (hX : 1 ≤ X) :
  (X - 1 / 2) *
      PhyslibColdAtoms.AtomExchange.meanChangeSq X (X - 1)
        (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X - 1)) =
    -1 + 1 / (2 * X * (2 * X - 1))
```

Hypotheses:

- `hX : 1 ≤ X`

## The whole field

`E` is the space of the field, with any number of modes, and `χ` is a normalised mode.

### `PhyslibColdAtoms.AtomExchange.exchange`

The field `C` after its part along the mode `χ` is multiplied by `z`. The rest stays.

```lean
def PhyslibColdAtoms.AtomExchange.exchange.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (χ : E) (z : ℂ) (C : E) : E
```

Definition:

```lean
noncomputable def exchange (χ : E) (z : ℂ) (C : E) : E := C + ((z - 1) * ⟪χ, C⟫_ℂ) • χ
```

### `PhyslibColdAtoms.AtomExchange.inner_exchange`

```lean
theorem PhyslibColdAtoms.AtomExchange.inner_exchange.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) (z : ℂ) (C : E) :
  inner ℂ χ (PhyslibColdAtoms.AtomExchange.exchange χ z C) = z * inner ℂ χ C
```

Hypotheses:

- `hχ : ‖χ‖ = 1`

### `PhyslibColdAtoms.AtomExchange.exchange_sub_inner_smul`

Everything orthogonal to the mode is left alone.

```lean
theorem PhyslibColdAtoms.AtomExchange.exchange_sub_inner_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) (z : ℂ) (C : E) :
  PhyslibColdAtoms.AtomExchange.exchange χ z C -
      inner ℂ χ (PhyslibColdAtoms.AtomExchange.exchange χ z C) • χ =
    C - inner ℂ χ C • χ
```

Hypotheses:

- `hχ : ‖χ‖ = 1`

### `PhyslibColdAtoms.AtomExchange.exchange_exchange`

```lean
theorem PhyslibColdAtoms.AtomExchange.exchange_exchange.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) (w z : ℂ) (C : E) :
  PhyslibColdAtoms.AtomExchange.exchange χ w (PhyslibColdAtoms.AtomExchange.exchange χ z C) =
    PhyslibColdAtoms.AtomExchange.exchange χ (w * z) C
```

Hypotheses:

- `hχ : ‖χ‖ = 1`

### `PhyslibColdAtoms.AtomExchange.norm_sq_exchange`

**The number of atoms in the field changes by exactly `Y - X`,** whatever the angle.

```lean
theorem PhyslibColdAtoms.AtomExchange.norm_sq_exchange.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) {C : E} {X Y : ℝ} (hC : ‖inner ℂ χ C‖ ^ 2 = X)
  (hX : 0 < X) (hY : 0 ≤ Y) (θ : ℝ) :
  ‖PhyslibColdAtoms.AtomExchange.exchange χ (PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ)
          C‖ ^
      2 =
    ‖C‖ ^ 2 + (Y - X)
```

Hypotheses:

- `hχ : ‖χ‖ = 1`
- `hC : ‖inner ℂ χ C‖ ^ 2 = X`
- `hX : 0 < X`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.AtomExchange.norm_sq_gain`

An atom that joins the mode adds exactly one to the number of atoms.

```lean
theorem PhyslibColdAtoms.AtomExchange.norm_sq_gain.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) {C : E} {X : ℝ} (hC : ‖inner ℂ χ C‖ ^ 2 = X)
  (hX : 0 < X) (θ : ℝ) :
  ‖PhyslibColdAtoms.AtomExchange.exchange χ
          (PhyslibColdAtoms.AtomExchange.exchangeFactor X (X + 1) θ) C‖ ^
      2 =
    ‖C‖ ^ 2 + 1
```

Hypotheses:

- `hχ : ‖χ‖ = 1`
- `hC : ‖inner ℂ χ C‖ ^ 2 = X`
- `hX : 0 < X`

### `PhyslibColdAtoms.AtomExchange.norm_sq_loss`

An atom that leaves the mode takes exactly one from the number of atoms. The mode must hold at
least one.

```lean
theorem PhyslibColdAtoms.AtomExchange.norm_sq_loss.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) {C : E} {X : ℝ} (hC : ‖inner ℂ χ C‖ ^ 2 = X)
  (hX : 1 ≤ X) (θ : ℝ) :
  ‖PhyslibColdAtoms.AtomExchange.exchange χ
          (PhyslibColdAtoms.AtomExchange.exchangeFactor X (X - 1) θ) C‖ ^
      2 =
    ‖C‖ ^ 2 - 1
```

Hypotheses:

- `hχ : ‖χ‖ = 1`
- `hC : ‖inner ℂ χ C‖ ^ 2 = X`
- `hX : 1 ≤ X`

### `PhyslibColdAtoms.AtomExchange.exchange_reverse`

**Run backwards, the event is undone exactly:** the reverse event with the opposite turn
restores the whole field. `exchangeAngle_comm` says that both directions have the same angle.

```lean
theorem PhyslibColdAtoms.AtomExchange.exchange_reverse.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {χ : E} (hχ : ‖χ‖ = 1) (C : E) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
  (θ : ℝ) :
  PhyslibColdAtoms.AtomExchange.exchange χ (PhyslibColdAtoms.AtomExchange.exchangeFactor Y X (-θ))
      (PhyslibColdAtoms.AtomExchange.exchange χ (PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ)
        C) =
    C
```

Hypotheses:

- `hχ : ‖χ‖ = 1`
- `hX : 0 < X`
- `hY : 0 < Y`

### `PhyslibColdAtoms.AtomExchange.average_exchange`

Averaged over the two turns, the field changes along the mode only.

```lean
theorem PhyslibColdAtoms.AtomExchange.average_exchange.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (χ C : E) (X Y θ : ℝ) :
  (1 / 2) •
        (PhyslibColdAtoms.AtomExchange.exchange χ
            (PhyslibColdAtoms.AtomExchange.exchangeFactor X Y θ) C +
          PhyslibColdAtoms.AtomExchange.exchange χ
            (PhyslibColdAtoms.AtomExchange.exchangeFactor X Y (-θ)) C) -
      C =
    (↑(PhyslibColdAtoms.AtomExchange.meanChange X Y θ) * inner ℂ χ C) • χ
```

### `PhyslibColdAtoms.AtomExchange.average_exchange_drift`

**Linear gain and loss of the whole field.** The changes of the field in a gain and in a loss,
averaged over the two turns and weighted with their rates, add up to `(G - L)/2` times the part of
the field along the mode.

```lean
theorem PhyslibColdAtoms.AtomExchange.average_exchange_drift.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] (χ C : E) (G L : ℝ) {X : ℝ} (hX : 1 ≤ X) :
  ↑(G * (X + 1 / 2)) •
        ((1 / 2) •
            (PhyslibColdAtoms.AtomExchange.exchange χ
                (PhyslibColdAtoms.AtomExchange.exchangeFactor X (X + 1)
                  (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1)))
                C +
              PhyslibColdAtoms.AtomExchange.exchange χ
                (PhyslibColdAtoms.AtomExchange.exchangeFactor X (X + 1)
                  (-PhyslibColdAtoms.AtomExchange.exchangeAngle X (X + 1)))
                C) -
          C) +
      ↑(L * (X - 1 / 2)) •
        ((1 / 2) •
            (PhyslibColdAtoms.AtomExchange.exchange χ
                (PhyslibColdAtoms.AtomExchange.exchangeFactor X (X - 1)
                  (PhyslibColdAtoms.AtomExchange.exchangeAngle X (X - 1)))
                C +
              PhyslibColdAtoms.AtomExchange.exchange χ
                (PhyslibColdAtoms.AtomExchange.exchangeFactor X (X - 1)
                  (-PhyslibColdAtoms.AtomExchange.exchangeAngle X (X - 1)))
                C) -
          C) =
    ↑((G - L) / 2) • inner ℂ χ C • χ
```

Hypotheses:

- `hX : 1 ≤ X`
