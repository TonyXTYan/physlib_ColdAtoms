# How fast a pulse changes with the momentum

Module `PhyslibColdAtoms.Scattering.PulseSlope`, source [`PhyslibColdAtoms/Scattering/PulseSlope.lean`](../../../PhyslibColdAtoms/Scattering/PulseSlope.lean).

## Overview

`PlaceRate` needs to know how much the matrix of a laser pulse changes from one momentum to the next. Three things change with the momentum: the place of the atom in the beam, the detuning, and the phase that the detuning
collects during the pulse. This file bounds the slope of the matrix for two momentum states and any pulse shape.

## Key results

* `norm_le_of_turn` : how far a push takes a vector that otherwise only turns.
* `Lasers.Turns.sloped` : **the slope of the matrix of a pulse** is at most the duration times the strength times `g + b τ w`, with the slope `g` and the strength `b` of the beam, and the slope `w` of the detuning.
* `pairLasers_rated`, `Sloped.pair` : the same for the two atoms of a pair, each in its own beams.
* `FlightNumbers` : the numbers of a flight that don't depend on how long it takes.
* `FlyingAtom.mirror_sloped`, `FlyingAtom.split_sloped` : the slopes of the mirror pulse and of the splitting pulse.

## Hypotheses

Two momentum states for each atom, and real lasers, so that the push is Hermitian. The beams are sums of plane waves (`WaveSum`).

## A. Amplitudes that only turn

### `PhyslibColdAtoms.Scattering.norm_le_of_turn`

**How far a push takes a vector that otherwise only turns.**

```lean
theorem PhyslibColdAtoms.Scattering.norm_le_of_turn.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {d d' : ℝ → E} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  (cd : ContinuousOn d (Set.Icc s₀ s₁))
  (dd : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt d (d' s) (Set.Ici s) s) {q : ℝ} (q0 : 0 ≤ q)
  (h : ∀ s ∈ Set.Ico s₀ s₁, |(inner ℂ (d s) (d' s)).re| ≤ q * ‖d s‖) :
  ‖d s₁‖ ≤ ‖d s₀‖ + (s₁ - s₀) * q
```

Hypotheses:

- `hs : s₀ ≤ s₁`
- `cd : ContinuousOn d (Set.Icc s₀ s₁)`
- `dd : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt d (d' s) (Set.Ici s) s`
- `q0 : 0 ≤ q`
- `h : ∀ s ∈ Set.Ico s₀ s₁, |(inner ℂ (d s) (d' s)).re| ≤ q * ‖d s‖`

### `PhyslibColdAtoms.Scattering.WaveSum.bounds`

A beam that is a sum of plane waves has a bounded strength and slope.

```lean
theorem PhyslibColdAtoms.Scattering.WaveSum.bounds.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ} {m n : ℝ}
  (h : PhyslibColdAtoms.Scattering.WaveSum g m n) :
  (∀ (x : S), ‖g x‖ ≤ m) ∧ ∀ (x y : S), ‖g x - g y‖ ≤ m * ‖x - y‖
```

Hypotheses:

- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.WaveSum g m n`

## B. The slope of a pulse on two states

### `PhyslibColdAtoms.Scattering.turnBy`

The right side of the Schrödinger equation for two amplitudes.

```lean
def PhyslibColdAtoms.Scattering.turnBy (M : Fin 2 → Fin 2 → ℂ) (y : EuclideanSpace ℂ (Fin 2)) :
  EuclideanSpace ℂ (Fin 2)
```

Definition:

```lean
noncomputable def turnBy (M : Fin 2 → Fin 2 → ℂ) (y : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i => -Complex.I * ∑ k, M i k * y k
```

### `PhyslibColdAtoms.Scattering.re_inner_turnBy`

A Hermitian push only turns the amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.re_inner_turnBy {M : Fin 2 → Fin 2 → ℂ} (M0 : ∀ (i : Fin 2), M i i = 0)
  (Mc : (starRingEnd ℂ) (M 0 1) = M 1 0) (y : EuclideanSpace ℂ (Fin 2)) :
  (inner ℂ y (PhyslibColdAtoms.Scattering.turnBy M y)).re = 0
```

Hypotheses:

- `M0 : ∀ (i : Fin 2), M i i = 0`
- `Mc : (starRingEnd ℂ) (M 0 1) = M 1 0`

### `PhyslibColdAtoms.Scattering.norm_turnBy_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_turnBy_le {M : Fin 2 → Fin 2 → ℂ} (M0 : ∀ (i : Fin 2), M i i = 0)
  {Q : ℝ} (Q0 : 0 ≤ Q) (h : ∀ (i k : Fin 2), ‖M i k‖ ≤ Q) (y : EuclideanSpace ℂ (Fin 2)) :
  ‖PhyslibColdAtoms.Scattering.turnBy M y‖ ≤ Q * ‖y‖
```

Hypotheses:

- `M0 : ∀ (i : Fin 2), M i i = 0`
- `Q0 : 0 ≤ Q`
- `h : ∀ (i k : Fin 2), ‖M i k‖ ≤ Q`

### `PhyslibColdAtoms.Scattering.Lasers.generator`

The matrix in the equation of motion of an atom at the place `u κ`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.generator.{u_1} {S : Type u_1}
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2) S) (u : S → S) (s : ℝ) (κ : S) (i k : Fin 2) : ℂ
```

Definition:

```lean
noncomputable def Lasers.generator (L : Lasers (Fin 2) S) (u : S → S) (s : ℝ) (κ : S) (i k : Fin 2) : ℂ :=
  L.strength i k s * (L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ)))
```

### `PhyslibColdAtoms.Scattering.column`

One column of the matrix of a pulse.

```lean
def PhyslibColdAtoms.Scattering.column.{u_1} {S : Type u_1} (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ)
  (κ : S) (j : Fin 2) (s : ℝ) : EuclideanSpace ℂ (Fin 2)
```

Definition:

```lean
noncomputable def column (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (κ : S) (j : Fin 2) (s : ℝ) : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i => W s κ i j
```

### `PhyslibColdAtoms.Scattering.Lasers.Turns.hasDerivWithinAt_column`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.hasDerivWithinAt_column.{u_1} {S : Type u_1}
  [MeasurableSpace S] {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2) S} {u : S → S} {s₀ s₁ : ℝ}
  {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ} (hW : L.Turns u s₀ s₁ W) (κ : S) (j : Fin 2) {s : ℝ}
  (hs : s ∈ Set.Ico s₀ s₁) :
  HasDerivWithinAt (PhyslibColdAtoms.Scattering.column W κ j)
    (PhyslibColdAtoms.Scattering.turnBy (L.generator u s κ)
      (PhyslibColdAtoms.Scattering.column W κ j s))
    (Set.Ici s) s
```

Hypotheses:

- `hW : L.Turns u s₀ s₁ W`
- `hs : s ∈ Set.Ico s₀ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_column`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_column.{u_1} {S : Type u_1}
  [MeasurableSpace S] {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2) S} {u : S → S} {s₀ s₁ : ℝ}
  {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ} (hW : L.Turns u s₀ s₁ W) (κ : S) (j : Fin 2) :
  ContinuousOn (PhyslibColdAtoms.Scattering.column W κ j) (Set.Icc s₀ s₁)
```

Hypotheses:

- `hW : L.Turns u s₀ s₁ W`

### `PhyslibColdAtoms.Scattering.re_inner_generator`

```lean
theorem PhyslibColdAtoms.Scattering.re_inner_generator.{u_1} {S : Type u_1}
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2) S} {u : S → S} (hH : L.Hermitian)
  (z : ∀ (i : Fin 2) (s : ℝ), L.strength i i s = 0) (s : ℝ) (κ : S) (y : EuclideanSpace ℂ (Fin 2)) :
  (inner ℂ y (PhyslibColdAtoms.Scattering.turnBy (L.generator u s κ) y)).re = 0
```

Hypotheses:

- `hH : L.Hermitian`
- `z : ∀ (i : Fin 2) (s : ℝ), L.strength i i s = 0`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.norm_column_le`

The columns keep their length.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.norm_column_le.{u_1} {S : Type u_1} [MeasurableSpace S]
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2) S} {u : S → S} {s₀ s₁ : ℝ}
  {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ} (hH : L.Hermitian)
  (z : ∀ (i : Fin 2) (s : ℝ), L.strength i i s = 0) (hW : L.Turns u s₀ s₁ W)
  (W0 : ∀ (κ : S), W s₀ κ = 1) (κ : S) (j : Fin 2) {s : ℝ} (hs : s ∈ Set.Icc s₀ s₁) :
  ‖PhyslibColdAtoms.Scattering.column W κ j s‖ ≤ 1
```

Hypotheses:

- `hH : L.Hermitian`
- `z : ∀ (i : Fin 2) (s : ℝ), L.strength i i s = 0`
- `hW : L.Turns u s₀ s₁ W`
- `W0 : ∀ (κ : S), W s₀ κ = 1`
- `hs : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.sloped`

**How fast the matrix of a pulse changes with the momentum.** The strength is at most `a`, the beam has the strength and the slope `b` and `g`, and the detuning the slope `w`. The matrix
then has the slope `(s₁ - s₀) a (g + b τ w)` for a pulse within the time `τ`.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.sloped.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2) S} {u : S → S} {s₀ s₁ : ℝ}
  {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ} (hH : L.Hermitian)
  (z : ∀ (i : Fin 2) (s : ℝ), L.strength i i s = 0) (hW : L.Turns u s₀ s₁ W)
  (W0 : ∀ (κ : S), W s₀ κ = 1) (hs : s₀ ≤ s₁) {a b g w τ : ℝ}
  (ha : ∀ (i k : Fin 2) (s : ℝ), ‖L.strength i k s‖ ≤ a)
  (hb : ∀ (i k : Fin 2) (v : S), ‖L.profile i k v‖ ≤ b) (g0 : 0 ≤ g)
  (hg : ∀ (i k : Fin 2) (κ κ' : S), ‖L.profile i k (u κ) - L.profile i k (u κ')‖ ≤ g * ‖κ - κ'‖)
  (w0 : 0 ≤ w)
  (hw :
    ∀ (i k : Fin 2) (κ κ' : S),
      |L.energy i κ - L.energy k κ - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖)
  (hτ : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ) :
  PhyslibColdAtoms.Scattering.Sloped W s₀ s₁ ((s₁ - s₀) * (a * (g + b * τ * w)))
```

Hypotheses:

- `hH : L.Hermitian`
- `z : ∀ (i : Fin 2) (s : ℝ), L.strength i i s = 0`
- `hW : L.Turns u s₀ s₁ W`
- `W0 : ∀ (κ : S), W s₀ κ = 1`
- `hs : s₀ ≤ s₁`
- `ha : ∀ (i k : Fin 2) (s : ℝ), ‖L.strength i k s‖ ≤ a`
- `hb : ∀ (i k : Fin 2) (v : S), ‖L.profile i k v‖ ≤ b`
- `g0 : 0 ≤ g`
- `hg : ∀ (i k : Fin 2) (κ κ' : S), ‖L.profile i k (u κ) - L.profile i k (u κ')‖ ≤ g * ‖κ - κ'‖`
- `w0 : 0 ≤ w`
- `hw : ∀ (i k : Fin 2) (κ κ' : S), |L.energy i κ - L.energy k κ - (L.energy i κ' - L.energy k κ')| ≤ w * ‖κ - κ'‖`
- `hτ : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ`

## C. Two atoms

### `PhyslibColdAtoms.Scattering.WaveSum.lift`

A beam that acts on one part of the place only.

```lean
theorem PhyslibColdAtoms.Scattering.WaveSum.lift.{u_1, u_4} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {S' : Type u_4} [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] [FiniteDimensional ℝ S'] [MeasurableSpace S'] [BorelSpace S'] {g : S → ℂ}
  {m n : ℝ} (h : PhyslibColdAtoms.Scattering.WaveSum g m n) {p : S' → S} {q : S → S'}
  (mp : Measurable p) (mq : Measurable q) (nq : ∀ (η : S), ‖q η‖ = ‖η‖)
  (pq : ∀ (η : S), p (q η) = η) (ip : ∀ (η : S) (x : S'), inner ℝ (q η) x = inner ℝ η (p x)) :
  PhyslibColdAtoms.Scattering.WaveSum (fun x => g (p x)) m n
```

Hypotheses:

- `[FiniteDimensional ℝ S']`
- `[BorelSpace S']`
- `h : PhyslibColdAtoms.Scattering.WaveSum g m n`
- `mp : Measurable p`
- `mq : Measurable q`
- `nq : ∀ (η : S), ‖q η‖ = ‖η‖`
- `pq : ∀ (η : S), p (q η) = η`
- `ip : ∀ (η : S) (x : S'), inner ℝ (q η) x = inner ℝ η (p x)`

### `PhyslibColdAtoms.Scattering.pairLasers_rated`

**The two atoms of a pair in their own beams.** The strengths of the lasers add up, and the rest is that of the worse atom.

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_rated.{u_2, u_3, u_4, u_5} {S₁ : Type u_2} {S₂ : Type u_3}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_4} {ι₂ : Type u_5} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {v₁ : ι₁ → S₁ → S₁} {v₂ : ι₂ → S₂ → S₂}
  {a₁ a₂ m n r : ℝ} (h₁ : L₁.Rated v₁ a₁ m n r) (h₂ : L₂.Rated v₂ a₂ m n r) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Rated
    (fun i κ => WithLp.toLp 2 (v₁ i.1 (WithLp.fst κ), v₂ i.2 (WithLp.snd κ))) (a₁ + a₂) m n r
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h₁ : L₁.Rated v₁ a₁ m n r`
- `h₂ : L₂.Rated v₂ a₂ m n r`

### `PhyslibColdAtoms.Scattering.Sloped.pair`

The slopes of the two matrices add up.

```lean
theorem PhyslibColdAtoms.Scattering.Sloped.pair.{u_2, u_3, u_4, u_5} {S₁ : Type u_2} {S₂ : Type u_3}
  [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] {ι₁ : Type u_4} {ι₂ : Type u_5}
  {W₁ : ℝ → S₁ → Matrix ι₁ ι₁ ℂ} {W₂ : ℝ → S₂ → Matrix ι₂ ι₂ ℂ} {s₀ s₁ ℓ₁ ℓ₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.Sloped W₁ s₀ s₁ ℓ₁)
  (h₂ : PhyslibColdAtoms.Scattering.Sloped W₂ s₀ s₁ ℓ₂) :
  PhyslibColdAtoms.Scattering.Sloped
    (fun s κ => Matrix.of fun i j => W₁ s (WithLp.fst κ) i.1 j.1 * W₂ s (WithLp.snd κ) i.2 j.2) s₀
    s₁ (ℓ₁ + ℓ₂)
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.Sloped W₁ s₀ s₁ ℓ₁`
- `h₂ : PhyslibColdAtoms.Scattering.Sloped W₂ s₀ s₁ ℓ₂`

## D. The pulses of an atom

### `PhyslibColdAtoms.Scattering.beam_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.beam_hermitian.{u_1} {S : Type u_1} (energy : Fin 2 → S → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) :
  (PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).Hermitian
```

### `PhyslibColdAtoms.Scattering.beam_row`

Half of the largest Rabi frequency bounds the strengths.

```lean
theorem PhyslibColdAtoms.Scattering.beam_row.{u_1} {S : Type u_1} (energy : Fin 2 → S → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) {a : ℝ}
  (h : ∀ (s : ℝ), P.strength s ≤ 2 * a) (i : Fin 2) (s : ℝ) :
  ∑ k, ‖(PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).strength i k s‖ ≤ a
```

Hypotheses:

- `h : ∀ (s : ℝ), P.strength s ≤ 2 * a`

### `PhyslibColdAtoms.Scattering.FlightNumbers`

**The numbers of a flight** that don't depend on how long it takes: `a` is half of the largest Rabi frequency, `m` and `n` are the sums over the plane waves of the beams, `r` bounds
`ħ/2m`, `q` the kick `|p - p'|` of the lasers, and `w` is the least velocity at which two paths part. The mirror pulses are over at `σ`, the splitting pulses come between `ρ₀` and `ρ₁`,
and all of it within `τ`. The waves have at most the size `N` and the mean square velocity `V²`.

```lean
structure PhyslibColdAtoms.Scattering.FlightNumbers : Type
```

Definition:

```lean
structure FlightNumbers where
  a : ℝ
  m : ℝ
  n : ℝ
  r : ℝ
  q : ℝ
  w : ℝ
  σ : ℝ
  ρ₀ : ℝ
  ρ₁ : ℝ
  τ : ℝ
  N : ℝ
  V : ℝ
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.Bound`

What the numbers say of one atom and its lasers.

```lean
structure PhyslibColdAtoms.Scattering.FlightNumbers.Bound (F : PhyslibColdAtoms.Scattering.FlightNumbers)
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) : Prop
```

Definition:

```lean
structure FlightNumbers.Bound (F : FlightNumbers) (A : FlyingAtom) : Prop where
  mirror_le : ∀ s, A.mirror.strength s ≤ 2 * F.a
  split_le : ∀ s, A.split.strength s ≤ 2 * F.a
  mirror_waves : WaveSum (fun v => (A.mirrorProfile v : ℂ)) F.m F.n
  split_waves : WaveSum (fun v => (A.splitProfile v : ℂ)) F.m F.n
  c_le : A.c ≤ F.r
  kick_le : ‖A.p - A.p'‖ ≤ F.q
  part : F.w ≤ 2 * A.c * ‖A.p - A.p'‖
  mirror_end : A.mirror.duration ≤ F.σ
  split_start : F.ρ₀ ≤ A.mirror.duration + A.delay
  split_end : A.mirror.duration + A.delay + A.split.duration ≤ F.ρ₁
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.Ordered`

The order of the times.

```lean
structure PhyslibColdAtoms.Scattering.FlightNumbers.Ordered (F : PhyslibColdAtoms.Scattering.FlightNumbers) :
  Prop
```

Definition:

```lean
structure FlightNumbers.Ordered (F : FlightNumbers) : Prop where
  w_pos : 0 < F.w
  σ_le : F.σ ≤ F.τ
  ρ₀_nonneg : 0 ≤ F.ρ₀
  ρ_le : F.ρ₀ ≤ F.ρ₁
  ρ₁_le : F.ρ₁ ≤ F.τ
```

### `PhyslibColdAtoms.Scattering.FlightNumbers.steep`

The slope of the matrix of a pulse for one atom, over the duration of the pulse.

```lean
def PhyslibColdAtoms.Scattering.FlightNumbers.steep (F : PhyslibColdAtoms.Scattering.FlightNumbers) : ℝ
```

Definition:

```lean
def FlightNumbers.steep (F : FlightNumbers) : ℝ := F.a * (2 * F.r * F.m + F.m * F.τ * (2 * F.r * F.q))
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.energy_slope`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.energy_slope {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  (i : Fin 2) (η κ : PhyslibColdAtoms.Scattering.Space3) :
  A.energy i κ - A.energy i (κ - η) - inner ℝ η (A.velocity i κ) = -(A.c * ‖η‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.slopes`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.slopes {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A) (i : Fin 2)
  (η κ : PhyslibColdAtoms.Scattering.Space3) :
  |A.energy i κ - A.energy i (κ - η) - inner ℝ η (A.velocity i κ)| ≤ F.r * ‖η‖ ^ 2
```

Hypotheses:

- `h : F.Bound A`

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirror_rated`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirror_rated {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A) :
  A.mirrorLaser.Rated A.velocity F.a F.m F.n F.r
```

Hypotheses:

- `h : F.Bound A`

### `PhyslibColdAtoms.Scattering.FlyingAtom.split_rated`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.split_rated {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A) (φ : ℝ) :
  (A.splitLaser φ).Rated A.velocity F.a F.m F.n F.r
```

Hypotheses:

- `h : F.Bound A`

### `PhyslibColdAtoms.Scattering.FlyingAtom.velocity_sub`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.velocity_sub {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  (i : Fin 2) (κ κ' : PhyslibColdAtoms.Scattering.Space3) :
  A.velocity i κ - A.velocity i κ' = (2 * A.c) • (κ - κ')
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.detuning_slope`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.detuning_slope {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A) (i k : Fin 2)
  (κ κ' : PhyslibColdAtoms.Scattering.Space3) :
  |A.energy i κ - A.energy k κ - (A.energy i κ' - A.energy k κ')| ≤ 2 * F.r * F.q * ‖κ - κ'‖
```

Hypotheses:

- `h : F.Bound A`

### `PhyslibColdAtoms.Scattering.FlyingAtom.profile_slope`

A profile at a place that moves with twice `c` times the momentum.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.profile_slope {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A)
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hg : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(g v)) F.m F.n)
  {u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3}
  (hu : ∀ (κ κ' : PhyslibColdAtoms.Scattering.Space3), u κ - u κ' = (2 * A.c) • (κ - κ'))
  (κ κ' : PhyslibColdAtoms.Scattering.Space3) :
  ‖↑(g (u κ)) - ↑(g (u κ'))‖ ≤ 2 * F.r * F.m * ‖κ - κ'‖
```

Hypotheses:

- `h : F.Bound A`
- `hg : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(g v)) F.m F.n`
- `hu : ∀ (κ κ' : PhyslibColdAtoms.Scattering.Space3), u κ - u κ' = (2 * A.c) • (κ - κ')`

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirror_sloped`

**The slope of the mirror pulse.**

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirror_sloped {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A) (o : F.Ordered) (j : Fin 2) :
  PhyslibColdAtoms.Scattering.Sloped (A.mirrorTurn j) 0 F.σ (F.σ * F.steep)
```

Hypotheses:

- `h : F.Bound A`
- `o : F.Ordered`

### `PhyslibColdAtoms.Scattering.FlyingAtom.split_sloped`

**The slope of the splitting pulse.**

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.split_sloped {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {F : PhyslibColdAtoms.Scattering.FlightNumbers} (h : F.Bound A) (o : F.Ordered) (φ : ℝ)
  (c : Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.Sloped (A.splitTurn φ c) F.ρ₀ F.ρ₁ ((F.ρ₁ - F.ρ₀) * F.steep)
```

Hypotheses:

- `h : F.Bound A`
- `o : F.Ordered`
