# What one atom's outcome says, long after the collision

Module `PhyslibColdAtoms.Scattering.OutcomeLimit`, source [`PhyslibColdAtoms/Scattering/OutcomeLimit.lean`](../../../PhyslibColdAtoms/Scattering/OutcomeLimit.lean).

## Overview

The pair starts as `f`. Its first atom has the outcome `+1` or `-1`. The pair that starts as `q`, the matrix `readout` of the first atom applied to `f`, ends close to the pair `f` with this sign, up to what `q` lacks
in length. So for an atom with only the two states, `q` stands for the outcome of the first atom, and it doesn't depend on the laser phase of the second atom.

## Key results

* `tendsto_outcome_first`, `tendsto_outcome_second` : **the outcome of one atom comes from a start that depends on its own laser phase only.**
* `tendsto_outside` : no pairs leave the selected momenta.
* `model_chsh_eq` : **`S` of the model is that of four vectors**, two for each atom.

## Hypotheses

Those of `AtomPlaces`, in the limit of long flights.

## A. Hermitian matrices

### `PhyslibColdAtoms.Scattering.sign`

The outcome as a number.

```lean
def PhyslibColdAtoms.Scattering.sign (i : Fin 2) : ℝ
```

Definition:

```lean
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1
```

### `PhyslibColdAtoms.Scattering.sign_mul_self`

```lean
theorem PhyslibColdAtoms.Scattering.sign_mul_self (i : Fin 2) :
  PhyslibColdAtoms.Scattering.sign i * PhyslibColdAtoms.Scattering.sign i = 1
```

### `PhyslibColdAtoms.Scattering.inner_matFirst`

```lean
theorem PhyslibColdAtoms.Scattering.inner_matFirst
  {w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n))
  (sym :
    ∀ (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (w m n κ) = w n m κ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ m, inner ℂ (PhyslibColdAtoms.Scattering.matFirst w f m) (g m) =
    ∑ m, inner ℂ (f m) (PhyslibColdAtoms.Scattering.matFirst w g m)
```

Hypotheses:

- `hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n)`
- `sym : ∀ (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (w m n κ) = w n m κ`

### `PhyslibColdAtoms.Scattering.inner_matSecond`

```lean
theorem PhyslibColdAtoms.Scattering.inner_matSecond
  {w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n))
  (sym :
    ∀ (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (w m n κ) = w n m κ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ m, inner ℂ (PhyslibColdAtoms.Scattering.matSecond w f m) (g m) =
    ∑ m, inner ℂ (f m) (PhyslibColdAtoms.Scattering.matSecond w g m)
```

Hypotheses:

- `hw : ∀ (m n : Fin 2), PhyslibColdAtoms.Scattering.Tame (w m n)`
- `sym : ∀ (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (w m n κ) = w n m κ`

### `PhyslibColdAtoms.Scattering.matFirst_add`

```lean
theorem PhyslibColdAtoms.Scattering.matFirst_add
  (w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.matFirst w (f + g) =
    PhyslibColdAtoms.Scattering.matFirst w f + PhyslibColdAtoms.Scattering.matFirst w g
```

### `PhyslibColdAtoms.Scattering.matFirst_sub`

```lean
theorem PhyslibColdAtoms.Scattering.matFirst_sub
  (w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.matFirst w (f - g) =
    PhyslibColdAtoms.Scattering.matFirst w f - PhyslibColdAtoms.Scattering.matFirst w g
```

### `PhyslibColdAtoms.Scattering.matSecond_add`

```lean
theorem PhyslibColdAtoms.Scattering.matSecond_add
  (w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.matSecond w (f + g) =
    PhyslibColdAtoms.Scattering.matSecond w f + PhyslibColdAtoms.Scattering.matSecond w g
```

### `PhyslibColdAtoms.Scattering.matSecond_sub`

```lean
theorem PhyslibColdAtoms.Scattering.matSecond_sub
  (w : Fin 2 → Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.matSecond w (f - g) =
    PhyslibColdAtoms.Scattering.matSecond w f - PhyslibColdAtoms.Scattering.matSecond w g
```

### `PhyslibColdAtoms.Scattering.mean_values`

The mean values of a symmetric map `Q`, for a sum and a difference with `Q f`.

```lean
theorem PhyslibColdAtoms.Scattering.mean_values.{u_1, u_2} {ι : Type u_1} [Fintype ι] {P : Type u_2}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] {Q : (ι → P) → ι → P}
  (ha : ∀ (f g : ι → P), Q (f + g) = Q f + Q g) (hs : ∀ (f g : ι → P), Q (f - g) = Q f - Q g)
  (sym : ∀ (f g : ι → P), ∑ m, inner ℂ (Q f m) (g m) = ∑ m, inner ℂ (f m) (Q g m)) (f : ι → P) :
  (∑ m, inner ℂ ((f + Q f) m) (Q (f + Q f) m)).re -
      (∑ m, inner ℂ ((f - Q f) m) (Q (f - Q f) m)).re =
    4 * ∑ m, ‖Q f m‖ ^ 2
```

Hypotheses:

- `ha : ∀ (f g : ι → P), Q (f + g) = Q f + Q g`
- `hs : ∀ (f g : ι → P), Q (f - g) = Q f - Q g`
- `sym : ∀ (f g : ι → P), ∑ m, inner ℂ (Q f m) (g m) = ∑ m, inner ℂ (f m) (Q g m)`

## B. The limit

### `PhyslibColdAtoms.Scattering.sum_model_size`

The four counts of the model as mean values, and their sum.

```lean
theorem PhyslibColdAtoms.Scattering.sum_model_size {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (φ₁ φ₂ : ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ i,
      ∑ j,
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ =
    PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2
```

### `PhyslibColdAtoms.Scattering.InTime`

The pulses are over in time, and the beams have at most the strength `B`.

```lean
structure PhyslibColdAtoms.Scattering.InTime (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (B σ ρ₀ ρ₁ : ℝ) : Prop
```

Definition:

```lean
structure InTime (A₁ A₂ : FlyingAtom) (B σ ρ₀ ρ₁ : ℝ) : Prop where
  ne₁ : A₁.p ≠ A₁.p'
  ne₂ : A₂.p ≠ A₂.p'
  beam : ∀ κ, A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B
  mirror₁ : A₁.mirror.duration ≤ σ
  mirror₂ : A₂.mirror.duration ≤ σ
  before₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay
  before₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay
  after₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁
  after₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁
```

### `PhyslibColdAtoms.Scattering.freeStart`

The pair that starts as `f`, in the frame that turns with the lasers, after the free flight of the time `t`.

```lean
def PhyslibColdAtoms.Scattering.freeStart (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (t : ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  Fin 2 × Fin 2 →
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def freeStart (A₁ A₂ : FlyingAtom) (t : ℝ) (f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : Fin 2 × Fin 2 → Packet (Both Space3 Space3) :=
  fun i => mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy i κ))) (f i)
```

### `PhyslibColdAtoms.Scattering.freeStart_add`

```lean
theorem PhyslibColdAtoms.Scattering.freeStart_add {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} (t : ℝ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t (f + g) =
    PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t f +
      PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t g
```

### `PhyslibColdAtoms.Scattering.freeStart_sub`

```lean
theorem PhyslibColdAtoms.Scattering.freeStart_sub {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} (t : ℝ)
  (f g :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t (f - g) =
    PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t f -
      PhyslibColdAtoms.Scattering.freeStart A₁ A₂ t g
```

### `PhyslibColdAtoms.Scattering.PairFlight.pulses`

```lean
theorem PhyslibColdAtoms.Scattering.PairFlight.pulses {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ}
  {a b :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b) :
  PhyslibColdAtoms.Scattering.PairPulses A₁.mirrorLaser (A₁.splitLaser φ₁) A₂.mirrorLaser
    (A₂.splitLaser φ₂) t (2 * t) σ ρ₀ ρ₁ a b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b`

### `PhyslibColdAtoms.Scattering.PairPulses.flight₂`

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.flight₂ {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ}
  {a b :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h :
    PhyslibColdAtoms.Scattering.PairPulses A₁.mirrorLaser (A₁.splitLaser φ₁) A₂.mirrorLaser
      (A₂.splitLaser φ₂) t (2 * t) σ ρ₀ ρ₁ a b) :
  PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.PairPulses A₁.mirrorLaser (A₁.splitLaser φ₁) A₂.mirrorLaser (A₂.splitLaser φ₂) t (2 * t) σ ρ₀ ρ₁ a b`

### `PhyslibColdAtoms.Scattering.tendsto_all_counts`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_all_counts {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {a b :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
  (start :
    Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (i j : Fin 2) :
  Filter.Tendsto (fun n => ‖b n ρ₁ (i, j)‖ ^ 2) Filter.atTop
    (nhds
      (∫ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ))
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.tendsto_outside`

**No pairs leave the selected momenta.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outside {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D)
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  {a b :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
  (start :
    Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (i j : Fin 2) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countIn Dᶜ (b n ρ₁ (i, j))) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.size_outcome`

The size of a difference from the sizes of sums and differences.

```lean
theorem PhyslibColdAtoms.Scattering.size_outcome
  (x y :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {s : Fin 2 × Fin 2 → ℝ} (hs : ∀ (i : Fin 2 × Fin 2), s i * s i = 1) :
  ∑ i,
      ∑ j,
        (‖x (i, j)‖ ^ 2 + ‖y (i, j)‖ ^ 2 -
          s (i, j) / 2 * (‖x (i, j) + y (i, j)‖ ^ 2 - ‖x (i, j) - y (i, j)‖ ^ 2)) =
    PhyslibColdAtoms.Scattering.sizeOf₂ ((fun i => ↑(s i) • x i) - y) ^ 2
```

Hypotheses:

- `hs : ∀ (i : Fin 2 × Fin 2), s i * s i = 1`

### `PhyslibColdAtoms.Scattering.outcome_limit`

```lean
theorem PhyslibColdAtoms.Scattering.outcome_limit {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (φ₁ φ₂ : ℝ)
  (f q :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (s : Fin 2 × Fin 2 → ℝ)
  (mean :
    (∑ i,
          ∑ j,
            s (i, j) *
              ∫ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f + q) n)) 0 i j
                  κ) -
        ∑ i,
          ∑ j,
            s (i, j) *
              ∫ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f - q) n)) 0 i j
                  κ =
      4 * PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2) :
  ∑ i,
      ∑ j,
        (((∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3),
              PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) +
            ∫ (κ :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3),
              PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(q n)) 0 i j κ) -
          s (i, j) / 2 *
            ((∫ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f + q) n)) 0 i j
                  κ) -
              ∫ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f - q) n)) 0 i j
                  κ)) =
    PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2
```

Hypotheses:

- `mean : (∑ i, ∑ j, s (i, j) * ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f + q) n)) 0 i j κ) - ∑ i, ∑ j, s (i, j) * ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f - q) n)) 0 i j κ = 4 * PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2`

### `PhyslibColdAtoms.Scattering.tendsto_outcome`

What two flights with the starts `f` and `Q f` have to do with each other, for mean values given by `Q`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outcome {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {f q :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {a b a' b' :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
  (start :
    Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n))
  (start' :
    Filter.Tendsto (fun n => ‖a' n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) q‖)
      Filter.atTop (nhds 0))
  (s : Fin 2 × Fin 2 → ℝ) (hs : ∀ (i : Fin 2 × Fin 2), s i * s i = 1)
  (mean :
    (∑ i,
          ∑ j,
            s (i, j) *
              ∫ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f + q) n)) 0 i j
                  κ) -
        ∑ i,
          ∑ j,
            s (i, j) *
              ∫ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f - q) n)) 0 i j
                  κ =
      4 * PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2) :
  Filter.Tendsto
    (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ ((fun i => ↑(s i) • b n ρ₁ i) - b' n ρ₁) ^ 2)
    Filter.atTop
    (nhds (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 - PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2))
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n)`
- `start' : Filter.Tendsto (fun n => ‖a' n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) q‖) Filter.atTop (nhds 0)`
- `hs : ∀ (i : Fin 2 × Fin 2), s i * s i = 1`
- `mean : (∑ i, ∑ j, s (i, j) * ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f + q) n)) 0 i j κ) - ∑ i, ∑ j, s (i, j) * ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑((f - q) n)) 0 i j κ = 4 * PhyslibColdAtoms.Scattering.sizeOf₂ q ^ 2`

### `PhyslibColdAtoms.Scattering.readout_symm`

```lean
theorem PhyslibColdAtoms.Scattering.readout_symm (A : PhyslibColdAtoms.Scattering.FlyingAtom) (φ : ℝ)
  (s : Fin 2 → ℝ) (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (starRingEnd ℂ) (A.readout φ s m n κ) = A.readout φ s n m κ
```

### `PhyslibColdAtoms.Scattering.tendsto_outcome_first`

**The outcome of the first atom comes from a start that depends on its own laser phase only.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outcome_first {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {a b a' b' :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
  (start :
    Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n))
  (start' :
    Filter.Tendsto
      (fun n =>
        ‖a' n 0 -
            PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n)
              (PhyslibColdAtoms.Scattering.matFirst (A₁.readout φ₁ PhyslibColdAtoms.Scattering.sign)
                f)‖)
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Scattering.sizeOf₂
          ((fun i => ↑(PhyslibColdAtoms.Scattering.sign i.1) • b n ρ₁ i) - b' n ρ₁) ^
        2)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 -
        PhyslibColdAtoms.Scattering.sizeOf₂
            (PhyslibColdAtoms.Scattering.matFirst (A₁.readout φ₁ PhyslibColdAtoms.Scattering.sign)
              f) ^
          2))
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n)`
- `start' : Filter.Tendsto (fun n => ‖a' n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) (PhyslibColdAtoms.Scattering.matFirst (A₁.readout φ₁ PhyslibColdAtoms.Scattering.sign) f)‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.tendsto_outcome_second`

**The same for the second atom.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_outcome_second {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {a b a' b' :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
  (start :
    Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n))
  (start' :
    Filter.Tendsto
      (fun n =>
        ‖a' n 0 -
            PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n)
              (PhyslibColdAtoms.Scattering.matSecond
                (A₂.readout φ₂ PhyslibColdAtoms.Scattering.sign) f)‖)
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Scattering.sizeOf₂
          ((fun i => ↑(PhyslibColdAtoms.Scattering.sign i.2) • b n ρ₁ i) - b' n ρ₁) ^
        2)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 -
        PhyslibColdAtoms.Scattering.sizeOf₂
            (PhyslibColdAtoms.Scattering.matSecond (A₂.readout φ₂ PhyslibColdAtoms.Scattering.sign)
              f) ^
          2))
```

Hypotheses:

- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a' n) (b' n)`
- `start' : Filter.Tendsto (fun n => ‖a' n 0 - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) (PhyslibColdAtoms.Scattering.matSecond (A₂.readout φ₂ PhyslibColdAtoms.Scattering.sign) f)‖) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.model_corr_eq`

The correlation of the model as a scalar product of two vectors, one for each atom.

```lean
theorem PhyslibColdAtoms.Scattering.model_corr_eq {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (φ₁ φ₂ : ℝ)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  (PhyslibQuantumMechanics.Bell.corr fun i j =>
      ∫ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ) =
    inner ℝ
      (PhyslibColdAtoms.Scattering.asVector
        (PhyslibColdAtoms.Scattering.matFirst (A₁.readout φ₁ PhyslibColdAtoms.Scattering.sign) f))
      (PhyslibColdAtoms.Scattering.asVector
        (PhyslibColdAtoms.Scattering.matSecond (A₂.readout φ₂ PhyslibColdAtoms.Scattering.sign) f))
```

### `PhyslibColdAtoms.Scattering.model_chsh_eq`

**`S` of the model is that of four vectors**, two for each atom.

```lean
theorem PhyslibColdAtoms.Scattering.model_chsh_eq {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibColdAtoms.Scattering.countCHSH
      (fun φ₁ φ₂ i j =>
        ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) 0 i j κ)
      a₀ a₁ b₀ b₁ =
    PhyslibColdAtoms.Scattering.vectorCHSH
        (PhyslibColdAtoms.Scattering.asVector
          (PhyslibColdAtoms.Scattering.matFirst (A₁.readout a₀ PhyslibColdAtoms.Scattering.sign) f))
        (PhyslibColdAtoms.Scattering.asVector
          (PhyslibColdAtoms.Scattering.matFirst (A₁.readout a₁ PhyslibColdAtoms.Scattering.sign) f))
        (PhyslibColdAtoms.Scattering.asVector
          (PhyslibColdAtoms.Scattering.matSecond (A₂.readout b₀ PhyslibColdAtoms.Scattering.sign)
            f))
        (PhyslibColdAtoms.Scattering.asVector
          (PhyslibColdAtoms.Scattering.matSecond (A₂.readout b₁ PhyslibColdAtoms.Scattering.sign)
            f)) /
      PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2
```
