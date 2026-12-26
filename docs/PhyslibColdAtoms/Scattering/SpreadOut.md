# Two free atoms spread out, and a force between them fades

Module `PhyslibColdAtoms.Scattering.SpreadOut`, source [`PhyslibColdAtoms/Scattering/SpreadOut.lean`](../../../PhyslibColdAtoms/Scattering/SpreadOut.lean).

## Overview

The wave of a free atom spreads over a volume that grows like the cube of the time `τ`. The chance to find it within the reach of a force of another atom then falls like `1/τ³`, wherever the two atoms fly. This file shows it for a dense set of
pairs of packets, with the explicit wave of a free Gaussian packet.

## Key results

* `inSpace_ae` : the wave in space of an integrable amplitude is its Fourier integral.
* `Kinetic` : the energy of two free atoms, up to a shift of the momenta and a constant.
* `Reach` : what depends on the places of two atoms and is at most a square-integrable function of their distance vector.
* `Reach.gauss_sq_le` : **on a pair of free Gaussian packets such a force is at most of the order `τ^(-3/2)`**.
* `dense_gauss` : the Gaussian packets with all phases span all packets.
* `Reach.exists_near` : every packet is as close as we like to one with this bound.
* `Reach.tendsto_zero` : **on every packet the force fades.**

## Hypotheses

None beyond the ones in the statements: the force is bounded, and square-integrable as a function of the distance vector. A force that falls faster than `r^(-3/2)` is, with any bounded values at short distances.

## A. The wave in space as an integral

### `PhyslibColdAtoms.Scattering.fourierInv_swap`

```lean
theorem PhyslibColdAtoms.Scattering.fourierInv_swap.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {u f : S → ℂ}
  (hu : MeasureTheory.Integrable u MeasureTheory.volume)
  (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
  ∫ (x : S), FourierTransformInv.fourierInv u x • f x =
    ∫ (x : S), u x • FourierTransformInv.fourierInv f x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hu : MeasureTheory.Integrable u MeasureTheory.volume`
- `hf : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.continuous_fourierInv`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_fourierInv.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {f : S → ℂ}
  (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
  Continuous (FourierTransformInv.fourierInv f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hf : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.inSpace_test`

```lean
theorem PhyslibColdAtoms.Scattering.inSpace_test.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) (φ : SchwartzMap S ℂ) :
  ∫ (x : S), φ x • ↑↑(PhyslibColdAtoms.Scattering.inSpace f) x =
    ∫ (x : S), FourierTransformInv.fourierInv (⇑φ) x • ↑↑f x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.inSpace_ae`

**The wave in space of an integrable amplitude is its Fourier integral.**

```lean
theorem PhyslibColdAtoms.Scattering.inSpace_ae.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (hf : MeasureTheory.Integrable (↑↑f) MeasureTheory.volume) :
  ↑↑(PhyslibColdAtoms.Scattering.inSpace f) =ᵐ[MeasureTheory.volume]
    FourierTransformInv.fourierInv ↑↑f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hf : MeasureTheory.Integrable (↑↑f) MeasureTheory.volume`

## B. A free Gaussian packet of two atoms

### `PhyslibColdAtoms.Scattering.gauss`

**The amplitude of two free Gaussian atoms**: `exp(-z₁κ₁² - z₂κ₂² + i⟨w, κ⟩)`. After the free flight of a time `τ` the numbers `z` have an imaginary part that is proportional to `τ`.

```lean
def PhyslibColdAtoms.Scattering.gauss (z₁ z₂ : ℂ)
  (w κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℂ
```

Definition:

```lean
noncomputable def gauss (z₁ z₂ : ℂ) (w : Both Space3 Space3) (κ : Both Space3 Space3) : ℂ :=
  Complex.exp (-z₁ * ‖κ.fst‖ ^ 2 + Complex.I * ⟪w.fst, κ.fst⟫_ℝ) * Complex.exp (-z₂ * ‖κ.snd‖ ^ 2 + Complex.I * ⟪w.snd, κ.snd⟫_ℝ)
```

### `PhyslibColdAtoms.Scattering.cloud`

The density in space of one free Gaussian atom, up to a constant.

```lean
def PhyslibColdAtoms.Scattering.cloud (z : ℂ) (w : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def cloud (z : ℂ) (w : Space3) : ℝ := (Real.pi / ‖z‖) ^ 3 * Real.exp (-(‖w‖ ^ 2 / (2 * ‖z‖ ^ 2)))
```

### `PhyslibColdAtoms.Scattering.cloud_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.cloud_nonneg (z : ℂ) (w : PhyslibColdAtoms.Scattering.Space3) :
  0 ≤ PhyslibColdAtoms.Scattering.cloud z w
```

### `PhyslibColdAtoms.Scattering.cloud_le`

```lean
theorem PhyslibColdAtoms.Scattering.cloud_le (z : ℂ) (w : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.cloud z w ≤ (Real.pi / ‖z‖) ^ 3
```

### `PhyslibColdAtoms.Scattering.integral_one`

```lean
theorem PhyslibColdAtoms.Scattering.integral_one {z : ℂ} (hz : z.re = 1)
  (w : PhyslibColdAtoms.Scattering.Space3) :
  ‖∫ (κ : PhyslibColdAtoms.Scattering.Space3),
          Complex.exp (-z * ↑‖κ‖ ^ 2 + Complex.I * ↑(inner ℝ w κ))‖ ^
      2 =
    PhyslibColdAtoms.Scattering.cloud z w
```

Hypotheses:

- `hz : z.re = 1`

### `PhyslibColdAtoms.Scattering.integral_cloud`

```lean
theorem PhyslibColdAtoms.Scattering.integral_cloud {z : ℂ} (hz : z ≠ 0)
  (b : PhyslibColdAtoms.Scattering.Space3) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.cloud z (b + (2 * Real.pi) • x) =
      (Real.pi / 2) ^ (3 / 2) ∧
    MeasureTheory.Integrable (fun x => PhyslibColdAtoms.Scattering.cloud z (b + (2 * Real.pi) • x))
      MeasureTheory.volume
```

Hypotheses:

- `hz : z ≠ 0`

### `PhyslibColdAtoms.Scattering.integrable_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_gauss {z₁ z₂ : ℂ} (h₁ : z₁.re = 1) (h₂ : z₂.re = 1)
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.Integrable (PhyslibColdAtoms.Scattering.gauss z₁ z₂ w) MeasureTheory.volume
```

Hypotheses:

- `h₁ : z₁.re = 1`
- `h₂ : z₂.re = 1`

### `PhyslibColdAtoms.Scattering.integral_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.integral_gauss {z₁ z₂ : ℂ}
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.gauss z₁ z₂ w κ =
    (∫ (κ : PhyslibColdAtoms.Scattering.Space3),
        Complex.exp (-z₁ * ↑‖κ‖ ^ 2 + Complex.I * ↑(inner ℝ (WithLp.fst w) κ))) *
      ∫ (κ : PhyslibColdAtoms.Scattering.Space3),
        Complex.exp (-z₂ * ↑‖κ‖ ^ 2 + Complex.I * ↑(inner ℝ (WithLp.snd w) κ))
```

### `PhyslibColdAtoms.Scattering.norm_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.norm_gauss {z₁ z₂ : ℂ}
  (w κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.gauss z₁ z₂ w κ‖ =
    Real.exp (-(z₁.re * ‖WithLp.fst κ‖ ^ 2 + z₂.re * ‖WithLp.snd κ‖ ^ 2))
```

### `PhyslibColdAtoms.Scattering.continuous_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_gauss {z₁ z₂ : ℂ}
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  Continuous (PhyslibColdAtoms.Scattering.gauss z₁ z₂ w)
```

### `PhyslibColdAtoms.Scattering.memLp_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_gauss
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.gauss 1 1 w) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.both_inner`

```lean
theorem PhyslibColdAtoms.Scattering.both_inner
  (a κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  inner ℝ a κ = inner ℝ (WithLp.fst a) (WithLp.fst κ) + inner ℝ (WithLp.snd a) (WithLp.snd κ)
```

### `PhyslibColdAtoms.Scattering.wave_mul_gauss`

A plane wave times a Gaussian at rest.

```lean
theorem PhyslibColdAtoms.Scattering.wave_mul_gauss
  (y κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  Complex.exp (↑(2 * Real.pi * inner ℝ κ y) * Complex.I) *
      PhyslibColdAtoms.Scattering.gauss 1 1 0 κ =
    (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.gauss 1 1 (-((2 * Real.pi) • y)) κ)
```

### `PhyslibColdAtoms.Scattering.fourierInv_gauss`

**The density of the pair in space** is the product of two Gaussians.

```lean
theorem PhyslibColdAtoms.Scattering.fourierInv_gauss {z₁ z₂ : ℂ} (h₁ : z₁.re = 1) (h₂ : z₂.re = 1)
  (w y :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ‖FourierTransformInv.fourierInv (PhyslibColdAtoms.Scattering.gauss z₁ z₂ w) y‖ ^ 2 =
    PhyslibColdAtoms.Scattering.cloud z₁ (WithLp.fst w + (2 * Real.pi) • WithLp.fst y) *
      PhyslibColdAtoms.Scattering.cloud z₂ (WithLp.snd w + (2 * Real.pi) • WithLp.snd y)
```

Hypotheses:

- `h₁ : z₁.re = 1`
- `h₂ : z₂.re = 1`

## C. A force of finite reach

### `PhyslibColdAtoms.Scattering.Reach`

**What depends on the places of two atoms and has a finite reach**: it is at most `g(x₁ - x₂)` for a function `g` that is square-integrable.

```lean
structure PhyslibColdAtoms.Scattering.Reach
  (W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ)
  (g : PhyslibColdAtoms.Scattering.Space3 → ℝ) : Prop
```

Definition:

```lean
structure Reach (W : Both Space3 Space3 → ℂ) (g : Space3 → ℝ) : Prop where
  meas : Measurable W
  meas' : Measurable g
  bdd : ∃ C, ∀ x, ‖W x‖ ≤ C
  sq : Integrable fun x => g x ^ 2
  le : ∀ x, ‖W x‖ ≤ g (x.fst - x.snd)
```

### `PhyslibColdAtoms.Scattering.reachBound`

The number that bounds a force on free Gaussian packets.

```lean
def PhyslibColdAtoms.Scattering.reachBound (g : PhyslibColdAtoms.Scattering.Space3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def reachBound (g : Space3 → ℝ) : ℝ := Real.pi ^ 3 * (∫ x : Space3, g ((2 * Real.pi) • x) ^ 2) * (Real.pi / 2) ^ (3 / 2 : ℝ)
```

### `PhyslibColdAtoms.Scattering.reachBound_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.reachBound_nonneg (g : PhyslibColdAtoms.Scattering.Space3 → ℝ) :
  0 ≤ PhyslibColdAtoms.Scattering.reachBound g
```

### `PhyslibColdAtoms.Scattering.Reach.tame`

```lean
theorem PhyslibColdAtoms.Scattering.Reach.tame
  {W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (R : PhyslibColdAtoms.Scattering.Reach W g) :
  PhyslibColdAtoms.Scattering.Tame W
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Reach W g`

### `PhyslibColdAtoms.Scattering.Reach.gauss_sq_le`

**On two free Gaussian packets the force is at most of the order `τ^(-3/2)`**, for the time `τ` in units of the first atom, whatever the packets' momenta and places.

```lean
theorem PhyslibColdAtoms.Scattering.Reach.gauss_sq_le
  {W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (R : PhyslibColdAtoms.Scattering.Reach W g)
  {z₁ z₂ : ℂ} (h₁ : z₁.re = 1) (h₂ : z₂.re = 1)
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3)
  {f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))}
  (hf : ↑↑f =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.gauss z₁ z₂ w) :
  ‖(PhyslibColdAtoms.Scattering.atPlace W 1) f‖ ^ 2 ≤
    PhyslibColdAtoms.Scattering.reachBound g / ‖z₁‖ ^ 3
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Reach W g`
- `h₁ : z₁.re = 1`
- `h₂ : z₂.re = 1`
- `hf : ↑↑f =ᵐ[MeasureTheory.volume] PhyslibColdAtoms.Scattering.gauss z₁ z₂ w`

## D. All packets

### `PhyslibColdAtoms.Scattering.Kinetic`

**The energy of two free atoms**, over `ħ`: `α₁κ₁² + α₂κ₂²` with a shift of the momenta and a constant. All states of a pair have such an energy, with the same `α₁` and `α₂`.

```lean
def PhyslibColdAtoms.Scattering.Kinetic (α₁ α₂ : ℝ)
  (E :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ) :
  Prop
```

Definition:

```lean
def Kinetic (α₁ α₂ : ℝ) (E : Both Space3 Space3 → ℝ) : Prop := ∃ (b : Both Space3 Space3) (c : ℝ), ∀ κ, E κ = α₁ * ‖κ.fst‖ ^ 2 + α₂ * ‖κ.snd‖ ^ 2 + ⟪b, κ⟫_ℝ + c
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁.pair`

The energies of two atoms add up.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁.pair {α₁ α₂ : ℝ}
  {E₁ E₂ : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ E₁)
  (h₂ : PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ E₂) :
  PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ fun κ => E₁ (WithLp.fst κ) + E₂ (WithLp.snd κ)
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ E₁`
- `h₂ : PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ E₂`

### `PhyslibColdAtoms.Scattering.Kinetic.continuous`

```lean
theorem PhyslibColdAtoms.Scattering.Kinetic.continuous {α₁ α₂ : ℝ}
  {E :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ}
  (h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E) : Continuous E
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E`

### `PhyslibColdAtoms.Scattering.Kinetic.add`

```lean
theorem PhyslibColdAtoms.Scattering.Kinetic.add {α₁ α₂ β₁ β₂ : ℝ}
  {E E' :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ}
  (h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E)
  (h' : PhyslibColdAtoms.Scattering.Kinetic β₁ β₂ E') :
  PhyslibColdAtoms.Scattering.Kinetic (α₁ + β₁) (α₂ + β₂) fun κ => E κ + E' κ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E`
- `h' : PhyslibColdAtoms.Scattering.Kinetic β₁ β₂ E'`

### `PhyslibColdAtoms.Scattering.Kinetic.mul`

```lean
theorem PhyslibColdAtoms.Scattering.Kinetic.mul {α₁ α₂ : ℝ}
  {E :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ}
  (h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E) (t : ℝ) :
  PhyslibColdAtoms.Scattering.Kinetic (t * α₁) (t * α₂) fun κ => t * E κ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E`

### `PhyslibColdAtoms.Scattering.gaussPacket`

A Gaussian packet of two atoms at rest, with any phases that are linear in the momenta.

```lean
def PhyslibColdAtoms.Scattering.gaussPacket
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ↥(PhyslibColdAtoms.Scattering.Packet
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def gaussPacket (w : Both Space3 Space3) : Packet (Both Space3 Space3) := (memLp_gauss w).toLp (gauss 1 1 w)
```

### `PhyslibColdAtoms.Scattering.tame_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.tame_gauss :
  PhyslibColdAtoms.Scattering.Tame (PhyslibColdAtoms.Scattering.gauss 1 1 0)
```

### `PhyslibColdAtoms.Scattering.integrable_gauss_mul`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_gauss_mul
  (f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  MeasureTheory.Integrable
    (↑↑((PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.gauss 1 1 0)) f))
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.fourierInv_gauss_mul`

```lean
theorem PhyslibColdAtoms.Scattering.fourierInv_gauss_mul
  {f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))}
  (zero :
    ∀
      (w :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3),
          (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.gauss 1 1 w κ) * ↑↑f κ =
        0) :
  FourierTransformInv.fourierInv
      ↑↑((PhyslibColdAtoms.Scattering.mult (PhyslibColdAtoms.Scattering.gauss 1 1 0)) f) =
    0
```

Hypotheses:

- `zero : ∀ (w : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.gauss 1 1 w κ) * ↑↑f κ = 0`

### `PhyslibColdAtoms.Scattering.eq_zero_of_gauss`

```lean
theorem PhyslibColdAtoms.Scattering.eq_zero_of_gauss
  {f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))}
  (zero :
    ∀
      (w :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      ∫ (κ :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3),
          (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.gauss 1 1 w κ) * ↑↑f κ =
        0) :
  f = 0
```

Hypotheses:

- `zero : ∀ (w : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ∫ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.gauss 1 1 w κ) * ↑↑f κ = 0`

### `PhyslibColdAtoms.Scattering.dense_gauss`

**The Gaussian packets with all linear phases span all packets.**

```lean
theorem PhyslibColdAtoms.Scattering.dense_gauss :
  Dense ↑(Submodule.span ℂ (Set.range PhyslibColdAtoms.Scattering.gaussPacket))
```

### `PhyslibColdAtoms.Scattering.mult_const`

```lean
theorem PhyslibColdAtoms.Scattering.mult_const.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (c : ℂ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun x => c) f = c • f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.phase_gaussPacket`

The phase of a free flight takes a Gaussian packet to another one.

```lean
theorem PhyslibColdAtoms.Scattering.phase_gaussPacket {α₁ α₂ : ℝ}
  {E :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ}
  (h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E)
  (w :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ∃ w' γ,
    ↑↑((PhyslibColdAtoms.Scattering.mult fun x => PhyslibQuantumMechanics.Bragg.ph (-γ))
            ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-E κ))
              (PhyslibColdAtoms.Scattering.gaussPacket w))) =ᵐ[MeasureTheory.volume]
      PhyslibColdAtoms.Scattering.gauss (1 + ↑α₁ * Complex.I) (1 + ↑α₂ * Complex.I) w'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E`

### `PhyslibColdAtoms.Scattering.Reach.exists_near`

**Every packet is close to one on which the force fades like `τ^(-3/2)`.** The number `K` depends on the reach `g` alone, and not on the momenta, the places or the mass of the second atom.

```lean
theorem PhyslibColdAtoms.Scattering.Reach.exists_near (g : PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (G :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3)))
  {ε : ℝ} (hε : 0 < ε) :
  ∃ G',
    ‖G - G'‖ ≤ ε ∧
      ∃ K,
        0 ≤ K ∧
          ∀
            {W :
              PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3 →
                ℂ},
            PhyslibColdAtoms.Scattering.Reach W g →
              ∀ {α₁ α₂ : ℝ}
                {E :
                  PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                      PhyslibColdAtoms.Scattering.Space3 →
                    ℝ},
                PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E →
                  0 < α₁ →
                    ‖(PhyslibColdAtoms.Scattering.atPlace W 1)
                          ((PhyslibColdAtoms.Scattering.mult fun κ =>
                              PhyslibQuantumMechanics.Bragg.ph (-E κ))
                            G')‖ ≤
                      K / √(α₁ ^ 3)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.Reach.tendsto_zero`

**On every packet the force fades** when the free flight gets long, whatever the packet's momenta.

```lean
theorem PhyslibColdAtoms.Scattering.Reach.tendsto_zero
  {W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (R : PhyslibColdAtoms.Scattering.Reach W g)
  {α₁ α₂ : ℕ → ℝ}
  {E :
    ℕ →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.Kinetic (α₁ n) (α₂ n) (E n))
  (lim : Filter.Tendsto α₁ Filter.atTop Filter.atTop)
  (G :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  Filter.Tendsto
    (fun n =>
      ‖(PhyslibColdAtoms.Scattering.atPlace W 1)
          ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-E n κ))
            G)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Reach W g`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.Kinetic (α₁ n) (α₂ n) (E n)`
- `lim : Filter.Tendsto α₁ Filter.atTop Filter.atTop`
