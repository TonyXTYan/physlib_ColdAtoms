# After a long flight the place of an atom follows from its momentum

Module `PhyslibColdAtoms.Scattering.PlaceOfMomentum`, source [`PhyslibColdAtoms/Scattering/PlaceOfMomentum.lean`](../../../PhyslibColdAtoms/Scattering/PlaceOfMomentum.lean).

## Overview

Between two events an atom flies freely, and each momentum `κ` only gets a phase `e^{-iΘ(κ)}` that grows with the time. This file proves that the place then follows from the
momentum: a function `g(x/T)` of the place acts on the atom like the function `g(u(κ))` of its momentum, where `u` is the change of the phase with the momentum per time `T`. For
one free flight `u` is the velocity. For two flights with a kick between them it is their mean velocity.

## Key results

* `mult`, `shift` : multiplication by a function of the momentum, and a shift of all momenta.
* `inSpace_shift` : a plane wave `e^{i⟨a, x⟩}` in space is a shift by `a` in momentum.
* `atPlace` : the function `g(x/T)` of the place, for a wave given by its momenta.
* `tendsto_place_inner` : the distribution of `x/T` tends to the one of `u(κ)`, by Lévy's continuity theorem.
* `tendsto_atPlace` : **`g(x/T)` acts like `g(u(κ))`** on every square-integrable wave, for continuous bounded `g`, in the mean square.

## Hypotheses

The phases `Θ_n` are measurable, and `Θ_n(κ) - Θ_n(κ - η/T_n)` tends to `⟨η, u(κ)⟩` for all `κ` and `η`. This is a limit for long flights, with no rate.

## A. Multiplication and shifts

### `PhyslibColdAtoms.Scattering.Tame`

A measurable and bounded function, by which a packet can be multiplied.

```lean
structure PhyslibColdAtoms.Scattering.Tame.{u_2} {X : Type u_2} [MeasurableSpace X] (m : X → ℂ) : Prop
```

Definition:

```lean
structure Tame (m : X → ℂ) : Prop where
  meas : Measurable m
  bdd : ∃ C, ∀ x, ‖m x‖ ≤ C
```

### `PhyslibColdAtoms.Scattering.Tame.mul`

```lean
theorem PhyslibColdAtoms.Scattering.Tame.mul.{u_2} {X : Type u_2} [MeasurableSpace X] {m m' : X → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (h' : PhyslibColdAtoms.Scattering.Tame m') :
  PhyslibColdAtoms.Scattering.Tame fun x => m x * m' x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Tame m`
- `h' : PhyslibColdAtoms.Scattering.Tame m'`

### `PhyslibColdAtoms.Scattering.Tame.sub`

```lean
theorem PhyslibColdAtoms.Scattering.Tame.sub.{u_2} {X : Type u_2} [MeasurableSpace X] {m m' : X → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (h' : PhyslibColdAtoms.Scattering.Tame m') :
  PhyslibColdAtoms.Scattering.Tame fun x => m x - m' x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Tame m`
- `h' : PhyslibColdAtoms.Scattering.Tame m'`

### `PhyslibColdAtoms.Scattering.Tame.conj`

```lean
theorem PhyslibColdAtoms.Scattering.Tame.conj.{u_2} {X : Type u_2} [MeasurableSpace X] {m : X → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) :
  PhyslibColdAtoms.Scattering.Tame fun x => (starRingEnd ℂ) (m x)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.tame_ph`

```lean
theorem PhyslibColdAtoms.Scattering.tame_ph.{u_2} {X : Type u_2} [MeasurableSpace X] {θ : X → ℝ}
  (h : Measurable θ) :
  PhyslibColdAtoms.Scattering.Tame fun x => PhyslibQuantumMechanics.Bragg.ph (θ x)
```

Hypotheses:

- `h : Measurable θ`

### `PhyslibColdAtoms.Scattering.tame_ph_neg`

```lean
theorem PhyslibColdAtoms.Scattering.tame_ph_neg.{u_2} {X : Type u_2} [MeasurableSpace X] {θ : X → ℝ}
  (h : Measurable θ) :
  PhyslibColdAtoms.Scattering.Tame fun x => PhyslibQuantumMechanics.Bragg.ph (-θ x)
```

Hypotheses:

- `h : Measurable θ`

### `PhyslibColdAtoms.Scattering.Tame.comp`

```lean
theorem PhyslibColdAtoms.Scattering.Tame.comp.{u_2, u_3} {X : Type u_2} [MeasurableSpace X] {m : X → ℂ}
  {Y : Type u_3} [MeasurableSpace Y] (h : PhyslibColdAtoms.Scattering.Tame m) {u : Y → X}
  (hu : Measurable u) : PhyslibColdAtoms.Scattering.Tame fun y => m (u y)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Tame m`
- `hu : Measurable u`

### `PhyslibColdAtoms.Scattering.tame_const`

```lean
theorem PhyslibColdAtoms.Scattering.tame_const.{u_2} {X : Type u_2} [MeasurableSpace X] (c : ℂ) :
  PhyslibColdAtoms.Scattering.Tame fun x => c
```

### `PhyslibColdAtoms.Scattering.mult`

Multiplication by the function `m`.

```lean
def PhyslibColdAtoms.Scattering.mult.{u_1} {S : Type u_1} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (m : S → ℂ) :
  ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def mult (m : S → ℂ) : Packet S →L[ℂ] Packet S :=
  if h : Tame m then mulBy m h.meas h.bdd.choose h.bdd.choose_spec else 0
```

### `PhyslibColdAtoms.Scattering.coeFn_mult`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑↑((PhyslibColdAtoms.Scattering.mult m) f) =ᵐ[MeasureTheory.volume] fun x => m x * ↑↑f x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.norm_mult_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_mult_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (h : Measurable m) {C : ℝ} (hC : ∀ (x : S), ‖m x‖ ≤ C)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : ‖(PhyslibColdAtoms.Scattering.mult m) f‖ ≤ C * ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Measurable m`
- `hC : ∀ (x : S), ‖m x‖ ≤ C`

### `PhyslibColdAtoms.Scattering.mult_mult`

```lean
theorem PhyslibColdAtoms.Scattering.mult_mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m m' : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (h' : PhyslibColdAtoms.Scattering.Tame m')
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult m) ((PhyslibColdAtoms.Scattering.mult m') f) =
    (PhyslibColdAtoms.Scattering.mult fun x => m x * m' x) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`
- `h' : PhyslibColdAtoms.Scattering.Tame m'`

### `PhyslibColdAtoms.Scattering.mult_sub_mult`

```lean
theorem PhyslibColdAtoms.Scattering.mult_sub_mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m m' : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (h' : PhyslibColdAtoms.Scattering.Tame m')
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult m) f - (PhyslibColdAtoms.Scattering.mult m') f =
    (PhyslibColdAtoms.Scattering.mult fun x => m x - m' x) f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`
- `h' : PhyslibColdAtoms.Scattering.Tame m'`

### `PhyslibColdAtoms.Scattering.mult_one`

```lean
theorem PhyslibColdAtoms.Scattering.mult_one.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun x => 1) f = f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_mult_ph`

```lean
theorem PhyslibColdAtoms.Scattering.norm_mult_ph.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {θ : S → ℝ}
  (h : Measurable θ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.mult fun x => PhyslibQuantumMechanics.Bragg.ph (θ x)) f‖ = ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Measurable θ`

### `PhyslibColdAtoms.Scattering.mult_ph_cancel`

A product of three phases and functions, in the order in which it comes up.

```lean
theorem PhyslibColdAtoms.Scattering.mult_ph_cancel.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {θ : S → ℝ}
  (h : Measurable θ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun x => PhyslibQuantumMechanics.Bragg.ph (θ x))
      ((PhyslibColdAtoms.Scattering.mult fun x => PhyslibQuantumMechanics.Bragg.ph (-θ x)) f) =
    f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Measurable θ`

### `PhyslibColdAtoms.Scattering.inner_mult`

```lean
theorem PhyslibColdAtoms.Scattering.inner_mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (f g : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  inner ℂ f ((PhyslibColdAtoms.Scattering.mult m) g) =
    ∫ (x : S), m x * ((starRingEnd ℂ) (↑↑f x) * ↑↑g x)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.inner_mult_left`

The adjoint of a multiplication.

```lean
theorem PhyslibColdAtoms.Scattering.inner_mult_left.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (f g : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  inner ℂ ((PhyslibColdAtoms.Scattering.mult m) f) g =
    inner ℂ f ((PhyslibColdAtoms.Scattering.mult fun x => (starRingEnd ℂ) (m x)) g)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.integrable_norm_sq_packet`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_norm_sq_packet.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.Integrable (fun x => ‖↑↑f x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_mult_sq`

```lean
theorem PhyslibColdAtoms.Scattering.norm_mult_sq.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.mult m) f‖ ^ 2 = ∫ (x : S), ‖m x‖ ^ 2 * ‖↑↑f x‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.tendsto_mult_zero`

If bounded functions fall to zero at each point, so does what they do to a packet.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_mult_zero.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {α : Type u_2}
  {l : Filter α} [l.IsCountablyGenerated] {m : α → S → ℂ} (h : ∀ᶠ (a : α) in l, Measurable (m a))
  {C : ℝ} (hC : ∀ᶠ (a : α) in l, ∀ (x : S), ‖m a x‖ ≤ C)
  (hl : ∀ (x : S), Filter.Tendsto (fun a => m a x) l (nhds 0))
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Filter.Tendsto (fun a => ‖(PhyslibColdAtoms.Scattering.mult (m a)) f‖) l (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[l.IsCountablyGenerated]`
- `h : ∀ᶠ (a : α) in l, Measurable (m a)`
- `hC : ∀ᶠ (a : α) in l, ∀ (x : S), ‖m a x‖ ≤ C`
- `hl : ∀ (x : S), Filter.Tendsto (fun a => m a x) l (nhds 0)`

### `PhyslibColdAtoms.Scattering.tendsto_mult`

**Multiplications converge** if the functions do at each point and stay bounded.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_mult.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {α : Type u_2}
  {l : Filter α} [l.IsCountablyGenerated] {m : α → S → ℂ} {m₀ : S → ℂ}
  (h : ∀ᶠ (a : α) in l, Measurable (m a)) {C : ℝ} (hC : ∀ᶠ (a : α) in l, ∀ (x : S), ‖m a x‖ ≤ C)
  (h₀ : PhyslibColdAtoms.Scattering.Tame m₀)
  (hl : ∀ (x : S), Filter.Tendsto (fun a => m a x) l (nhds (m₀ x)))
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Filter.Tendsto (fun a => (PhyslibColdAtoms.Scattering.mult (m a)) f) l
    (nhds ((PhyslibColdAtoms.Scattering.mult m₀) f))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[l.IsCountablyGenerated]`
- `h : ∀ᶠ (a : α) in l, Measurable (m a)`
- `hC : ∀ᶠ (a : α) in l, ∀ (x : S), ‖m a x‖ ≤ C`
- `h₀ : PhyslibColdAtoms.Scattering.Tame m₀`
- `hl : ∀ (x : S), Filter.Tendsto (fun a => m a x) l (nhds (m₀ x))`

### `PhyslibColdAtoms.Scattering.measurePreserving_shift`

```lean
theorem PhyslibColdAtoms.Scattering.measurePreserving_shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S) :
  MeasureTheory.MeasurePreserving (fun x => x - a) MeasureTheory.volume MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.shift`

The packet moved by `a`.

```lean
def PhyslibColdAtoms.Scattering.shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def shift (a : S) (f : Packet S) : Packet S := Lp.compMeasurePreserving (fun x : S => x - a) (measurePreserving_shift a) f
```

### `PhyslibColdAtoms.Scattering.coeFn_shift`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑↑(PhyslibColdAtoms.Scattering.shift a f) =ᵐ[MeasureTheory.volume] fun x => ↑↑f (x - a)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_shift`

```lean
theorem PhyslibColdAtoms.Scattering.norm_shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : ‖PhyslibColdAtoms.Scattering.shift a f‖ = ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.shift_mult`

```lean
theorem PhyslibColdAtoms.Scattering.shift_mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (a : S) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.shift a ((PhyslibColdAtoms.Scattering.mult m) f) =
    (PhyslibColdAtoms.Scattering.mult fun x => m (x - a)) (PhyslibColdAtoms.Scattering.shift a f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.tendsto_shift`

A packet hardly changes when it is moved by a little.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_shift.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {α : Type u_2}
  {l : Filter α} {a : α → S} (h : Filter.Tendsto a l (nhds 0))
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Filter.Tendsto (fun i => PhyslibColdAtoms.Scattering.shift (a i) f) l (nhds f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Filter.Tendsto a l (nhds 0)`

## B. From momenta to places

### `PhyslibColdAtoms.Scattering.inSpace`

**The wave in space** of a packet of wave vectors, as a function of `y = x/2π`.

```lean
def PhyslibColdAtoms.Scattering.inSpace.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] :
  ↥(PhyslibColdAtoms.Scattering.Packet S) ≃ₗᵢ[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def inSpace : Packet S ≃ₗᵢ[ℂ] Packet S := (Lp.fourierTransformₗᵢ S ℂ).symm
```

### `PhyslibColdAtoms.Scattering.coeFn_shift_of_ae`

```lean
theorem PhyslibColdAtoms.Scattering.coeFn_shift_of_ae.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} {g : S → ℂ} (h : ↑↑f =ᵐ[MeasureTheory.volume] g) :
  ↑↑(PhyslibColdAtoms.Scattering.shift a f) =ᵐ[MeasureTheory.volume] fun x => g (x - a)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : ↑↑f =ᵐ[MeasureTheory.volume] g`

### `PhyslibColdAtoms.Scattering.shift_toLp`

```lean
theorem PhyslibColdAtoms.Scattering.shift_toLp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (g : SchwartzMap S ℂ) :
  PhyslibColdAtoms.Scattering.shift a (g.toLp 2 MeasureTheory.volume) =
    ((SchwartzMap.compSubConstCLM ℂ a) g).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.inSpace_toLp`

```lean
theorem PhyslibColdAtoms.Scattering.inSpace_toLp.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (g : SchwartzMap S ℂ) :
  PhyslibColdAtoms.Scattering.inSpace (g.toLp 2 MeasureTheory.volume) =
    (FourierTransformInv.fourierInv g).toLp 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.fourierInv_shift`

```lean
theorem PhyslibColdAtoms.Scattering.fourierInv_shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (g : SchwartzMap S ℂ) (y : S) :
  (FourierTransformInv.fourierInv ((SchwartzMap.compSubConstCLM ℂ a) g)) y =
    PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ a y) *
      (FourierTransformInv.fourierInv g) y
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.inSpace_shift`

**A packet that is moved in momentum** gets a plane wave in space.

```lean
theorem PhyslibColdAtoms.Scattering.inSpace_shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.inSpace (PhyslibColdAtoms.Scattering.shift a f) =
    (PhyslibColdAtoms.Scattering.mult fun y =>
        PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ a y))
      (PhyslibColdAtoms.Scattering.inSpace f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.atPlace`

**What depends on the place** `x`, over the time `T` since the collision: multiplication of the wave in space by `g(x/T)`.

```lean
def PhyslibColdAtoms.Scattering.atPlace.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (g : S → ℂ)
  (T : ℝ) : ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def atPlace (g : S → ℂ) (T : ℝ) : Packet S →L[ℂ] Packet S :=
  ((inSpace (S := S)).symm.toContinuousLinearEquiv : Packet S →L[ℂ] Packet S) ∘L mult (fun y => g ((2 * Real.pi / T) • y)) ∘L
    ((inSpace (S := S)).toContinuousLinearEquiv : Packet S →L[ℂ] Packet S)
```

### `PhyslibColdAtoms.Scattering.atPlace_apply`

```lean
theorem PhyslibColdAtoms.Scattering.atPlace_apply.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (g : S → ℂ)
  (T : ℝ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.atPlace g T) f =
    PhyslibColdAtoms.Scattering.inSpace.symm
      ((PhyslibColdAtoms.Scattering.mult fun y => g ((2 * Real.pi / T) • y))
        (PhyslibColdAtoms.Scattering.inSpace f))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Tame.scaled`

```lean
theorem PhyslibColdAtoms.Scattering.Tame.scaled.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame g) (a : ℝ) :
  PhyslibColdAtoms.Scattering.Tame fun y => g (a • y)
```

Hypotheses:

- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame g`

### `PhyslibColdAtoms.Scattering.norm_atPlace_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_atPlace_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (h : Measurable g) {C : ℝ} (hC : ∀ (x : S), ‖g x‖ ≤ C) (T : ℝ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.atPlace g T) f‖ ≤ C * ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : Measurable g`
- `hC : ∀ (x : S), ‖g x‖ ≤ C`

### `PhyslibColdAtoms.Scattering.inner_atPlace`

```lean
theorem PhyslibColdAtoms.Scattering.inner_atPlace.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame g) (T : ℝ)
  (f f' : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  inner ℂ f ((PhyslibColdAtoms.Scattering.atPlace g T) f') =
    ∫ (y : S),
      g ((2 * Real.pi / T) • y) *
        ((starRingEnd ℂ) (↑↑(PhyslibColdAtoms.Scattering.inSpace f) y) *
          ↑↑(PhyslibColdAtoms.Scattering.inSpace f') y)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame g`

### `PhyslibColdAtoms.Scattering.norm_atPlace_sq`

```lean
theorem PhyslibColdAtoms.Scattering.norm_atPlace_sq.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame g) (T : ℝ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ↑(‖(PhyslibColdAtoms.Scattering.atPlace g T) f‖ ^ 2) =
    inner ℂ f ((PhyslibColdAtoms.Scattering.atPlace (fun x => ↑(‖g x‖ ^ 2)) T) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Tame g`

## C. The place of a fast packet

The packet is `e^{-iΘ}f`. A plane wave in the place moves it by a small momentum, and the phase then changes by the slope of `Θ`.

### `PhyslibColdAtoms.Scattering.tendsto_planeWave`

What the places look like through a plane wave.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_planeWave.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {Θ : ℕ → S → ℝ}
  {T : ℕ → ℝ} {u : S → S} (cΘ : ∀ (n : ℕ), Measurable (Θ n)) (cu : Measurable u)
  (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
  (h :
    ∀ (η κ : S),
      Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ))))
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) (η : S) :
  Filter.Tendsto
    (fun n =>
      inner ℂ
        ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ)) f)
        ((PhyslibColdAtoms.Scattering.atPlace
            (fun x => PhyslibQuantumMechanics.Bragg.ph (inner ℝ η x)) (T n))
          ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ))
            f)))
    Filter.atTop
    (nhds
      (inner ℂ f
        ((PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (inner ℝ η (u κ)))
          f)))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cΘ : ∀ (n : ℕ), Measurable (Θ n)`
- `cu : Measurable u`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `h : ∀ (η κ : S), Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ)))`

### `PhyslibColdAtoms.Scattering.tendsto_place_self`

**How the places are spread** after a long flight, for one packet: as the velocities `u` are.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_place_self.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  {Θ : ℕ → S → ℝ} {T : ℕ → ℝ} {u : S → S} (cΘ : ∀ (n : ℕ), Measurable (Θ n)) (cu : Measurable u)
  (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
  (h :
    ∀ (η κ : S),
      Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ))))
  (cg : Continuous g) {C : ℝ} (hC : ∀ (x : S), ‖g x‖ ≤ C)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Filter.Tendsto
    (fun n =>
      inner ℂ
        ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ)) f)
        ((PhyslibColdAtoms.Scattering.atPlace g (T n))
          ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ))
            f)))
    Filter.atTop (nhds (inner ℂ f ((PhyslibColdAtoms.Scattering.mult fun κ => g (u κ)) f)))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cΘ : ∀ (n : ℕ), Measurable (Θ n)`
- `cu : Measurable u`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `h : ∀ (η κ : S), Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ)))`
- `cg : Continuous g`
- `hC : ∀ (x : S), ‖g x‖ ≤ C`

### `PhyslibColdAtoms.Scattering.tendsto_place_inner`

The same for two packets.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_place_inner.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  {Θ : ℕ → S → ℝ} {T : ℕ → ℝ} {u : S → S} (cΘ : ∀ (n : ℕ), Measurable (Θ n)) (cu : Measurable u)
  (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
  (h :
    ∀ (η κ : S),
      Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ))))
  (cg : Continuous g) {C : ℝ} (hC : ∀ (x : S), ‖g x‖ ≤ C)
  (f f' : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Filter.Tendsto
    (fun n =>
      inner ℂ
        ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ)) f)
        ((PhyslibColdAtoms.Scattering.atPlace g (T n))
          ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ))
            f')))
    Filter.atTop (nhds (inner ℂ f ((PhyslibColdAtoms.Scattering.mult fun κ => g (u κ)) f')))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cΘ : ∀ (n : ℕ), Measurable (Θ n)`
- `cu : Measurable u`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `h : ∀ (η κ : S), Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ)))`
- `cg : Continuous g`
- `hC : ∀ (x : S), ‖g x‖ ≤ C`

### `PhyslibColdAtoms.Scattering.tendsto_atPlace`

**After a long flight the place of an atom follows from its momentum.** The packet is `e^{-iΘ}f`, and `Θ` changes by `⟨η, u(κ)⟩` when the momentum
changes by `η/T`. Whatever depends on the place `x` through `g(x/T)` then acts as the number `g(u(κ))` on the momentum `κ`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_atPlace.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  {Θ : ℕ → S → ℝ} {T : ℕ → ℝ} {u : S → S} (cΘ : ∀ (n : ℕ), Measurable (Θ n)) (cu : Measurable u)
  (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
  (h :
    ∀ (η κ : S),
      Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ))))
  (cg : Continuous g) {C : ℝ} (hC : ∀ (x : S), ‖g x‖ ≤ C)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  Filter.Tendsto
    (fun n =>
      ‖(PhyslibColdAtoms.Scattering.atPlace g (T n))
            ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ))
              f) -
          (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ n κ))
            ((PhyslibColdAtoms.Scattering.mult fun κ => g (u κ)) f)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cΘ : ∀ (n : ℕ), Measurable (Θ n)`
- `cu : Measurable u`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `h : ∀ (η κ : S), Filter.Tendsto (fun n => Θ n κ - Θ n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u κ)))`
- `cg : Continuous g`
- `hC : ∀ (x : S), ‖g x‖ ≤ C`
