# How fast the place of an atom follows from its momentum

Module `PhyslibColdAtoms.Scattering.PlaceRate`, source [`PhyslibColdAtoms/Scattering/PlaceRate.lean`](../../../PhyslibColdAtoms/Scattering/PlaceRate.lean).

## Overview

After a long flight of the time `T` an atom with the momentum `κ` is at the place `x = u(κ) T`, so a laser beam with the profile `g(x/T)` acts on it with the strength `g(u(κ))`. `PlaceOfMomentum` proves this as a
limit. This file bounds the error for a given `T`.

A beam is a sum of plane waves `e^{i⟨η, x⟩}`. In the momenta such a wave is a shift by `η/T`, so the error is how much the wave of the atom changes over the momentum `η/T`, plus the second order of the kinetic energy.
Both fall like `1/T`. Real lasers don't make atoms, so the errors during a pulse add up in proportion to its duration and don't grow exponentially.

## Key results

* `Steady T lam f` : the wave `f` changes by at most `lam (1 + |η|)` when the momentum changes by `η/T`.
* `Spread v V f` : the velocities `v` of the wave have at most the size `V` in the mean square.
* `WaveSum g m n` : the beam `g` is a sum of plane waves, with bounds `m` and `n` for the first and the second moment of their weights.
* `norm_placeGap_le_rate` : **the error of the place**, `m (lam + b V/T) + n r ‖f‖/T`.
* `Lasers.Moves.branches_le` : the same for a whole pulse, with an atom that may be at several places.
* `two_pulses_le` : **two pulses with a flight of the time `t` before each of them**, against the sum over the paths.

## Hypotheses

Finitely many momentum states with energies of the second order in the momentum. The pulses are shorter than the flight. The matrices of the pulses have entries of at most `1` and a bounded slope in the momentum (`Sloped`), which
`PulseSlope` proves for two states.

## A. Packets that hardly change over a small momentum

### `PhyslibColdAtoms.Scattering.Steady`

**How much a packet changes** when the momentum changes by `η/T`: at most `lam` times `1 + |η|`. For an amplitude with a slope, `lam` falls as `1/T`. For one that is cut off at
sharp edges it falls as `1/√T`.

```lean
def PhyslibColdAtoms.Scattering.Steady.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (T lam : ℝ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : Prop
```

Definition:

```lean
def Steady (T lam : ℝ) (f : Packet S) : Prop := ∀ η : S, ‖shift (T⁻¹ • η) f - f‖ ≤ lam * (1 + ‖η‖)
```

### `PhyslibColdAtoms.Scattering.Spread`

**How fast the atoms of a packet are**: the velocities `v`, weighted with the packet, have at most the size `V` in the mean square.

```lean
def PhyslibColdAtoms.Scattering.Spread.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (v : S → S)
  (V : ℝ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : Prop
```

Definition:

```lean
def Spread (v : S → S) (V : ℝ) (f : Packet S) : Prop := ∃ h : Packet S, ‖h‖ ≤ V ∧ ∀ᵐ κ, ‖v κ‖ * ‖f κ‖ ≤ ‖h κ‖
```

### `PhyslibColdAtoms.Scattering.Steady.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Steady.nonneg.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {T lam : ℝ}
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : PhyslibColdAtoms.Scattering.Steady T lam f) :
  0 ≤ lam
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Steady T lam f`

### `PhyslibColdAtoms.Scattering.Spread.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Spread.nonneg.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v : S → S}
  {V : ℝ} {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Spread v V f) : 0 ≤ V
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Spread v V f`

### `PhyslibColdAtoms.Scattering.shift_sub`

```lean
theorem PhyslibColdAtoms.Scattering.shift_sub.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (f g : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.shift a (f - g) =
    PhyslibColdAtoms.Scattering.shift a f - PhyslibColdAtoms.Scattering.shift a g
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Steady.mult`

A factor with a slope `ℓ` and a size of at most `1`.

```lean
theorem PhyslibColdAtoms.Scattering.Steady.mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {T lam ℓ : ℝ}
  (hT : 0 < T) (hℓ : 0 ≤ ℓ) {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Steady T lam f) {m : S → ℂ} (mm : Measurable m)
  (m1 : ∀ (x : S), ‖m x‖ ≤ 1) (hm : ∀ (x y : S), ‖m x - m y‖ ≤ ℓ * ‖x - y‖) :
  PhyslibColdAtoms.Scattering.Steady T (lam + ℓ * ‖f‖ / T) ((PhyslibColdAtoms.Scattering.mult m) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hT : 0 < T`
- `hℓ : 0 ≤ ℓ`
- `h : PhyslibColdAtoms.Scattering.Steady T lam f`
- `mm : Measurable m`
- `m1 : ∀ (x : S), ‖m x‖ ≤ 1`
- `hm : ∀ (x y : S), ‖m x - m y‖ ≤ ℓ * ‖x - y‖`

### `PhyslibColdAtoms.Scattering.Spread.mult`

```lean
theorem PhyslibColdAtoms.Scattering.Spread.mult.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v : S → S}
  {V : ℝ} {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Spread v V f) {m : S → ℂ} (mm : Measurable m)
  (m1 : ∀ (x : S), ‖m x‖ ≤ 1) :
  PhyslibColdAtoms.Scattering.Spread v V ((PhyslibColdAtoms.Scattering.mult m) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Spread v V f`
- `mm : Measurable m`
- `m1 : ∀ (x : S), ‖m x‖ ≤ 1`

### `PhyslibColdAtoms.Scattering.norm_mult_le_spread`

A factor that is small for slow atoms.

```lean
theorem PhyslibColdAtoms.Scattering.norm_mult_le_spread.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {v : S → S}
  {V : ℝ} {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Spread v V f) {m : S → ℂ}
  (t : PhyslibColdAtoms.Scattering.Tame m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hm : ∀ (κ : S), ‖m κ‖ ≤ a + b * ‖v κ‖) :
  ‖(PhyslibColdAtoms.Scattering.mult m) f‖ ≤ a * ‖f‖ + b * V
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Spread v V f`
- `t : PhyslibColdAtoms.Scattering.Tame m`
- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hm : ∀ (κ : S), ‖m κ‖ ≤ a + b * ‖v κ‖`

## B. A plane wave in the place

### `PhyslibColdAtoms.Scattering.norm_ph_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_ph_sub_le (x y : ℝ) :
  ‖PhyslibQuantumMechanics.Bragg.ph x - PhyslibQuantumMechanics.Bragg.ph y‖ ≤ |x - y|
```

### `PhyslibColdAtoms.Scattering.norm_placeGap_planeWave_le`

**A plane wave in the place moves the packet in momentum.** The phase `θ` then changes by nearly `⟨η, u⟩`, and the packet by little.

```lean
theorem PhyslibColdAtoms.Scattering.norm_placeGap_planeWave_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {u v : S → S}
  {θ : S → ℝ} (mθ : Measurable θ) (mu : Measurable u) {T a b lam V : ℝ} {η : S} (ha : 0 ≤ a)
  (hb : 0 ≤ b) (hθ : ∀ (κ : S), |θ κ - θ (κ - T⁻¹ • η) - inner ℝ η (u κ)| ≤ a + b * ‖v κ‖)
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hf : PhyslibColdAtoms.Scattering.Steady T lam f)
  (hv : PhyslibColdAtoms.Scattering.Spread v V f) :
  ‖(PhyslibColdAtoms.Scattering.placeGap (fun x => PhyslibQuantumMechanics.Bragg.ph (inner ℝ η x)) u
          T θ)
        f‖ ≤
    lam * (1 + ‖η‖) + (a * ‖f‖ + b * V)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : Measurable θ`
- `mu : Measurable u`
- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hθ : ∀ (κ : S), |θ κ - θ (κ - T⁻¹ • η) - inner ℝ η (u κ)| ≤ a + b * ‖v κ‖`
- `hf : PhyslibColdAtoms.Scattering.Steady T lam f`
- `hv : PhyslibColdAtoms.Scattering.Spread v V f`

## C. A beam as a sum of plane waves

### `PhyslibColdAtoms.Scattering.WaveSum`

**A beam as a sum of plane waves** `e^{i⟨η, x⟩}` with the weights `G`. `m` bounds the sum of `|G|(1 + |η|)`, and `n` the one of `|G||η|²`. A wide beam needs only small `η`.

```lean
def PhyslibColdAtoms.Scattering.WaveSum.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] (g : S → ℂ) (m n : ℝ) : Prop
```

Definition:

```lean
def WaveSum (g : S → ℂ) (m n : ℝ) : Prop := ∃ (μ : Measure S) (G : S → ℂ), SFinite μ ∧ Integrable G μ ∧ Integrable (fun η => ‖G η‖ * (1 + ‖η‖)) μ ∧
  Integrable (fun η => ‖G η‖ * ‖η‖ ^ 2) μ ∧ ∫ η, ‖G η‖ * (1 + ‖η‖) ∂μ ≤ m ∧ ∫ η, ‖G η‖ * ‖η‖ ^ 2 ∂μ ≤ n ∧ ∀ x, g x = ∫ η, G η * ph ⟪η, x⟫_ℝ ∂μ
```

### `PhyslibColdAtoms.Scattering.WaveSum.zero`

```lean
theorem PhyslibColdAtoms.Scattering.WaveSum.zero.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
  PhyslibColdAtoms.Scattering.WaveSum (fun x => 0) m n
```

Hypotheses:

- `hm : 0 ≤ m`
- `hn : 0 ≤ n`

### `PhyslibColdAtoms.Scattering.integral_waves`

The sums in the other order.

```lean
theorem PhyslibColdAtoms.Scattering.integral_waves.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {μ : MeasureTheory.Measure S} [MeasureTheory.SFinite μ] {G : S → ℂ}
  (hG : MeasureTheory.Integrable G μ) {K : S → S} (mK : Measurable K) {q : S → ℂ}
  (hq : MeasureTheory.Integrable q MeasureTheory.volume) :
  MeasureTheory.Integrable
      (fun η => G η * ∫ (y : S), PhyslibQuantumMechanics.Bragg.ph (inner ℝ η (K y)) * q y) μ ∧
    ∫ (y : S), (∫ (η : S), G η * PhyslibQuantumMechanics.Bragg.ph (inner ℝ η (K y)) ∂μ) * q y =
      ∫ (η : S), G η * ∫ (y : S), PhyslibQuantumMechanics.Bragg.ph (inner ℝ η (K y)) * q y ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[MeasureTheory.SFinite μ]`
- `hG : MeasureTheory.Integrable G μ`
- `mK : Measurable K`
- `hq : MeasureTheory.Integrable q MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.norm_placeGap_le_rate`

**How far the place is from the one given by the momentum**: the rate. `θ` is the phase of the packet, which changes by nearly `⟨η, u⟩` when the momentum changes by `η/T`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_placeGap_le_rate.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {u v : S → S}
  {θ : S → ℝ} {g : S → ℂ} (tg : PhyslibColdAtoms.Scattering.Tame g) {m n : ℝ}
  (hg : PhyslibColdAtoms.Scattering.WaveSum g m n) (mθ : Measurable θ) (mu : Measurable u)
  {T r b lam V : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hb : 0 ≤ b)
  (hθ :
    ∀ (η κ : S), |θ κ - θ (κ - T⁻¹ • η) - inner ℝ η (u κ)| ≤ (r * ‖η‖ ^ 2 + b * ‖η‖ * ‖v κ‖) / T)
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hf : PhyslibColdAtoms.Scattering.Steady T lam f)
  (hv : PhyslibColdAtoms.Scattering.Spread v V f) :
  ‖(PhyslibColdAtoms.Scattering.placeGap g u T θ) f‖ ≤ m * (lam + b * V / T) + n * (r * ‖f‖ / T)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `tg : PhyslibColdAtoms.Scattering.Tame g`
- `hg : PhyslibColdAtoms.Scattering.WaveSum g m n`
- `mθ : Measurable θ`
- `mu : Measurable u`
- `hT : 0 < T`
- `hr : 0 ≤ r`
- `hb : 0 ≤ b`
- `hθ : ∀ (η κ : S), |θ κ - θ (κ - T⁻¹ • η) - inner ℝ η (u κ)| ≤ (r * ‖η‖ ^ 2 + b * ‖η‖ * ‖v κ‖) / T`
- `hf : PhyslibColdAtoms.Scattering.Steady T lam f`
- `hv : PhyslibColdAtoms.Scattering.Spread v V f`

## D. A pulse without Grönwall's lemma

### `PhyslibColdAtoms.Scattering.Steady.mono`

```lean
theorem PhyslibColdAtoms.Scattering.Steady.mono.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {T lam lam' : ℝ} {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Steady T lam f) (hl : lam ≤ lam') :
  PhyslibColdAtoms.Scattering.Steady T lam' f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : PhyslibColdAtoms.Scattering.Steady T lam f`
- `hl : lam ≤ lam'`

### `PhyslibColdAtoms.Scattering.Lasers.Slopes`

**The velocities of an atom** in its states, with a bound `r` of what the second order of the energy adds.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Slopes.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {ι : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (v : ι → S → S) (r : ℝ) : Prop
```

Definition:

```lean
structure Lasers.Slopes (L : Lasers ι S) (v : ι → S → S) (r : ℝ) : Prop where
  meas : ∀ i, Measurable (v i)
  slope : ∀ i η κ, |L.energy i κ - L.energy i (κ - η) - ⟪η, v i κ⟫_ℝ| ≤ r * ‖η‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.placeGap_phase`

```lean
theorem PhyslibColdAtoms.Scattering.placeGap_phase.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (tg : PhyslibColdAtoms.Scattering.Tame g) {u : S → S} (mu : Measurable u) (T : ℝ) {θ θ' : S → ℝ}
  (mθ : Measurable θ) (mθ' : Measurable θ') (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.placeGap g u T θ)
        ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ' κ)) f)‖ =
    ‖(PhyslibColdAtoms.Scattering.placeGap g u T fun κ => θ κ + θ' κ) f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `tg : PhyslibColdAtoms.Scattering.Tame g`
- `mu : Measurable u`
- `mθ : Measurable θ`
- `mθ' : Measurable θ'`

### `PhyslibColdAtoms.Scattering.sizeOf₂_le_of_forall`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_le_of_forall.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {e : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} {c : ℝ} (hc : 0 ≤ c)
  (h : ∀ (i : ι), ‖e i‖ ≤ c) : PhyslibColdAtoms.Scattering.sizeOf₂ e ≤ √↑(Fintype.card ι) * c
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hc : 0 ≤ c`
- `h : ∀ (i : ι), ‖e i‖ ≤ c`

### `PhyslibColdAtoms.Scattering.Lasers.Rated`

What the lasers and the packets have to be like for a rate: `a` is the sum of all strengths that act on one state, the beams are sums of plane waves, and `r` is the second order
of the energies.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Rated.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {ι : Type u_2} [Fintype ι]
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (v : ι → S → S) (a m n r : ℝ) : Prop
```

Definition:

```lean
structure Lasers.Rated (L : Lasers ι S) (v : ι → S → S) (a m n r : ℝ) : Prop where
  row : ∀ i s, ∑ k, ‖L.strength i k s‖ ≤ a
  waves : ∀ i k, WaveSum (L.profile i k) m n
  slopes : L.Slopes v r
  r_nonneg : 0 ≤ r
```

### `PhyslibColdAtoms.Scattering.Sloped`

The matrices of a pulse have entries of at most `1`, with a slope of at most `ℓ` in the momentum.

```lean
structure PhyslibColdAtoms.Scattering.Sloped.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S] {ι : Type u_2}
  (W : ℝ → S → Matrix ι ι ℂ) (s₀ s₁ ℓ : ℝ) : Prop
```

Definition:

```lean
structure Sloped (W : ℝ → S → Matrix ι ι ℂ) (s₀ s₁ ℓ : ℝ) : Prop where
  le_one : ∀ s ∈ Icc s₀ s₁, ∀ κ i j, ‖W s κ i j‖ ≤ 1
  slope : ∀ s ∈ Icc s₀ s₁, ∀ κ κ' i j, ‖W s κ i j - W s κ' i j‖ ≤ ℓ * ‖κ - κ'‖
  nonneg : 0 ≤ ℓ
```

### `PhyslibColdAtoms.Scattering.placeRate`

**How well the momentum gives the place** in the residual of the equation of motion, for a flight `T`: `lam` says how much the packets change over a momentum `1/T`,
`ℓ` is the slope of the pulse, `N` the size of the packets, `V` their velocity in the mean square and `τ` the time during which they fly within the pulses.

```lean
def PhyslibColdAtoms.Scattering.placeRate (m n r N V τ ℓ T lam : ℝ) : ℝ
```

Definition:

```lean
noncomputable def placeRate (m n r N V τ ℓ T lam : ℝ) : ℝ := m * (lam + (ℓ * N + τ * V) / T) + n * (2 * r * N / T)
```

### `PhyslibColdAtoms.Scattering.Lasers.Moves.branches_le`

**A pulse after a flight of the time `T`**, with the rate at which the places follow from the momenta. The atom may be at several places `b`, each with the packet `x b` in the state `j b`.
The error grows only in proportion to the time, since real lasers don't make atoms.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.branches_le.{u_1, u_2, u_3} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] {β : Type u_3} [Fintype β] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {v : ι → S → S} {a m n r : ℝ}
  (hL : L.Regular A B) (hA : 0 ≤ A) (hH : L.Hermitian) (hR : L.Rated v a m n r) {T τ : ℝ}
  (hT : 0 < T) (hτ : τ ≤ T) {Θ : β → S → ℝ} (cΘ : ∀ (b : β), Measurable (Θ b)) {u : β → S → S}
  (cu : ∀ (b : β), Measurable (u b))
  (hΘ : ∀ (b : β) (η κ : S), |Θ b κ - Θ b (κ - T⁻¹ • η) - inner ℝ η (u b κ)| ≤ r * ‖η‖ ^ 2 / T)
  {s₀ s₁ : ℝ} (hs : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ) {W : β → ℝ → S → Matrix ι ι ℂ}
  (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)) {ℓ : ℝ}
  (gW : ∀ (b : β), PhyslibColdAtoms.Scattering.Sloped (W b) s₀ s₁ ℓ) {j : β → ι}
  {x : β → ↥(PhyslibColdAtoms.Scattering.Packet S)} {N lam V : ℝ} (hN : ∀ (b : β), ‖x b‖ ≤ N)
  (hx : ∀ (b : β), PhyslibColdAtoms.Scattering.Steady T lam (x b))
  (hV : ∀ (b : β) (k : ι), PhyslibColdAtoms.Scattering.Spread (v k) V (x b))
  {y : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (hy : L.Moves T s₀ s₁ y) {s : ℝ}
  (h : s ∈ Set.Icc s₀ s₁) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (y s -
        PhyslibColdAtoms.Scattering.branchSum Θ fun b =>
          PhyslibColdAtoms.Scattering.turned (W b s) (Pi.single (j b) (x b))) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y s₀ -
          PhyslibColdAtoms.Scattering.branchSum Θ fun b =>
            PhyslibColdAtoms.Scattering.turned (W b s₀) (Pi.single (j b) (x b))) +
      (s - s₀) *
        (√↑(Fintype.card ι) *
          (↑(Fintype.card β) * (a * PhyslibColdAtoms.Scattering.placeRate m n r N V τ ℓ T lam)))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hH : L.Hermitian`
- `hR : L.Rated v a m n r`
- `hT : 0 < T`
- `hτ : τ ≤ T`
- `cΘ : ∀ (b : β), Measurable (Θ b)`
- `cu : ∀ (b : β), Measurable (u b)`
- `hΘ : ∀ (b : β) (η κ : S), |Θ b κ - Θ b (κ - T⁻¹ • η) - inner ℝ η (u b κ)| ≤ r * ‖η‖ ^ 2 / T`
- `hs : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `gW : ∀ (b : β), PhyslibColdAtoms.Scattering.Sloped (W b) s₀ s₁ ℓ`
- `hN : ∀ (b : β), ‖x b‖ ≤ N`
- `hx : ∀ (b : β), PhyslibColdAtoms.Scattering.Steady T lam (x b)`
- `hV : ∀ (b : β) (k : ι), PhyslibColdAtoms.Scattering.Spread (v k) V (x b)`
- `hy : L.Moves T s₀ s₁ y`
- `h : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.placeRate_mono`

```lean
theorem PhyslibColdAtoms.Scattering.placeRate_mono {m n r N V τ ℓ ℓ' ℓ'' t lam lam' T : ℝ} (m0 : 0 ≤ m)
  (n0 : 0 ≤ n) (r0 : 0 ≤ r) (N0 : 0 ≤ N) (V0 : 0 ≤ V) (τ0 : 0 ≤ τ) (h0' : 0 ≤ ℓ') (ht : 0 < t)
  (hT : t ≤ T) (hl : lam' ≤ lam + ℓ * N / t) (hℓ : ℓ + ℓ' ≤ ℓ'') :
  PhyslibColdAtoms.Scattering.placeRate m n r N V τ ℓ' T lam' ≤
    PhyslibColdAtoms.Scattering.placeRate m n r N V τ ℓ'' t lam
```

Hypotheses:

- `m0 : 0 ≤ m`
- `n0 : 0 ≤ n`
- `r0 : 0 ≤ r`
- `N0 : 0 ≤ N`
- `V0 : 0 ≤ V`
- `τ0 : 0 ≤ τ`
- `h0' : 0 ≤ ℓ'`
- `ht : 0 < t`
- `hT : t ≤ T`
- `hl : lam' ≤ lam + ℓ * N / t`
- `hℓ : ℓ + ℓ' ≤ ℓ''`

### `PhyslibColdAtoms.Scattering.two_pulses_le`

**Two pulses with a flight of the time `t` before each of them**: how far the atom is from the sum over its paths. `d` is how far it is from its final momenta when the first pulse
begins. All the rest falls with the time of flight as `placeRate` does.

```lean
theorem PhyslibColdAtoms.Scattering.two_pulses_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {v : ι → S → S}
  {a m n r : ℝ} {L' : PhyslibColdAtoms.Scattering.Lasers ι S} (hA : 0 ≤ A) (hL : L.Regular A B)
  (hL' : L'.Regular A B) (hH : L.Hermitian) (hH' : L'.Hermitian) (hR : L.Rated v a m n r)
  (hR' : L'.Rated v a m n r) {t τ : ℝ} (ht : 0 < t) (hτ : τ ≤ t) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁)
  (hs' : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ) (hr' : ∀ s ∈ Set.Icc r₀ r₁, |s| ≤ τ)
  {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j))
  (W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
  (hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c))
  (W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1) {ℓ ℓ' : ℝ}
  (gW : ∀ (j : ι), PhyslibColdAtoms.Scattering.Sloped (W j) s₀ s₁ ℓ)
  (gW' : ∀ (c : ι × ι), PhyslibColdAtoms.Scattering.Sloped (W' c) r₀ r₁ ℓ')
  {f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} {N lam V : ℝ} (hN : ∀ (i : ι), ‖f i‖ ≤ N)
  (hx : ∀ (i : ι), PhyslibColdAtoms.Scattering.Steady t lam (f i))
  (hV : ∀ (i k : ι), PhyslibColdAtoms.Scattering.Spread (v k) V (f i))
  {y z : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (hy : L.Moves t s₀ s₁ y) {d : ℝ}
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (y s₀ - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph (-(t * L.energy i κ)))
            (f i)) ≤
      d)
  (hz : L'.Moves (2 * t) r₀ r₁ z)
  (flight :
    ∀ (i : ι),
      z r₀ i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(t * L.energy i κ)))
          (y s₁ i))
  {ρ : ℝ} (hρ : ρ ∈ Set.Icc r₀ r₁) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (z ρ - fun i =>
        ∑ c,
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph (-(t * (L.energy c.1 κ + L.energy c.2 κ))))
            (PhyslibColdAtoms.Scattering.pathPart (fun j => W j s₁) (fun c => W' c ρ) f i c)) ≤
    d +
      √↑(Fintype.card ι) * (↑(Fintype.card ι) * (s₁ - s₀) + ↑(Fintype.card ι) ^ 2 * (r₁ - r₀)) *
        (a * PhyslibColdAtoms.Scattering.placeRate m n r N V τ (ℓ + ℓ') t lam)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hA : 0 ≤ A`
- `hL : L.Regular A B`
- `hL' : L'.Regular A B`
- `hH : L.Hermitian`
- `hH' : L'.Hermitian`
- `hR : L.Rated v a m n r`
- `hR' : L'.Rated v a m n r`
- `ht : 0 < t`
- `hτ : τ ≤ t`
- `hs : s₀ ≤ s₁`
- `hs' : ∀ s ∈ Set.Icc s₀ s₁, |s| ≤ τ`
- `hr' : ∀ s ∈ Set.Icc r₀ r₁, |s| ≤ τ`
- `hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j)`
- `W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1`
- `hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)`
- `W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1`
- `gW : ∀ (j : ι), PhyslibColdAtoms.Scattering.Sloped (W j) s₀ s₁ ℓ`
- `gW' : ∀ (c : ι × ι), PhyslibColdAtoms.Scattering.Sloped (W' c) r₀ r₁ ℓ'`
- `hN : ∀ (i : ι), ‖f i‖ ≤ N`
- `hx : ∀ (i : ι), PhyslibColdAtoms.Scattering.Steady t lam (f i)`
- `hV : ∀ (i k : ι), PhyslibColdAtoms.Scattering.Spread (v k) V (f i)`
- `hy : L.Moves t s₀ s₁ y`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (y s₀ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * L.energy i κ))) (f i)) ≤ d`
- `hz : L'.Moves (2 * t) r₀ r₁ z`
- `flight : ∀ (i : ι), z r₀ i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * L.energy i κ))) (y s₁ i)`
- `hρ : ρ ∈ Set.Icc r₀ r₁`
