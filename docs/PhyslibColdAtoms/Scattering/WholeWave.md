# The counts of the selected momenta don't notice the other atoms

Module `PhyslibColdAtoms.Scattering.WholeWave`, source [`PhyslibColdAtoms/Scattering/WholeWave.lean`](../../../PhyslibColdAtoms/Scattering/WholeWave.lean).

## Overview

The theorems on real pulses follow the part of a pair with the selected momenta. Most pairs of a trial are elsewhere: atoms that didn't scatter, or that scattered in other directions. The same pulses act on them. This file proves
that after long flights they add nothing to the counts of the selected momenta, on any rung, for all wanders of the laser phases at once.

## Key results

* `UniformBeams` : the four beams are uniformly continuous. `BeamProfile.uniformContinuous_gaussian` : Gaussian beams are.
* `KeepsWindows` : flights that keep every smooth window of offsets, whatever the lasers are.
* `KeepsWindows.rest_out`, `eventually_rest_out` : **atoms that start outside a compact set of offsets give no counts in it**, up to any small number.
* `eventually_counts_near` : the counts of the whole pair and of its selected part come as close as we like.
* `eventually_counts_ge` : at least nine tenths of the selected part are counted.

## Hypotheses

Those of `Sequence`, and uniformly continuous beams. The rest of the wave settles to fixed momenta, up to phases. This is a limit for long flights, with no rate.

### `PhyslibColdAtoms.Scattering.BeamProfile.uniformContinuous_gaussian`

**A Gaussian beam is uniformly continuous.**

```lean
theorem PhyslibColdAtoms.Scattering.BeamProfile.uniformContinuous_gaussian
  (κ₀ : PhyslibColdAtoms.Scattering.Space3) {b : ℝ} (hb : b ≠ 0) :
  UniformContinuous (PhyslibColdAtoms.Scattering.BeamProfile.gaussian κ₀ b).strength
```

Hypotheses:

- `hb : b ≠ 0`

### `PhyslibColdAtoms.Scattering.mult_swap`

```lean
theorem PhyslibColdAtoms.Scattering.mult_swap.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S] {m m' : S → ℂ}
  (h : PhyslibColdAtoms.Scattering.Tame m) (h' : PhyslibColdAtoms.Scattering.Tame m')
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult m) ((PhyslibColdAtoms.Scattering.mult m') f) =
    (PhyslibColdAtoms.Scattering.mult m') ((PhyslibColdAtoms.Scattering.mult m) f)
```

Hypotheses:

- `[BorelSpace S]`
- `[FiniteDimensional ℝ S]`
- `h : PhyslibColdAtoms.Scattering.Tame m`
- `h' : PhyslibColdAtoms.Scattering.Tame m'`

### `PhyslibColdAtoms.Scattering.UniformBeams`

The beams of both atoms are uniformly continuous.

```lean
structure PhyslibColdAtoms.Scattering.UniformBeams (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) : Prop
```

Definition:

```lean
structure UniformBeams (A₁ A₂ : FlyingAtom) : Prop where
  mirror₁ : UniformContinuous A₁.mirrorBeam.strength
  mirror₂ : UniformContinuous A₂.mirrorBeam.strength
  split₁ : UniformContinuous A₁.splitBeam.strength
  split₂ : UniformContinuous A₂.splitBeam.strength
```

### `PhyslibColdAtoms.Scattering.uniform_pair_profile`

The profile of a pair of beams.

```lean
theorem PhyslibColdAtoms.Scattering.uniform_pair_profile {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {L₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (h₁ : ∀ (i j : Fin 2 ⊕ ρ₁), UniformContinuous (L₁.profile i j))
  (h₂ : ∀ (i j : Fin 2 ⊕ ρ₂), UniformContinuous (L₂.profile i j))
  (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  UniformContinuous ((PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).profile i j)
```

Hypotheses:

- `h₁ : ∀ (i j : Fin 2 ⊕ ρ₁), UniformContinuous (L₁.profile i j)`
- `h₂ : ∀ (i j : Fin 2 ⊕ ρ₂), UniformContinuous (L₂.profile i j)`

### `PhyslibColdAtoms.Scattering.uniform_profile`

```lean
theorem PhyslibColdAtoms.Scattering.uniform_profile {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : UniformContinuous g) (c : ℝ) : UniformContinuous fun v => ↑(g (c • v))
```

Hypotheses:

- `h : UniformContinuous g`

### `PhyslibColdAtoms.Scattering.window_two_le`

A smooth window during two pulses and the free flight between them.

```lean
theorem PhyslibColdAtoms.Scattering.window_two_le.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {h : S → ℂ} (th : PhyslibColdAtoms.Scattering.Tame h) {E : ι → S → ℝ}
  (mE : ∀ (j : ι), Measurable (E j)) {x y x' y' : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  {ε : ℝ} (e0 : 0 ≤ ε)
  (k1 :
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (y i)) ≤
      (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x i)) +
        ε / 2 * PhyslibColdAtoms.Scattering.sizeOf₂ x)
  (k2 :
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (y' i)) ≤
      (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x' i)) +
        ε / 2 * PhyslibColdAtoms.Scattering.sizeOf₂ x')
  (s : PhyslibColdAtoms.Scattering.sizeOf₂ y ≤ PhyslibColdAtoms.Scattering.sizeOf₂ x)
  (free :
    ∀ (j : ι),
      x' j =
        (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (E j κ))
          (y j)) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (y' i)) ≤
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x i)) +
      ε * PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `th : PhyslibColdAtoms.Scattering.Tame h`
- `mE : ∀ (j : ι), Measurable (E j)`
- `e0 : 0 ≤ ε`
- `k1 : (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (y i)) ≤ (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x i)) + ε / 2 * PhyslibColdAtoms.Scattering.sizeOf₂ x`
- `k2 : (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (y' i)) ≤ (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x' i)) + ε / 2 * PhyslibColdAtoms.Scattering.sizeOf₂ x'`
- `s : PhyslibColdAtoms.Scattering.sizeOf₂ y ≤ PhyslibColdAtoms.Scattering.sizeOf₂ x`
- `free : ∀ (j : ι), x' j = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (E j κ)) (y j)`

### `PhyslibColdAtoms.Scattering.mirror_profile_uniform`

```lean
theorem PhyslibColdAtoms.Scattering.mirror_profile_uniform {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (ϑ₁ ϑ₂ : ℝ → ℝ)
  (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  UniformContinuous
    ((PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorSwept r₁ ϑ₁) (A₂.mirrorSwept r₂ ϑ₂)).profile
      i j)
```

Hypotheses:

- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`

### `PhyslibColdAtoms.Scattering.split_profile_uniform`

```lean
theorem PhyslibColdAtoms.Scattering.split_profile_uniform {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (φ₁ φ₂ : ℝ) (ϑ₁ ϑ₂ : ℝ → ℝ)
  (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  UniformContinuous
    ((PhyslibColdAtoms.Scattering.pairLasers (A₁.splitSwept r₁ φ₁ ϑ₁)
          (A₂.splitSwept r₂ φ₂ ϑ₂)).profile
      i j)
```

Hypotheses:

- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`

### `PhyslibColdAtoms.Scattering.eventually_window_family`

A family of lasers with the same beams and the same bounds.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_window_family.{u_1, u_2, u_3} {S : Type u_1} {ι : Type u_2}
  {α : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] [Fintype ι] {h : S → ℂ}
  (wh : PhyslibColdAtoms.Scattering.Window h) {F : α → PhyslibColdAtoms.Scattering.Lasers ι S}
  (w₀ : α) (e : ∀ (w : α), (F w).profile = (F w₀).profile)
  (uG : ∀ (i j : ι), UniformContinuous ((F w₀).profile i j)) {M B : ℝ} (M0 : 0 ≤ M)
  (reg : ∀ (w : α), (F w).Regular M B) (H : ∀ (w : α), (F w).Hermitian) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (T : ℝ) in Filter.atTop,
    ∀ (w : α) (a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)),
      (F w).Moves T s₀ s₁ a →
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
            (PhyslibColdAtoms.Scattering.mult h) (a s₁ i)) ≤
          (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
              (PhyslibColdAtoms.Scattering.mult h) (a s₀ i)) +
            ε * PhyslibColdAtoms.Scattering.sizeOf₂ (a s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `wh : PhyslibColdAtoms.Scattering.Window h`
- `e : ∀ (w : α), (F w).profile = (F w₀).profile`
- `uG : ∀ (i j : ι), UniformContinuous ((F w₀).profile i j)`
- `M0 : 0 ≤ M`
- `reg : ∀ (w : α), (F w).Regular M B`
- `H : ∀ (w : α), (F w).Hermitian`
- `hs : s₀ ≤ s₁`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.pair_profile_congr`

```lean
theorem PhyslibColdAtoms.Scattering.pair_profile_congr {ρ₁ ρ₂ : Type} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {L₁ L₁' : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {L₂ L₂' : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (h₁ : L₁.profile = L₁'.profile) (h₂ : L₂.profile = L₂'.profile) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).profile =
    (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').profile
```

Hypotheses:

- `h₁ : L₁.profile = L₁'.profile`
- `h₂ : L₂.profile = L₂'.profile`

### `PhyslibColdAtoms.Scattering.eventually_window_mirror`

The mirror pulses, for all wanders at once.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_window_mirror {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ)
  {h :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  (wh : PhyslibColdAtoms.Scattering.Window h) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (T : ℝ) in Filter.atTop,
    ∀ (W : PhyslibColdAtoms.Scattering.Wander)
      (a :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))),
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorSwept r₁ W.mirror₁)
              (A₂.mirrorSwept r₂ W.mirror₂)).Moves
          T 0 σ a →
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
            (PhyslibColdAtoms.Scattering.mult h) (a σ i)) ≤
          (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
              (PhyslibColdAtoms.Scattering.mult h) (a 0 i)) +
            ε * PhyslibColdAtoms.Scattering.sizeOf₂ (a 0)
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `wh : PhyslibColdAtoms.Scattering.Window h`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_window_split`

The splitting pulses, for all wanders at once.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_window_split {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K ρ₀ ρ' : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (R0 : ρ₀ ≤ ρ')
  {h :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  (wh : PhyslibColdAtoms.Scattering.Window h) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (T : ℝ) in Filter.atTop,
    ∀ (W : PhyslibColdAtoms.Scattering.Wander)
      (b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))),
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitSwept r₁ φ₁ W.split₁)
              (A₂.splitSwept r₂ φ₂ W.split₂)).Moves
          T ρ₀ ρ' b →
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
            (PhyslibColdAtoms.Scattering.mult h) (b ρ' i)) ≤
          (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
              (PhyslibColdAtoms.Scattering.mult h) (b ρ₀ i)) +
            ε * PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ₀)
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `R0 : ρ₀ ≤ ρ'`
- `wh : PhyslibColdAtoms.Scattering.Window h`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_window_flight`

A smooth window during a whole flight: the atoms in it don't become more, up to any small part of the whole.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_window_flight {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ')
  {h :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  (wh : PhyslibColdAtoms.Scattering.Window h) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {W : PhyslibColdAtoms.Scattering.Wander}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
            (PhyslibColdAtoms.Scattering.mult h) (b ρ' i)) ≤
          (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
              (PhyslibColdAtoms.Scattering.mult h) (a 0 i)) +
            ε * PhyslibColdAtoms.Scattering.sizeOf₂ (a 0)
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `wh : PhyslibColdAtoms.Scattering.Window h`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.start_window_le`

A start that is mostly the packets `R`, up to phases, in a smooth window that leaves little of `R`.

```lean
theorem PhyslibColdAtoms.Scattering.start_window_le.{u_1} {ι : Type u_1} [Fintype ι]
  {h :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  (th : PhyslibColdAtoms.Scattering.Tame h)
  (h2 :
    ∀
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      ‖h κ‖ ≤ 1)
  {x R :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ι →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (mθ : ∀ (j : ι), Measurable (θ j)) {d e : ℝ}
  (hd :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (x - fun j =>
          (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ j κ))
            (R j)) ≤
      d)
  (he :
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun j => (PhyslibColdAtoms.Scattering.mult h) (R j)) ≤ e) :
  PhyslibColdAtoms.Scattering.sizeOf₂ x ≤ d + PhyslibColdAtoms.Scattering.sizeOf₂ R ∧
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x i)) ≤
      d + e
```

Hypotheses:

- `th : PhyslibColdAtoms.Scattering.Tame h`
- `h2 : ∀ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ‖h κ‖ ≤ 1`
- `mθ : ∀ (j : ι), Measurable (θ j)`
- `hd : PhyslibColdAtoms.Scattering.sizeOf₂ (x - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ j κ)) (R j)) ≤ d`
- `he : (PhyslibColdAtoms.Scattering.sizeOf₂ fun j => (PhyslibColdAtoms.Scattering.mult h) (R j)) ≤ e`

### `PhyslibColdAtoms.Scattering.sum_countIn_le_window`

The counts in a set on which the window is 1.

```lean
theorem PhyslibColdAtoms.Scattering.sum_countIn_le_window.{u_1}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {ι : Type u_1} [Fintype ι]
  {h :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  (th : PhyslibColdAtoms.Scattering.Tame h)
  (h2 :
    ∀
      (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      ‖h κ‖ ≤ 1)
  (mD : MeasurableSet D) (h1 : ∀ κ ∈ D, h κ = 1)
  (x :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ j, PhyslibColdAtoms.Scattering.countIn D (x j) ≤
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (x i)) ^ 2
```

Hypotheses:

- `th : PhyslibColdAtoms.Scattering.Tame h`
- `h2 : ∀ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ‖h κ‖ ≤ 1`
- `mD : MeasurableSet D`
- `h1 : ∀ κ ∈ D, h κ = 1`

### `PhyslibColdAtoms.Scattering.KeepsWindows`

**Flights that keep every smooth window of offsets**: from the start `start n`, all ends `y` with `P n y` have no more atoms in the window than the start, up to as little as we like after long flights.

```lean
def PhyslibColdAtoms.Scattering.KeepsWindows.{u_1} {ι : Type u_1} [Fintype ι]
  (start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3)))
  (P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop) :
  Prop
```

Definition:

```lean
def KeepsWindows {ι : Type*} [Fintype ι] (start : ℕ → ι → Packet (Both Space3 Space3)) (P : ℕ → (ι → Packet (Both Space3 Space3)) → Prop) : Prop :=
  ∀ h : Both Space3 Space3 → ℂ, Window h → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, P n y → sizeOf₂ (fun i => mult h (y i)) ≤ sizeOf₂ (fun i => mult h (start n i)) + ε
```

### `PhyslibColdAtoms.Scattering.eventually_size_le`

A start that is the packets `R` up to phases has a bounded size.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_size_le.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {R :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      ι →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (start n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (R j)))
      Filter.atTop (nhds 0)) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ 1 + PhyslibColdAtoms.Scattering.sizeOf₂ R
```

Hypotheses:

- `mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (start n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (R j))) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.KeepsWindows.of_flights`

A loss that is a small part of the start is small.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.of_flights.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (w :
    ∀
      {h :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℂ},
      PhyslibColdAtoms.Scattering.Window h →
        ∀ {ε : ℝ},
          0 < ε →
            ∀ᶠ (n : ℕ) in Filter.atTop,
              ∀
                (y :
                  ι →
                    ↥(PhyslibColdAtoms.Scattering.Packet
                        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                          PhyslibColdAtoms.Scattering.Space3))),
                P n y →
                  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
                      (PhyslibColdAtoms.Scattering.mult h) (y i)) ≤
                    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
                        (PhyslibColdAtoms.Scattering.mult h) (start n i)) +
                      ε * PhyslibColdAtoms.Scattering.sizeOf₂ (start n))
  {N : ℝ} (N0 : 0 < N)
  (hN : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ N) :
  PhyslibColdAtoms.Scattering.KeepsWindows start P
```

Hypotheses:

- `w : ∀ {h : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3 → ℂ}, PhyslibColdAtoms.Scattering.Window h → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (y : ι → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), P n y → (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (y i)) ≤ (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => (PhyslibColdAtoms.Scattering.mult h) (start n i)) + ε * PhyslibColdAtoms.Scattering.sizeOf₂ (start n)`
- `N0 : 0 < N`
- `hN : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ N`

### `PhyslibColdAtoms.Scattering.keepsWindows_swept`

The flights in lasers whose phases wander keep every window, for all wanders at once.

```lean
theorem PhyslibColdAtoms.Scattering.keepsWindows_swept {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (φ₁ φ₂ : ℝ)
  {start :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {N : ℝ} (N0 : 0 < N)
  (hN : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ N) :
  PhyslibColdAtoms.Scattering.KeepsWindows start fun n y =>
    ∃ W a b,
      PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b ∧
        a 0 = start n ∧ b ρ' = y
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `N0 : 0 < N`
- `hN : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ N`

### `PhyslibColdAtoms.Scattering.KeepsWindows.rest_out`

**Atoms that start outside a compact set of offsets give no counts in it**, in any state, for all flights that keep the windows.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.rest_out.{u_1}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {ι : Type u_1} [Fintype ι]
  {rest :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (keep : PhyslibColdAtoms.Scattering.KeepsWindows rest P)
  {k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k) (hD : D ⊆ k) (mD : MeasurableSet D)
  {R :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hR :
    ∀ (j : ι),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∈ k → ↑↑(R j) κ = 0)
  {θ :
    ℕ →
      ι →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (rest n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (R j)))
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀
      (y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      P n y → ∑ j, PhyslibColdAtoms.Scattering.countIn D (y j) ≤ ε ^ 2
```

Hypotheses:

- `keep : PhyslibColdAtoms.Scattering.KeepsWindows rest P`
- `ck : IsCompact k`
- `hD : D ⊆ k`
- `mD : MeasurableSet D`
- `hR : ∀ (j : ι), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∈ k → ↑↑(R j) κ = 0`
- `mθ : ∀ (n : ℕ) (j : ι), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (rest n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (R j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_rest_out`

The same for all wanders of the laser phases at once.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_rest_out {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂) (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ')
  {k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k) (hD : D ⊆ k) (mD : MeasurableSet D)
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hR :
    ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∈ k → ↑↑(R j) κ = 0)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (rest n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (R j)))
      Filter.atTop (nhds 0))
  (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {W : PhyslibColdAtoms.Scattering.Wander}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ W (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
        a 0 = rest n → ∑ j, PhyslibColdAtoms.Scattering.countIn D (b ρ' j) ≤ ε ^ 2
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `ck : IsCompact k`
- `hD : D ⊆ k`
- `mD : MeasurableSet D`
- `hR : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∈ k → ↑↑(R j) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (rest n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (R j))) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.abs_countIn_add_sub_le`

Two packets that differ by one with few counts have close counts.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countIn_add_sub_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) (f g : ↥(PhyslibColdAtoms.Scattering.Packet S)) {Z ε : ℝ} (hZ : ‖f‖ ≤ Z)
  (e0 : 0 ≤ ε) (hg : PhyslibColdAtoms.Scattering.countIn D g ≤ ε ^ 2) :
  |PhyslibColdAtoms.Scattering.countIn D (f + g) - PhyslibColdAtoms.Scattering.countIn D f| ≤
    ε * (2 * Z + ε)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `hZ : ‖f‖ ≤ Z`
- `e0 : 0 ≤ ε`
- `hg : PhyslibColdAtoms.Scattering.countIn D g ≤ ε ^ 2`

### `PhyslibColdAtoms.Scattering.eventually_counts_near`

**The counts of the whole pair and of its selected part** come as close as we like after long flights.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_counts_near {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D)
  (u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂)
  {k :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (ck : IsCompact k) (hD : D ⊆ k) (mD : MeasurableSet D)
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hR :
    ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∈ k → ↑↑(R j) κ = 0)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {θ :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  (mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j))
  (settles :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Scattering.sizeOf₂
          (rest n - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ))
              (R j)))
      Filter.atTop (nhds 0))
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {Z : ℝ} (hψ : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (ψ n) ≤ Z)
  (φ₁ φ₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
      {a b a' b' :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      (d₁.both d₂).Within A₁ A₂ Y →
        PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
          PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a'
              b' →
            a 0 = PhyslibColdAtoms.Scattering.extend (ψ n) + rest n →
              a' 0 = PhyslibColdAtoms.Scattering.extend (ψ n) →
                ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
                  |PhyslibColdAtoms.Scattering.countIn D (b ρ' j) -
                        PhyslibColdAtoms.Scattering.countIn D (b' ρ' j)| ≤
                    ε
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`
- `u : PhyslibColdAtoms.Scattering.UniformBeams A₁ A₂`
- `ck : IsCompact k`
- `hD : D ⊆ k`
- `mD : MeasurableSet D`
- `hR : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∈ k → ↑↑(R j) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `mθ : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ n j)`
- `settles : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (rest n - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ n j κ)) (R j))) Filter.atTop (nhds 0)`
- `hψ : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (ψ n) ≤ Z`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_counts_ge`

**At least nine tenths of the selected part are counted**, if the pulses change the amplitudes by a part whose square is below a twentieth.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_counts_ge {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K Y σ ρ₀ ρ' : ℝ}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D) (mD : MeasurableSet D)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  (f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f)
  (off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 < 1 / 20) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hψ :
    Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖)
      Filter.atTop (nhds 0))
  (φ₁ φ₂ : ℝ) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ {d₁ d₂ : PhyslibColdAtoms.Scattering.Drift}
      {a b :
        ℝ →
          (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
            ↥(PhyslibColdAtoms.Scattering.Packet
                (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3))},
      (d₁.both d₂).Within A₁ A₂ Y →
        PhyslibColdAtoms.Scattering.SweptFlight A₁ A₂ r₁ r₂ (d₁.both d₂) (t n) σ ρ₀ ρ' φ₁ φ₂ a b →
          a 0 = PhyslibColdAtoms.Scattering.extend (ψ n) →
            9 / 10 * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 ≤
              ∑ i,
                PhyslibColdAtoms.Scattering.countIn D (b ρ' (PhyslibColdAtoms.Scattering.rung₂ i))
```

Hypotheses:

- `Q : PhyslibColdAtoms.Scattering.Sequence A₁ A₂ r₁ r₂ B X K Y σ ρ₀ ρ' D`
- `mD : MeasurableSet D`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `f0 : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ f`
- `off : PhyslibColdAtoms.Scattering.offBy B X K Y ^ 2 < 1 / 20`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hψ : Filter.Tendsto (fun n => ‖ψ n - PhyslibColdAtoms.Scattering.freeStart A₁ A₂ (t n) f‖) Filter.atTop (nhds 0)`
