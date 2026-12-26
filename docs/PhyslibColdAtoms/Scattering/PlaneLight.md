# The light as a sum of plane waves

Module `PhyslibColdAtoms.Scattering.PlaneLight`, source [`PhyslibColdAtoms/Scattering/PlaneLight.lean`](../../../PhyslibColdAtoms/Scattering/PlaneLight.lean).

## Overview

After a flight of a given time the place of an atom follows from its momentum only up to an error. To bound this error the profile of a laser beam is written as a sum of plane waves (`WaveSum`). This file does so for all lasers of an atom in the field of the light, with the same bounds for every phase of the splitting pulse.

## Key results

* `Planar` : lasers that are bounded sums of plane waves, with the same bounds for all their settings.
* `planar_light` : the lasers of the whole atom are.
* `FieldModes.planar_around`, `FieldModes.planar_levels` : so are the couplings among the excited states, the states with photons and the further levels.

## Hypotheses

The field of the beam, the root of its profile, is a sum of plane waves. The number of states is finite.

## A. Lasers that are sums of plane waves

### `PhyslibColdAtoms.Scattering.waveSum_one`

The same strength everywhere is a plane wave, that with the wave vector zero.

```lean
theorem PhyslibColdAtoms.Scattering.waveSum_one.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {m n : ℝ}
  (hm : 1 ≤ m) (hn : 0 ≤ n) : PhyslibColdAtoms.Scattering.WaveSum (fun x => 1) m n
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : 1 ≤ m`
- `hn : 0 ≤ n`

### `PhyslibColdAtoms.Scattering.Planar`

**Lasers with any choice `φ` of their settings that are bounded sums of plane waves**, with the same bounds for all settings.

```lean
def PhyslibColdAtoms.Scattering.Planar.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {ι : Type u_2} {Φ : Type u_3}
  (L : Φ → PhyslibColdAtoms.Scattering.Lasers ι S) : Prop
```

Definition:

```lean
def Planar (L : Φ → Lasers ι S) : Prop := (∃ M, ∀ φ i j s, ‖(L φ).strength i j s‖ ≤ M) ∧ ∃ m n, ∀ φ i j, WaveSum ((L φ).profile i j) m n
```

### `PhyslibColdAtoms.Scattering.WaveSum.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.WaveSum.nonneg.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {g : S → ℂ} {m n : ℝ}
  (h : PhyslibColdAtoms.Scattering.WaveSum g m n) : 0 ≤ m ∧ 0 ≤ n
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.WaveSum g m n`

### `PhyslibColdAtoms.Scattering.Planar.side`

```lean
theorem PhyslibColdAtoms.Scattering.Planar.side.{u_1, u_3, u_4, u_5} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {Φ : Type u_3} {ε₁ : Type u_4} {ε₂ : Type u_5}
  {P : Φ → PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : Φ → PhyslibColdAtoms.Scattering.Lasers ε₂ S} (hP : PhyslibColdAtoms.Scattering.Planar P)
  (hQ : PhyslibColdAtoms.Scattering.Planar Q) :
  PhyslibColdAtoms.Scattering.Planar fun φ => (P φ).side (Q φ)
```

Hypotheses:

- `hP : PhyslibColdAtoms.Scattering.Planar P`
- `hQ : PhyslibColdAtoms.Scattering.Planar Q`

### `PhyslibColdAtoms.Scattering.exists_window_le`

A bounded strength that is on for some time.

```lean
theorem PhyslibColdAtoms.Scattering.exists_window_le {p : ℝ → ℝ} (cp : Continuous p) (T : ℝ) :
  ∃ C, 0 ≤ C ∧ ∀ (s₀ s : ℝ), ‖↑(if s ∈ Set.Ico s₀ (s₀ + T) then p (s - s₀) else 0)‖ ≤ C
```

Hypotheses:

- `cp : Continuous p`

### `PhyslibColdAtoms.Scattering.Planar.withFar`

```lean
theorem PhyslibColdAtoms.Scattering.Planar.withFar.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {ι : Type u_2} {Φ : Type u_3}
  {L : Φ → PhyslibColdAtoms.Scattering.Lasers ι S} (hL : PhyslibColdAtoms.Scattering.Planar L)
  {C : Φ → ι → ι → ℂ} {c : ℝ} (hC : ∀ (φ : Φ) (i j : ι), ‖C φ i j‖ ≤ c) {p : ℝ → ℝ}
  (cp : Continuous p) (s₀ T : ℝ) {h : S → ℝ} {m n : ℝ}
  (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m n) :
  PhyslibColdAtoms.Scattering.Planar fun φ => (L φ).withFar (C φ) p s₀ T h
```

Hypotheses:

- `hL : PhyslibColdAtoms.Scattering.Planar L`
- `hC : ∀ (φ : Φ) (i j : ι), ‖C φ i j‖ ≤ c`
- `cp : Continuous p`
- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m n`

## B. The light

### `PhyslibColdAtoms.Scattering.waveSum_ite`

The profile of a beam, or one where only the modes act.

```lean
theorem PhyslibColdAtoms.Scattering.waveSum_ite {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {m n : ℝ}
  (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m n) (c : Prop) [Decidable c] :
  PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(if c then h v else 1)) (max 1 m) (max 0 n)
```

Hypotheses:

- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m n`

### `PhyslibColdAtoms.Scattering.planar_light`

**The lasers of the whole atom are sums of plane waves**, if the profile of the field and all that couples the excited states are.

```lean
theorem PhyslibColdAtoms.Scattering.planar_light {ρ ε Φ : Type}
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ : Φ → ℝ} {φ₂ T s₀ : ℝ}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q : Φ → PhyslibColdAtoms.Scattering.Lasers ε PhyslibColdAtoms.Scattering.Space3}
  (hQ : PhyslibColdAtoms.Scattering.Planar Q) (r : ρ → ℤ) (m : ε → Option ℤ)
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {m₀ n₀ : ℝ}
  (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀) :
  PhyslibColdAtoms.Scattering.Planar fun φ =>
    PhyslibColdAtoms.Scattering.lightLasers F (φ₁ φ) φ₂ E (Q φ) r m T s₀ h
```

Hypotheses:

- `hQ : PhyslibColdAtoms.Scattering.Planar Q`
- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀`

### `PhyslibColdAtoms.Scattering.FieldModes.exists_emit_le`

The couplings to the modes are bounded.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.exists_emit_le {K : Type} [Fintype K] [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (N : ℕ) :
  ∃ Q, 0 ≤ Q ∧ ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n n'‖ ≤ Q
```

### `PhyslibColdAtoms.Scattering.FieldModes.planar_around_all`

The same for many fields and photon momenta at once, if the couplings to the modes have one bound `Q`.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.planar_around_all {K X Γ Φ : Type} {N : ℕ}
  {F : PhyslibColdAtoms.Scattering.LightFields} [Fintype K] [DecidableEq K] (x : X → ℤ) (γ : Γ → ℤ)
  {φ₁ : Φ → ℝ} {φ₂ T s₀ D : ℝ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : Φ → PhyslibColdAtoms.Scattering.Space3}
  {M : Φ → PhyslibColdAtoms.Scattering.FieldModes K} {Q : ℝ} (Q0 : 0 ≤ Q)
  (hQ : ∀ (φ : Φ) (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖(M φ).emit n n'‖ ≤ Q)
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {m₀ n₀ : ℝ}
  (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀) :
  PhyslibColdAtoms.Scattering.Planar fun φ =>
    PhyslibColdAtoms.Scattering.FieldModes.around x γ (M φ) F (φ₁ φ) φ₂ T s₀ h A (photon φ) D
```

Hypotheses:

- `Q0 : 0 ≤ Q`
- `hQ : ∀ (φ : Φ) (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖(M φ).emit n n'‖ ≤ Q`
- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀`

### `PhyslibColdAtoms.Scattering.FieldModes.planar_around`

So is all that couples the excited states and what they go on to.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.planar_around {K X Γ Φ : Type} {N : ℕ}
  {F : PhyslibColdAtoms.Scattering.LightFields} [Fintype K] [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (x : X → ℤ) (γ : Γ → ℤ) {φ₁ : Φ → ℝ}
  {φ₂ T s₀ D : ℝ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {m₀ n₀ : ℝ} (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀) :
  PhyslibColdAtoms.Scattering.Planar fun φ =>
    PhyslibColdAtoms.Scattering.FieldModes.around x γ M F (φ₁ φ) φ₂ T s₀ h A photon D
```

Hypotheses:

- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀`

### `PhyslibColdAtoms.Scattering.FieldModes.planar_levels_all`

The same for many fields at once.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.planar_levels_all {K J Φ : Type} {N : ℕ}
  {F : PhyslibColdAtoms.Scattering.LightFields} [Fintype K] [DecidableEq K]
  (level : J → PhyslibColdAtoms.Scattering.Level K N) {φ₁ ω : Φ → ℝ} {φ₂ T s₀ D : ℝ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {photon : Φ → PhyslibColdAtoms.Scattering.Space3}
  {M : Φ → PhyslibColdAtoms.Scattering.FieldModes K} {Q : ℝ} (Q0 : 0 ≤ Q)
  (hQ : ∀ (φ : Φ) (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖(M φ).emit n n'‖ ≤ Q)
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {m₀ n₀ : ℝ}
  (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀) :
  PhyslibColdAtoms.Scattering.Planar fun φ =>
    (M φ).levels level F (φ₁ φ) φ₂ T s₀ h A (photon φ) D (ω φ)
```

Hypotheses:

- `Q0 : 0 ≤ Q`
- `hQ : ∀ (φ : Φ) (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖(M φ).emit n n'‖ ≤ Q`
- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀`

### `PhyslibColdAtoms.Scattering.FieldModes.planar_levels`

And all that couples the further levels, for any frequencies `ω` of the light.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.planar_levels {K J Φ : Type} {N : ℕ}
  {F : PhyslibColdAtoms.Scattering.LightFields} [Fintype K] [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (level : J → PhyslibColdAtoms.Scattering.Level K N)
  {φ₁ ω : Φ → ℝ} {φ₂ T s₀ D : ℝ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {m₀ n₀ : ℝ} (hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀) :
  PhyslibColdAtoms.Scattering.Planar fun φ => M.levels level F (φ₁ φ) φ₂ T s₀ h A photon D (ω φ)
```

Hypotheses:

- `hh : PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑(h v)) m₀ n₀`
