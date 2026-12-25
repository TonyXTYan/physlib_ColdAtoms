# Atoms outside the selected momenta stay outside

Module `PhyslibColdAtoms.Scattering.OutsideStays`, source [`PhyslibColdAtoms/Scattering/OutsideStays.lean`](../../../PhyslibColdAtoms/Scattering/OutsideStays.lean).

## Overview

A laser pulse moves an atom between the rungs of its momentum ladder. The offset `κ` from the rung stays the same, up to the spread of momenta that the finite width of the beam allows. After a flight of the time `T` the
beam has the width of a fixed part of `T`, so this spread falls as `1/T`. This file proves it for any number of states and for all lasers with the same bounds at once, so that the lasers may differ from trial to trial.

## Key results

* `inSpace_mult_ph` : a plane wave in the momentum is a shift in space.
* `eventually_commute` : after a long flight, multiplication by a smooth function of the momentum and by a function of the place `x/T` commute, up to any small part of the whole.
* `Window` : a function of the momentum with this property. It may depend on a part of the momentum only, like that of one atom of a pair (`window_part`).
* `exists_window_part`, `exists_window` : a smooth window that is 1 on a compact set, with little more in it than on this set.
* `Lasers.Moves.window_le` : **the atoms in a smooth window of momenta don't become more** during a pulse, up to any small part of the whole.

## Hypotheses

The profiles of the beams are bounded and uniformly continuous. This is a limit for long flights, with no rate.

## A. Functions of the momentum and of the place

### `PhyslibColdAtoms.Scattering.fourier_shift`

```lean
theorem PhyslibColdAtoms.Scattering.fourier_shift.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (g : SchwartzMap S ℂ) (κ : S) :
  (FourierTransform.fourier ((SchwartzMap.compSubConstCLM ℂ (-a)) g)) κ =
    PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ a κ) * (FourierTransform.fourier g) κ
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.inSpace_mult_ph`

**A plane wave in the momentum** moves the packet in space.

```lean
theorem PhyslibColdAtoms.Scattering.inSpace_mult_ph.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (a : S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.inSpace
      ((PhyslibColdAtoms.Scattering.mult fun κ =>
          PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ a κ))
        f) =
    PhyslibColdAtoms.Scattering.shift (-a) (PhyslibColdAtoms.Scattering.inSpace f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_planeWave_place_le`

How much a function of the place `x/T` and a plane wave in the momentum fail to commute.

```lean
theorem PhyslibColdAtoms.Scattering.norm_planeWave_place_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (cg : PhyslibColdAtoms.Scattering.Tame g) (T : ℝ) (a : S) {c : ℝ}
  (hc : ∀ (x : S), ‖g (x + (2 * Real.pi / T) • a) - g x‖ ≤ c)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.atPlace g T)
          ((PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ a κ))
            f) -
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ a κ))
          ((PhyslibColdAtoms.Scattering.atPlace g T) f)‖ ≤
    c * ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cg : PhyslibColdAtoms.Scattering.Tame g`
- `hc : ∀ (x : S), ‖g (x + (2 * Real.pi / T) • a) - g x‖ ≤ c`

### `PhyslibColdAtoms.Scattering.tame_part`

A smooth function that falls off fast, of the part `p κ` of the momentum.

```lean
theorem PhyslibColdAtoms.Scattering.tame_part.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {S₁ : Type u_2} [NormedAddCommGroup S₁]
  [InnerProductSpace ℝ S₁] {p : S → S₁} (h : SchwartzMap S₁ ℂ) (cp : Continuous p) :
  PhyslibColdAtoms.Scattering.Tame fun κ => h (p κ)
```

Hypotheses:

- `[BorelSpace S]`
- `cp : Continuous p`

### `PhyslibColdAtoms.Scattering.inner_mult_planeWaves`

Multiplication by a function of a part of the momentum, as a sum of plane waves.

```lean
theorem PhyslibColdAtoms.Scattering.inner_mult_planeWaves.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {S₁ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] {p : S → S₁} {q : S₁ → S} (h : SchwartzMap S₁ ℂ) (cp : Continuous p)
  (cq : Continuous q) (hpq : ∀ (a : S₁) (κ : S), inner ℝ (q a) κ = inner ℝ a (p κ))
  (u f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  MeasureTheory.Integrable
      (fun a =>
        (FourierTransform.fourier h) a *
          inner ℂ u
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ (q a) κ))
              f))
      MeasureTheory.volume ∧
    inner ℂ u ((PhyslibColdAtoms.Scattering.mult fun κ => h (p κ)) f) =
      ∫ (a : S₁),
        (FourierTransform.fourier h) a *
          inner ℂ u
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (2 * Real.pi * inner ℝ (q a) κ))
              f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `cp : Continuous p`
- `cq : Continuous q`
- `hpq : ∀ (a : S₁) (κ : S), inner ℝ (q a) κ = inner ℝ a (p κ)`

### `PhyslibColdAtoms.Scattering.eventually_commute`

**After a long flight a part of the momentum and the place `x/T` commute**, up to any small part of the whole. The part may be the momentum of one atom of a pair.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_commute.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {S₁ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] {p : S → S₁} {q : S₁ → S} (h : SchwartzMap S₁ ℂ) (cp : Continuous p)
  (cq : Continuous q) (hpq : ∀ (a : S₁) (κ : S), inner ℝ (q a) κ = inner ℝ a (p κ)) {g : S → ℂ}
  (ug : UniformContinuous g) {B : ℝ} (hB : ∀ (x : S), ‖g x‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (T : ℝ) in Filter.atTop,
    ∀ (f : ↥(PhyslibColdAtoms.Scattering.Packet S)),
      ‖(PhyslibColdAtoms.Scattering.atPlace g T)
              ((PhyslibColdAtoms.Scattering.mult fun κ => h (p κ)) f) -
            (PhyslibColdAtoms.Scattering.mult fun κ => h (p κ))
              ((PhyslibColdAtoms.Scattering.atPlace g T) f)‖ ≤
        ε * ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `cp : Continuous p`
- `cq : Continuous q`
- `hpq : ∀ (a : S₁) (κ : S), inner ℝ (q a) κ = inner ℝ a (p κ)`
- `ug : UniformContinuous g`
- `hB : ∀ (x : S), ‖g x‖ ≤ B`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.Window`

**A window of momenta**: a bounded function of the momentum that commutes with the place `x/T` after long flights, up to any small part of the whole.

```lean
structure PhyslibColdAtoms.Scattering.Window.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (h : S → ℂ) :
  Prop
```

Definition:

```lean
structure Window (h : S → ℂ) : Prop where
  tame : Tame h
  commutes : ∀ {g : S → ℂ}, UniformContinuous g → ∀ {B : ℝ}, (∀ x, ‖g x‖ ≤ B) → ∀ {ε : ℝ}, 0 < ε → ∀ᶠ T in atTop, ∀ f, ‖atPlace g T (mult h f) - mult h (atPlace g T f)‖ ≤ ε * ‖f‖
```

### `PhyslibColdAtoms.Scattering.window_part`

```lean
theorem PhyslibColdAtoms.Scattering.window_part.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {S₁ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] {p : S → S₁} {q : S₁ → S} (h : SchwartzMap S₁ ℂ) (cp : Continuous p)
  (cq : Continuous q) (hpq : ∀ (a : S₁) (κ : S), inner ℝ (q a) κ = inner ℝ a (p κ)) :
  PhyslibColdAtoms.Scattering.Window fun κ => h (p κ)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `cp : Continuous p`
- `cq : Continuous q`
- `hpq : ∀ (a : S₁) (κ : S), inner ℝ (q a) κ = inner ℝ a (p κ)`

## B. A smooth window of momenta

### `PhyslibColdAtoms.Scattering.exists_window_part`

**A smooth window** for a part `p κ` of the momentum. It is 1 where the part is in the compact set `K`, and packets have in it at most a little more than they have there.

```lean
theorem PhyslibColdAtoms.Scattering.exists_window_part.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {S₁ : Type u_3} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁]
  [FiniteDimensional ℝ S₁] {p : S → S₁} {K : Set S₁} (cK : IsCompact K) (cp : Continuous p)
  (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) {ε : ℝ} (hε : 0 < ε) :
  ∃ h,
    (∀ x ∈ K, h x = 1) ∧
      (∀ (x : S₁), ‖h x‖ ≤ 1) ∧
        (PhyslibColdAtoms.Scattering.sizeOf₂ fun j =>
              (PhyslibColdAtoms.Scattering.mult fun κ => h (p κ)) (f j)) ^
            2 ≤
          (∑ j, ∫ (κ : S) in p ⁻¹' K, ‖↑↑(f j) κ‖ ^ 2) + ε
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[FiniteDimensional ℝ S₁]`
- `cK : IsCompact K`
- `cp : Continuous p`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_window`

**A smooth window** that is 1 on a compact set `K` and leaves as little as we like of packets that vanish on `K`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_window.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {K : Set S} (cK : IsCompact K) (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  (hf : ∀ (j : ι), ∀ᵐ (κ : S), κ ∈ K → ↑↑(f j) κ = 0) {ε : ℝ} (hε : 0 < ε) :
  ∃ h,
    PhyslibColdAtoms.Scattering.Window h ∧
      (∀ κ ∈ K, h κ = 1) ∧
        (∀ (κ : S), ‖h κ‖ ≤ 1) ∧
          (PhyslibColdAtoms.Scattering.sizeOf₂ fun j =>
              (PhyslibColdAtoms.Scattering.mult h) (f j)) ≤
            ε
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cK : IsCompact K`
- `hf : ∀ (j : ι), ∀ᵐ (κ : S), κ ∈ K → ↑↑(f j) κ = 0`
- `hε : 0 < ε`

## C. The window during a pulse

### `PhyslibColdAtoms.Scattering.norm_push_window_le`

What a pulse does to a smooth window of momenta.

```lean
theorem PhyslibColdAtoms.Scattering.norm_push_window_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (A0 : 0 ≤ A) {h : S → ℂ} (th : PhyslibColdAtoms.Scattering.Tame h) {T c : ℝ} (c0 : 0 ≤ c)
  (hc :
    ∀ (i j : ι) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)),
      ‖(PhyslibColdAtoms.Scattering.atPlace (L.profile i j) T)
              ((PhyslibColdAtoms.Scattering.mult h) f) -
            (PhyslibColdAtoms.Scattering.mult h)
              ((PhyslibColdAtoms.Scattering.atPlace (L.profile i j) T) f)‖ ≤
        c * ‖f‖)
  (s : ℝ) (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      ((fun i => (PhyslibColdAtoms.Scattering.mult h) (L.push T s a i)) -
        L.push T s fun i => (PhyslibColdAtoms.Scattering.mult h) (a i)) ≤
    ↑(Fintype.card ι) * (↑(Fintype.card ι) * (A * c)) * PhyslibColdAtoms.Scattering.sizeOf₂ a
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `A0 : 0 ≤ A`
- `th : PhyslibColdAtoms.Scattering.Tame h`
- `c0 : 0 ≤ c`
- `hc : ∀ (i j : ι) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)), ‖(PhyslibColdAtoms.Scattering.atPlace (L.profile i j) T) ((PhyslibColdAtoms.Scattering.mult h) f) - (PhyslibColdAtoms.Scattering.mult h) ((PhyslibColdAtoms.Scattering.atPlace (L.profile i j) T) f)‖ ≤ c * ‖f‖`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.window_le`

**The atoms in a smooth window of momenta don't become more during a pulse**, up to any small part of the whole, for all lasers with the same beams and the same largest strength.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.window_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {h : S → ℂ} (wh : PhyslibColdAtoms.Scattering.Window h) {G : ι → ι → S → ℂ}
  (uG : ∀ (i j : ι), UniformContinuous (G i j)) {A B : ℝ} (A0 : 0 ≤ A)
  (hG : ∀ (i j : ι) (v : S), ‖G i j v‖ ≤ B) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (T : ℝ) in Filter.atTop,
    ∀ (L : PhyslibColdAtoms.Scattering.Lasers ι S),
      L.profile = G →
        L.Regular A B →
          L.Hermitian →
            ∀ (a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)),
              L.Moves T s₀ s₁ a →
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
- `uG : ∀ (i j : ι), UniformContinuous (G i j)`
- `A0 : 0 ≤ A`
- `hG : ∀ (i j : ι) (v : S), ‖G i j v‖ ≤ B`
- `hs : s₀ ≤ s₁`
- `hε : 0 < ε`
