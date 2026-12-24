# Identical and different atoms

Module `PhyslibColdAtoms.Scattering.Statistics`, source [`PhyslibColdAtoms/Scattering/Statistics.lean`](../../../PhyslibColdAtoms/Scattering/Statistics.lean).

## Overview

Exchange of two atoms of the same mass turns the relative position `x` into `-x` and leaves the
centre of mass alone. So the relative wave of two identical bosons is even and that of two identical
fermions (in the same spin state) is odd. For different atoms there is no such rule.

An atom found in the direction `n` can then have come from a scattering by `n` or by `-n`, and the
amplitudes add: `f(n) ± f(-n)`. Each pair is counted once, so the total cross-section is half of the
integral over all directions.

## Key results

* `exchange_iff` : exchange symmetry of the pair is the parity of the relative wave.
* `eq_zero_of_radial_of_odd`, `integral_odd_wave` : **an odd wave has no s-wave part**.
* `symmetrised_wave` : where `f(n) ± f(-n)` comes from.
* `identicalCrossSection_const`, `ShortRange.identical_sWave` : **s-wave scattering has
  `σ = 4π|f|²` for different atoms, `8π|f|²` for identical bosons and `0` for identical
  fermions**, at every energy.
* `identicalCrossSection_add` : for any amplitude the two add up to twice that of different atoms.
* `exchanged_right_angle` : at a right angle to the beam bosons have twice the amplitude and
  fermions none.

## A. Exchange and parity

### `PhyslibColdAtoms.Scattering.exchange_iff`

**Exchange is parity of the relative wave**: for equal masses the wave `χ(X)ψ(x₁ - x₂)` is
multiplied by `s` under exchange of the atoms exactly when `ψ(-x) = sψ(x)`. Bosons have `s = 1`,
fermions `s = -1`.

```lean
theorem PhyslibColdAtoms.Scattering.exchange_iff.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {χ ψ : E → ℂ} (hχ : ∀ (X : E), χ X ≠ 0) (m : ℝ) (s : ℂ) :
  (∀ (x₁ x₂ : E),
      χ (PhyslibColdAtoms.Scattering.centre m m x₂ x₁) * ψ (x₂ - x₁) =
        s * (χ (PhyslibColdAtoms.Scattering.centre m m x₁ x₂) * ψ (x₁ - x₂))) ↔
    ∀ (x : E), ψ (-x) = s * ψ x
```

Hypotheses:

- `hχ : ∀ (X : E), χ X ≠ 0`

### `PhyslibColdAtoms.Scattering.eq_zero_of_radial_of_odd`

**No s-wave for identical fermions**: an odd wave that depends only on the distance is zero.

```lean
theorem PhyslibColdAtoms.Scattering.eq_zero_of_radial_of_odd.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  {u : ℝ → ℂ} {ψ : E → ℂ} (hu : ∀ (x : E), ψ x = u ‖x‖) (hψ : ∀ (x : E), ψ (-x) = -ψ x) (x : E) :
  ψ x = 0
```

Hypotheses:

- `hu : ∀ (x : E), ψ x = u ‖x‖`
- `hψ : ∀ (x : E), ψ (-x) = -ψ x`

### `PhyslibColdAtoms.Scattering.integral_odd_wave`

An odd wave has no s-wave part: its mean over all directions is zero at every distance.

```lean
theorem PhyslibColdAtoms.Scattering.integral_odd_wave {ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hψ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ψ (-x) = -ψ x) (r : ℝ) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ψ (r • ↑n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    0
```

Hypotheses:

- `hψ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), ψ (-x) = -ψ x`

## B. Amplitude and cross-section of identical atoms

### `PhyslibColdAtoms.Scattering.exchanged`

The amplitude `f(n) + s f(-n)` of two identical atoms: `s = 1` for bosons, `s = -1` for fermions
in the same spin state.

```lean
def PhyslibColdAtoms.Scattering.exchanged (s : ℝ) (f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def exchanged (s : ℝ) (f : Direction → ℂ) (n : Direction) : ℂ := f n + s * f (-n)
```

### `PhyslibColdAtoms.Scattering.symmetrised_wave`

Where it comes from: if `ψ(rn) = e^{ik·x} + f(n)e^{ikr}/r`, then `ψ(x) + sψ(-x)` is the incoming
wave with the same symmetry plus the scattered wave with the amplitude `f(n) + s f(-n)`.

```lean
theorem PhyslibColdAtoms.Scattering.symmetrised_wave (s : ℝ)
  (f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ) (k : PhyslibColdAtoms.Scattering.Space3)
  (r κ : ℝ) (n : ↑PhyslibColdAtoms.Scattering.Direction)
  {ψ : ℝ → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hψ :
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ψ r n =
        Complex.exp (Complex.I * ↑(inner ℝ k (r • ↑n))) +
          f n * Complex.exp (Complex.I * ↑(κ * r)) / ↑r) :
  ψ r n + ↑s * ψ r (-n) =
    Complex.exp (Complex.I * ↑(inner ℝ k (r • ↑n))) +
        ↑s * Complex.exp (-(Complex.I * ↑(inner ℝ k (r • ↑n)))) +
      PhyslibColdAtoms.Scattering.exchanged s f n * Complex.exp (Complex.I * ↑(κ * r)) / ↑r
```

Hypotheses:

- `hψ : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ψ r n = Complex.exp (Complex.I * ↑(inner ℝ k (r • ↑n))) + f n * Complex.exp (Complex.I * ↑(κ * r)) / ↑r`

### `PhyslibColdAtoms.Scattering.identicalCrossSection`

Total cross-section of two identical atoms, `½∫|f(n) + s f(-n)|² dΩ`: one of the two is found in
the direction `n` and the other in `-n`, so all directions together count each pair twice.

```lean
def PhyslibColdAtoms.Scattering.identicalCrossSection (s : ℝ)
  (f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ) : ℝ
```

Definition:

```lean
noncomputable def identicalCrossSection (s : ℝ) (f : Direction → ℂ) : ℝ :=
  1 / 2 * ∫ n, ‖exchanged s f n‖ ^ 2 ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.identicalCrossSection_const`

**S-wave scattering of identical atoms**: `8π|f|²` for bosons, twice the value of different
atoms, and nothing for fermions.

```lean
theorem PhyslibColdAtoms.Scattering.identicalCrossSection_const (c : ℂ) :
  ((PhyslibColdAtoms.Scattering.identicalCrossSection 1 fun x => c) =
      2 * PhyslibColdAtoms.Scattering.totalCrossSection fun x => c) ∧
    (PhyslibColdAtoms.Scattering.identicalCrossSection (-1) fun x => c) = 0
```

### `PhyslibColdAtoms.Scattering.identicalCrossSection_parity`

An even amplitude gives no scattering of identical fermions, an odd one none of bosons.

```lean
theorem PhyslibColdAtoms.Scattering.identicalCrossSection_parity {s : ℝ}
  {f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hf : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), f (-n) = -↑s * f n) (hs : s ^ 2 = 1) :
  PhyslibColdAtoms.Scattering.identicalCrossSection s f = 0
```

Hypotheses:

- `hf : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), f (-n) = -↑s * f n`
- `hs : s ^ 2 = 1`

### `PhyslibColdAtoms.Scattering.identicalCrossSection_of_parity`

An amplitude of the right parity counts double: `σ = 2∫|f|² dΩ`.

```lean
theorem PhyslibColdAtoms.Scattering.identicalCrossSection_of_parity {s : ℝ}
  {f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hf : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), f (-n) = ↑s * f n) (hs : s ^ 2 = 1) :
  PhyslibColdAtoms.Scattering.identicalCrossSection s f =
    2 * PhyslibColdAtoms.Scattering.totalCrossSection f
```

Hypotheses:

- `hf : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), f (-n) = ↑s * f n`
- `hs : s ^ 2 = 1`

### `PhyslibColdAtoms.Scattering.identicalCrossSection_add`

**For every amplitude** the cross-sections of bosons and of fermions with that amplitude add up
to twice the one of different atoms: exchange moves scattering from one to the other.

```lean
theorem PhyslibColdAtoms.Scattering.identicalCrossSection_add
  {f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hf : Continuous f) :
  PhyslibColdAtoms.Scattering.identicalCrossSection 1 f +
      PhyslibColdAtoms.Scattering.identicalCrossSection (-1) f =
    2 * PhyslibColdAtoms.Scattering.totalCrossSection f
```

Hypotheses:

- `hf : Continuous f`

### `PhyslibColdAtoms.Scattering.exchanged_right_angle`

**At a right angle to the beam**, for an amplitude that depends only on the angle with the beam
axis `e`, bosons have twice the amplitude of different atoms and fermions never appear.

```lean
theorem PhyslibColdAtoms.Scattering.exchanged_right_angle (F : ℝ → ℂ)
  (e : PhyslibColdAtoms.Scattering.Space3) {n : ↑PhyslibColdAtoms.Scattering.Direction}
  (hn : inner ℝ (↑n) e = 0) :
  PhyslibColdAtoms.Scattering.exchanged 1 (fun n => F (inner ℝ (↑n) e)) n = 2 * F 0 ∧
    PhyslibColdAtoms.Scattering.exchanged (-1) (fun n => F (inner ℝ (↑n) e)) n = 0
```

Hypotheses:

- `hn : inner ℝ (↑n) e = 0`

### `PhyslibColdAtoms.Scattering.ShortRange.identical_sWave`

**The s-wave of any short-range potential**, at every energy: `σ` for different atoms, `2σ` for
identical bosons, `0` for identical fermions, with `σ = 4π|f|²`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.identical_sWave (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) :
  (PhyslibColdAtoms.Scattering.totalCrossSection fun x => S.amplitude k) = S.crossSection k ∧
    (PhyslibColdAtoms.Scattering.identicalCrossSection 1 fun x => S.amplitude k) =
        S.crossSectionBosons k ∧
      (PhyslibColdAtoms.Scattering.identicalCrossSection (-1) fun x => S.amplitude k) = 0
```
