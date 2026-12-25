# Sound in a condensate with phenomenological damping

Module `PhyslibColdAtoms.Condensate.DampedSound`, source [`PhyslibColdAtoms/Condensate/DampedSound.lean`](../../../PhyslibColdAtoms/Condensate/DampedSound.lean).

## Overview

The Gross-Pitaevskii equation is often damped by hand, `iħ∂ₜψ = (1 - iγ)(H - μ)ψ` with a small number
`γ > 0`; it then runs to the ground state. This file finds what that does to the sound of a uniform
gas. A weak wave `φ` on the uniform state obeys, with `G = g n`,

  `iħ∂ₜφ = (1 - iγ)(-(ħ²/2m)φ'' + G(φ + φ*))`.

With `ε = ħ²k²/2m` and the Bogoliubov energy `E = √(ε(ε + 2G))`, waves `e^{-λt/ħ}` have

  `(λ - γ(ε + G))² = γ²G² - E²`.

* **`E > γG`, all but the longest waves:** the amplitude decays at the rate `γ(ε + G)/ħ`, which tends to
  `γG/ħ` for long waves, and the wave oscillates at `√(E² - γ²G²)/ħ`, below the Bogoliubov frequency.
* **`E < γG`, the longest waves:** they do not oscillate. The density settles fast, and what is left,
  a slow change of the phase, decays at a rate proportional to `k²`: it diffuses.

## Key results

* `isDampedWave_iff` : the equation for a standing wave `(a + ib) cos kx` is a pair of ordinary equations.
* `isRate_iff` : the rates.
* `rate_of_oscillating`, `rate_of_overdamped` : the two cases.
* `slow_rate_le` : the slow rate is at most `(1 + γ²)E²/(γ(ε + G))`.

## What is assumed

The damped equation itself, which is phenomenological, and that the wave is weak.

## References

* S. Choi, S. A. Morgan, K. Burnett, *Phenomenological damping in trapped atomic Bose-Einstein
  condensates*, Phys. Rev. A 57, 4057 (1998).
* L. P. Pitaevskii, *Phenomenological theory of superfluidity near the λ point*, Sov. Phys. JETP 8, 282
  (1959).

### `PhyslibColdAtoms.DampedSound.standing`

A standing wave with the amplitude `a` of the density part and `b` of the phase part.

```lean
def PhyslibColdAtoms.DampedSound.standing (k : ℝ) (a b : ℝ → ℝ) (t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def standing (k : ℝ) (a b : ℝ → ℝ) (t x : ℝ) : ℂ := (a t + b t * I) * cos (k * x)
```

### `PhyslibColdAtoms.DampedSound.IsDampedWave`

The linear equation of a damped condensate, `iħ∂ₜφ = (1 - iγ)(-(ħ²/2m)φ'' + G(φ + φ*))`.

```lean
def PhyslibColdAtoms.DampedSound.IsDampedWave (m G γ : ℝ) (φ : ℝ → ℝ → ℂ) : Prop
```

Definition:

```lean
def IsDampedWave (m G γ : ℝ) (φ : ℝ → ℝ → ℂ) : Prop :=
  ∀ t x, I * ℏ * deriv (fun t => φ t x) t = (1 - γ * I) *
    (-((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * deriv (deriv (φ t)) x + G * (φ t x + star (φ t x)))
```

### `PhyslibColdAtoms.DampedSound.deriv_deriv_standing`

```lean
theorem PhyslibColdAtoms.DampedSound.deriv_deriv_standing (k : ℝ) (a b : ℝ → ℝ) (t x : ℝ) :
  deriv (deriv (PhyslibColdAtoms.DampedSound.standing k a b t)) x =
    -↑(k ^ 2) * PhyslibColdAtoms.DampedSound.standing k a b t x
```

### `PhyslibColdAtoms.DampedSound.isDampedWave_iff`

**The equation of the wave is a pair of ordinary equations** for its density and phase parts.

```lean
theorem PhyslibColdAtoms.DampedSound.isDampedWave_iff {m G γ k : ℝ} {a b a' b' : ℝ → ℝ}
  (ha : ∀ (t : ℝ), HasDerivAt a (a' t) t) (hb : ∀ (t : ℝ), HasDerivAt b (b' t) t) :
  PhyslibColdAtoms.DampedSound.IsDampedWave m G γ (PhyslibColdAtoms.DampedSound.standing k a b) ↔
    ∀ (t : ℝ),
      ↑Constants.ℏ * a' t =
          PhyslibColdAtoms.Bogoliubov.kinetic m k * b t -
            γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + 2 * G) * a t ∧
        ↑Constants.ℏ * b' t =
          -((PhyslibColdAtoms.Bogoliubov.kinetic m k + 2 * G) * a t) -
            γ * PhyslibColdAtoms.Bogoliubov.kinetic m k * b t
```

Hypotheses:

- `ha : ∀ (t : ℝ), HasDerivAt a (a' t) t`
- `hb : ∀ (t : ℝ), HasDerivAt b (b' t) t`

### `PhyslibColdAtoms.DampedSound.IsRate`

`λ/ħ` is a rate of decay: some amplitudes `A`, `B`, not both zero, solve the pair of equations as
`A e^{-λt/ħ}`, `B e^{-λt/ħ}`.

```lean
def PhyslibColdAtoms.DampedSound.IsRate (m G γ k : ℝ) (l : ℂ) : Prop
```

Definition:

```lean
def IsRate (m G γ k : ℝ) (l : ℂ) : Prop :=
  ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧ -l * A = kinetic m k * B - γ * (kinetic m k + 2 * G) * A ∧
    -l * B = -((kinetic m k + 2 * G) * A) - γ * kinetic m k * B
```

### `PhyslibColdAtoms.DampedSound.isRate_iff`

**The rates of a damped wave.**

```lean
theorem PhyslibColdAtoms.DampedSound.isRate_iff {m G γ k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0)
  {l : ℂ} :
  PhyslibColdAtoms.DampedSound.IsRate m G γ k l ↔
    (l - ↑(γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G))) ^ 2 =
      ↑((γ * G) ^ 2 - PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.DampedSound.rate_of_oscillating`

**Waves that oscillate** (`γG < E`): every rate has the real part `γ(ε + G)`, and the frequency is
`√(E² - γ²G²)/ħ`.

```lean
theorem PhyslibColdAtoms.DampedSound.rate_of_oscillating {m G γ k : ℝ} (hm : 0 < m) (hG : 0 ≤ G)
  (hk : k ≠ 0) (h : (γ * G) ^ 2 < PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2) {l : ℂ}
  (hl : PhyslibColdAtoms.DampedSound.IsRate m G γ k l) :
  l.re = γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) ∧
    |l.im| = √(PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 - (γ * G) ^ 2)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`
- `h : (γ * G) ^ 2 < PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2`
- `hl : PhyslibColdAtoms.DampedSound.IsRate m G γ k l`

### `PhyslibColdAtoms.DampedSound.rate_of_overdamped`

**The longest waves do not oscillate** (`E < γG`): they have two real rates.

```lean
theorem PhyslibColdAtoms.DampedSound.rate_of_overdamped {m G γ k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0)
  (h : PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 ≤ (γ * G) ^ 2) {l : ℂ} :
  PhyslibColdAtoms.DampedSound.IsRate m G γ k l ↔
    l =
        ↑(γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) +
            √((γ * G) ^ 2 - PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2)) ∨
      l =
        ↑(γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) -
            √((γ * G) ^ 2 - PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`
- `h : PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 ≤ (γ * G) ^ 2`

### `PhyslibColdAtoms.DampedSound.slow_rate_le`

**The slow rate of a long wave** lies between zero and `(1 + γ²)E²/(γ(ε + G))`, which vanishes like
`k²`.

```lean
theorem PhyslibColdAtoms.DampedSound.slow_rate_le {m G γ k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0)
  (hγ : 0 < γ) (h : PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 ≤ (γ * G) ^ 2) :
  0 <
      γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) -
        √((γ * G) ^ 2 - PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2) ∧
    γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) -
        √((γ * G) ^ 2 - PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2) ≤
      (1 + γ ^ 2) * PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 /
        (γ * (PhyslibColdAtoms.Bogoliubov.kinetic m k + G))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`
- `hγ : 0 < γ`
- `h : PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 ≤ (γ * G) ^ 2`
