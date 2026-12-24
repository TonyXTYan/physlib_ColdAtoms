# Bogoliubov excitations of a uniform condensate

Module `PhyslibColdAtoms.Condensate.Bogoliubov`, source [`PhyslibColdAtoms/Condensate/Bogoliubov.lean`](../../../PhyslibColdAtoms/Condensate/Bogoliubov.lean).

## Overview

A uniform condensate of density `n` with contact interaction `g` has excitations of energy
`E(k) = √(ε(ε + 2gn))`, `ε = ħ²k²/2m`. The dispersion follows from each of two standard starting
points:

* the Gross-Pitaevskii equation, linearised about the uniform solution, derived in `Linearised`;
* the quadratic (Bogoliubov) Hamiltonian of the pair of modes `k`, `-k`, derived in
  `PairHamiltonian`.

## Key results

* `linearised_iff` : `u e^{i(kx-ωt)} + v e^{-i(kx-ωt)}` solves the linearised equation if and only
  if `(u, v)` solves the Bogoliubov-de Gennes equations.
* `bdg_nontrivial_iff` : those have a non-zero solution if and only if `(ħω)² = ε(ε + 2gn)`.
* `diagonalise` : with bosonic operators and `u² - v² = 1`, the pair Hamiltonian is
  `E(α†α + β†β) + E - ε - gn`.
* `energy_eq_sound`, `tendsto_sound` : `E² = (ħck)² + ε²` with `c = √(gn/m)`, and `E/ħk → c`.
* `tendsto_free` : `E - ε → gn` for large `k`.
* `landau` : `E/ħk > c` for every `k > 0`, and `c` is the largest such bound: Landau's critical
  velocity is the speed of sound.
* `unstable_iff` : for attraction, `E² < 0` exactly for `0 < ħ²k² < 4m|g|n`.

## A. The dispersion

### `PhyslibColdAtoms.Bogoliubov.kinetic`

Kinetic energy `ε = ħ²k²/2m`.

```lean
def PhyslibColdAtoms.Bogoliubov.kinetic (m k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def kinetic (m k : ℝ) : ℝ := ℏ ^ 2 * k ^ 2 / (2 * m)
```

### `PhyslibColdAtoms.Bogoliubov.energy`

`E(k) = √(ε(ε + 2gn))`; the interaction energy `gn` is the single parameter `G`.

```lean
def PhyslibColdAtoms.Bogoliubov.energy (m G k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def energy (m G k : ℝ) : ℝ := √(kinetic m k * (kinetic m k + 2 * G))
```

### `PhyslibColdAtoms.Bogoliubov.soundSpeed`

Speed of sound `c = √(gn/m)`.

```lean
def PhyslibColdAtoms.Bogoliubov.soundSpeed (m G : ℝ) : ℝ
```

Definition:

```lean
noncomputable def soundSpeed (m G : ℝ) : ℝ := √(G / m)
```

### `PhyslibColdAtoms.Bogoliubov.kinetic_nonneg`

```lean
theorem PhyslibColdAtoms.Bogoliubov.kinetic_nonneg {m : ℝ} (hm : 0 < m) (k : ℝ) :
  0 ≤ PhyslibColdAtoms.Bogoliubov.kinetic m k
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibColdAtoms.Bogoliubov.kinetic_pos`

```lean
theorem PhyslibColdAtoms.Bogoliubov.kinetic_pos {m k : ℝ} (hm : 0 < m) (hk : k ≠ 0) :
  0 < PhyslibColdAtoms.Bogoliubov.kinetic m k
```

Hypotheses:

- `hm : 0 < m`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.energy_sq`

```lean
theorem PhyslibColdAtoms.Bogoliubov.energy_sq {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (k : ℝ) :
  PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 =
    PhyslibColdAtoms.Bogoliubov.kinetic m k * (PhyslibColdAtoms.Bogoliubov.kinetic m k + 2 * G)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

### `PhyslibColdAtoms.Bogoliubov.energy_eq_sound`

`E² = (ħck)² + ε²`: sound and free motion add like the sides of a right triangle.

```lean
theorem PhyslibColdAtoms.Bogoliubov.energy_eq_sound {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (k : ℝ) :
  PhyslibColdAtoms.Bogoliubov.energy m G k ^ 2 =
    (↑Constants.ℏ * PhyslibColdAtoms.Bogoliubov.soundSpeed m G * k) ^ 2 +
      PhyslibColdAtoms.Bogoliubov.kinetic m k ^ 2
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

### `PhyslibColdAtoms.Bogoliubov.energy_pos`

```lean
theorem PhyslibColdAtoms.Bogoliubov.energy_pos {m G k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
  0 < PhyslibColdAtoms.Bogoliubov.energy m G k
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.energy_free`

Without interactions the excitations are free atoms.

```lean
theorem PhyslibColdAtoms.Bogoliubov.energy_free {m : ℝ} (hm : 0 < m) (k : ℝ) :
  PhyslibColdAtoms.Bogoliubov.energy m 0 k = PhyslibColdAtoms.Bogoliubov.kinetic m k
```

Hypotheses:

- `hm : 0 < m`

### `PhyslibColdAtoms.Bogoliubov.energy_div`

`E/ħk = √(c² + (ħk/2m)²)`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.energy_div {m G k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : 0 < k) :
  PhyslibColdAtoms.Bogoliubov.energy m G k / (↑Constants.ℏ * k) =
    √(G / m + (↑Constants.ℏ * k / (2 * m)) ^ 2)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : 0 < k`

### `PhyslibColdAtoms.Bogoliubov.tendsto_sound`

**Sound**: `E/ħk → c` for long waves.

```lean
theorem PhyslibColdAtoms.Bogoliubov.tendsto_sound {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) :
  Filter.Tendsto (fun k => PhyslibColdAtoms.Bogoliubov.energy m G k / (↑Constants.ℏ * k))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (PhyslibColdAtoms.Bogoliubov.soundSpeed m G))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

### `PhyslibColdAtoms.Bogoliubov.tendsto_free`

**Free atoms**: `E - ε → gn` for short waves, a constant shift.

```lean
theorem PhyslibColdAtoms.Bogoliubov.tendsto_free {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) :
  Filter.Tendsto
    (fun k => PhyslibColdAtoms.Bogoliubov.energy m G k - PhyslibColdAtoms.Bogoliubov.kinetic m k)
    Filter.atTop (nhds G)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

### `PhyslibColdAtoms.Bogoliubov.landau`

**Landau's criterion.** An obstacle moving at speed `v` can create an excitation `k` only if
`v ≥ E/ħk`. That ratio is above the speed of sound for every `k`, and comes as close to it as one
likes, so the critical velocity is `c`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.landau {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) :
  (∀ (k : ℝ),
      0 < k →
        PhyslibColdAtoms.Bogoliubov.soundSpeed m G <
          PhyslibColdAtoms.Bogoliubov.energy m G k / (↑Constants.ℏ * k)) ∧
    IsGLB ((fun k => PhyslibColdAtoms.Bogoliubov.energy m G k / (↑Constants.ℏ * k)) '' Set.Ioi 0)
      (PhyslibColdAtoms.Bogoliubov.soundSpeed m G)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

### `PhyslibColdAtoms.Bogoliubov.unstable_iff`

**Collapse for attraction.** For `g < 0` the squared frequency `ε(ε + 2gn)` is negative exactly
for the long waves `0 < ħ²k² < 4m|g|n`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.unstable_iff {m G k : ℝ} (hm : 0 < m) :
  PhyslibColdAtoms.Bogoliubov.kinetic m k * (PhyslibColdAtoms.Bogoliubov.kinetic m k + 2 * G) < 0 ↔
    k ≠ 0 ∧ ↑Constants.ℏ ^ 2 * k ^ 2 < 4 * m * -G
```

Hypotheses:

- `hm : 0 < m`

## B. From the linearised Gross-Pitaevskii equation

### `PhyslibColdAtoms.Bogoliubov.ripple`

The wave `u e^{iθ} + v e^{-iθ}`, `θ = kx - ωt`, with real `u` and `v`.

```lean
def PhyslibColdAtoms.Bogoliubov.ripple (u v k ω t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def ripple (u v k ω t x : ℝ) : ℂ :=
  u * Complex.exp (I * (k * x - ω * t)) + v * Complex.exp (-(I * (k * x - ω * t)))
```

### `PhyslibColdAtoms.Bogoliubov.uniform_solves`

The uniform state `√n e^{-iμt/ħ}` solves the Gross-Pitaevskii equation
`iħψ' = -(ħ²/2m)ψ'' + g|ψ|²ψ` when `μ = gn`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.uniform_solves (g : ℝ) {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
  have ψ := fun t => ↑√n * Complex.exp (-(Complex.I * (↑g * ↑n / ↑↑Constants.ℏ * ↑t)));
  Complex.I * ↑↑Constants.ℏ * deriv ψ t = ↑g * ↑(Complex.normSq (ψ t)) * ψ t
```

Hypotheses:

- `hn : 0 ≤ n`

### `PhyslibColdAtoms.Bogoliubov.linearised_iff`

Small disturbances `φ` of the uniform state, `ψ = e^{-iμt/ħ}(√n + φ)`, obey the linearised
equation `iħφ' = -(ħ²/2m)φ'' + gn(φ + φ*)`; `Linearised.hasDerivAt_residual` derives it. A ripple solves it for all times
and places if and only if its amplitudes solve the **Bogoliubov-de Gennes equations**
`(ε + gn)u + gn v = ħω u` and `gn u + (ε + gn)v = -ħω v`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.linearised_iff {m G k : ℝ} (hk : k ≠ 0) {u v ω : ℝ} :
  (∀ (t x : ℝ),
      Complex.I * ↑↑Constants.ℏ *
          deriv (fun t => PhyslibColdAtoms.Bogoliubov.ripple u v k ω t x) t =
        -↑(↑Constants.ℏ ^ 2 / (2 * m)) *
            deriv (deriv fun x => PhyslibColdAtoms.Bogoliubov.ripple u v k ω t x) x +
          ↑G *
            (PhyslibColdAtoms.Bogoliubov.ripple u v k ω t x +
              (starRingEnd ℂ) (PhyslibColdAtoms.Bogoliubov.ripple u v k ω t x))) ↔
    (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) * u + G * v = ↑Constants.ℏ * ω * u ∧
      G * u + (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) * v = -(↑Constants.ℏ * ω * v)
```

Hypotheses:

- `hk : k ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.bdg_nontrivial_iff`

**The Bogoliubov dispersion.** The Bogoliubov-de Gennes equations for the energy `w = ħω` have a
solution other than `u = v = 0` if and only if `w² = ε(ε + 2gn)`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.bdg_nontrivial_iff {G e w : ℝ} :
  (∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ (e + G) * u + G * v = w * u ∧ G * u + (e + G) * v = -(w * v)) ↔
    w ^ 2 = e * (e + 2 * G)
```

## C. From the pair Hamiltonian

### `PhyslibColdAtoms.Bogoliubov.uAmp`

Weights of the Bogoliubov transformation, `u² = ((ε + gn)/E + 1)/2`.

```lean
def PhyslibColdAtoms.Bogoliubov.uAmp (m G k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def uAmp (m G k : ℝ) : ℝ := √(((kinetic m k + G) / energy m G k + 1) / 2)
```

### `PhyslibColdAtoms.Bogoliubov.vAmp`

`v² = ((ε + gn)/E - 1)/2`. It is the mean number of atoms in mode `k` at zero temperature, which is
proved in `Depletion.meanNumber_eq`.

```lean
def PhyslibColdAtoms.Bogoliubov.vAmp (m G k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def vAmp (m G k : ℝ) : ℝ := √(((kinetic m k + G) / energy m G k - 1) / 2)
```

### `PhyslibColdAtoms.Bogoliubov.energy_le`

```lean
theorem PhyslibColdAtoms.Bogoliubov.energy_le {m G : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (k : ℝ) :
  PhyslibColdAtoms.Bogoliubov.energy m G k ≤ PhyslibColdAtoms.Bogoliubov.kinetic m k + G
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`

### `PhyslibColdAtoms.Bogoliubov.amp_sq`

```lean
theorem PhyslibColdAtoms.Bogoliubov.amp_sq {m G k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
  PhyslibColdAtoms.Bogoliubov.uAmp m G k ^ 2 =
      ((PhyslibColdAtoms.Bogoliubov.kinetic m k + G) / PhyslibColdAtoms.Bogoliubov.energy m G k +
          1) /
        2 ∧
    PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2 =
      ((PhyslibColdAtoms.Bogoliubov.kinetic m k + G) / PhyslibColdAtoms.Bogoliubov.energy m G k -
          1) /
        2
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.amp_sq_sub`

`u² - v² = 1`: the new operators are bosonic.

```lean
theorem PhyslibColdAtoms.Bogoliubov.amp_sq_sub {m G k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
  PhyslibColdAtoms.Bogoliubov.uAmp m G k ^ 2 - PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2 = 1
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.amp_relations`

`E(u² + v²) = ε + gn` and `2Euv = gn`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.amp_relations {m G k : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hk : k ≠ 0) :
  PhyslibColdAtoms.Bogoliubov.energy m G k *
        (PhyslibColdAtoms.Bogoliubov.uAmp m G k ^ 2 + PhyslibColdAtoms.Bogoliubov.vAmp m G k ^ 2) =
      PhyslibColdAtoms.Bogoliubov.kinetic m k + G ∧
    2 * PhyslibColdAtoms.Bogoliubov.energy m G k *
        (PhyslibColdAtoms.Bogoliubov.uAmp m G k * PhyslibColdAtoms.Bogoliubov.vAmp m G k) =
      G
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`

### `PhyslibColdAtoms.Bogoliubov.diagonalise`

**Bogoliubov transformation.** In any algebra with two bosonic modes, `[a, a†] = [b, b†] = 1` and
all other commutators zero, the operators `α = u a + v b†`, `β = u b + v a†` turn the pair
Hamiltonian `(ε + gn)(a†a + b†b) + gn(ab + a†b†)` into `E(α†α + β†β) + E - (ε + gn)`. Here `a'`
stands for `a†` and `b'` for `b†`.

```lean
theorem PhyslibColdAtoms.Bogoliubov.diagonalise.{u_1} {m G k : ℝ} {A : Type u_1} [Ring A] [Algebra ℝ A]
  {a a' b b' : A} (ha : a * a' - a' * a = 1) (hb : b * b' - b' * b = 1) (hab : a * b = b * a)
  (hab' : a * b' = b' * a) (ha'b : a' * b = b * a') (ha'b' : a' * b' = b' * a') (hm : 0 < m)
  (hG : 0 ≤ G) (hk : k ≠ 0) :
  have u := PhyslibColdAtoms.Bogoliubov.uAmp m G k;
  have v := PhyslibColdAtoms.Bogoliubov.vAmp m G k;
  have α := u • a + v • b';
  have α' := u • a' + v • b;
  have β := u • b + v • a';
  have β' := u • b' + v • a;
  α * α' - α' * α = 1 ∧
    β * β' - β' * β = 1 ∧
      α * β = β * α ∧
        α * β' = β' * α ∧
          α' * β = β * α' ∧
            (PhyslibColdAtoms.Bogoliubov.kinetic m k + G) • (a' * a + b' * b) +
                G • (a * b + a' * b') =
              PhyslibColdAtoms.Bogoliubov.energy m G k • (α' * α + β' * β) +
                (PhyslibColdAtoms.Bogoliubov.energy m G k -
                    (PhyslibColdAtoms.Bogoliubov.kinetic m k + G)) •
                  1
```

Hypotheses:

- `ha : a * a' - a' * a = 1`
- `hb : b * b' - b' * b = 1`
- `hab : a * b = b * a`
- `hab' : a * b' = b' * a`
- `ha'b : a' * b = b * a'`
- `ha'b' : a' * b' = b' * a'`
- `hm : 0 < m`
- `hG : 0 ≤ G`
- `hk : k ≠ 0`
