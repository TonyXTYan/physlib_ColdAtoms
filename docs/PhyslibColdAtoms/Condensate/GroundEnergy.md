# Energy of a uniform condensate beyond the mean field

Module `PhyslibColdAtoms.Condensate.GroundEnergy`, source [`PhyslibColdAtoms/Condensate/GroundEnergy.lean`](../../../PhyslibColdAtoms/Condensate/GroundEnergy.lean).

## Overview

Each pair of momenta `±k` lowers the energy of a condensate by `ε + gn - E` (`pair_energy_ge`). The sum
of these terms grows without bound with the number of momenta, because a contact interaction with a fixed
strength `g₀` has a scattering length that depends on the momenta that are kept. To second order

  `g₀ = g + (g²/Ω) ∑_{k ≠ 0} 1/(2ε)`, `g = 4πħ²a/m`,

and in terms of `g` the sum is `½ ∑_{k ≠ 0} (E - ε - gn + (gn)²/(2ε))`, which is finite. In a large box
it gives

  `energy/volume = (gn²/2)(1 + (128/15√π) √(na³))`,

the result of Lee, Huang and Yang.

## Key results

* `energy_renormalised` : the sum over pairs in terms of `g`, for finitely many momenta.
* `tendsto_boxCorrection` : the correction per volume in a large box is `8κ³gn/(15π²)`.
* `correctionDensity_eq` : that is `(gn²/2) (128/15√π) √(na³)`.

## What is assumed

The Hamiltonian of second order, and **the relation between `g₀` and `g`**: it is the second Born
approximation for two atoms with a contact interaction, put in by hand here. In the sum over pairs `g₀` is
replaced by `g`, which changes only terms of higher order.

## A. The sum over pairs, in terms of the true coupling

### `PhyslibColdAtoms.Depletion.pairCorrection`

`E - ε - gn + (gn)²/(2ε)`, twice the correction to the energy from the momentum `k`.

```lean
def PhyslibColdAtoms.Depletion.pairCorrection (m G k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairCorrection (m G k : ℝ) : ℝ :=
  energy m G k - (kinetic m k + G) + G ^ 2 / (2 * kinetic m k)
```

### `PhyslibColdAtoms.Depletion.energy_renormalised`

**The growing part of the sum belongs to the coupling.** With the bare strength
`g₀ = g + (g²/Ω) ∑_{k ≠ 0} 1/(2ε)`, the energy `g₀n²Ω/2 + ∑_{±k} (E - ε - gn)` is
`gn²Ω/2 + ½ ∑_{k ≠ 0} (E - ε - gn + (gn)²/(2ε))`.

```lean
theorem PhyslibColdAtoms.Depletion.energy_renormalised.{u_1} {d : ℕ} {A : Type u_1} [AddCommGroup A]
  {P : PhyslibColdAtoms.PairHamiltonian.Momenta A d} {k : Fin d → ℝ}
  (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k) {s : Finset (Fin d)}
  (hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s) (m g n : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
  (g +
              g ^ 2 / Ω *
                ∑ i ∈ Finset.univ.erase P.zero,
                  1 / (2 * PhyslibColdAtoms.Bogoliubov.kinetic m (k i))) *
            n ^ 2 *
          Ω /
        2 +
      ∑ i ∈ s,
        (PhyslibColdAtoms.Bogoliubov.energy m (g * n) (k i) -
          (PhyslibColdAtoms.Bogoliubov.kinetic m (k i) + g * n)) =
    g * n ^ 2 * Ω / 2 +
      (∑ i ∈ Finset.univ.erase P.zero, PhyslibColdAtoms.Depletion.pairCorrection m (g * n) (k i)) /
        2
```

Hypotheses:

- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hs : PhyslibColdAtoms.PairHamiltonian.IsHalf P s`
- `hΩ : 0 < Ω`

## B. The correction in the variable `q = k/κ`

### `PhyslibColdAtoms.Depletion.shapeE`

`1/q² - t²/4` with `t = √(q² + 4) - q`.

```lean
def PhyslibColdAtoms.Depletion.shapeE (q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shapeE (q : ℝ) : ℝ := 1 / q ^ 2 - (root q - q) ^ 2 / 4
```

### `PhyslibColdAtoms.Depletion.shapeE_eq`

A form in which every term is positive and falls with `q`.

```lean
theorem PhyslibColdAtoms.Depletion.shapeE_eq {q : ℝ} (hq : 0 < q) :
  PhyslibColdAtoms.Depletion.shapeE q =
    4 / (q ^ 2 * (q + PhyslibColdAtoms.Depletion.root q) ^ 2) +
      8 / (q * (q + PhyslibColdAtoms.Depletion.root q) ^ 3)
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.shapeE_nonneg`

```lean
theorem PhyslibColdAtoms.Depletion.shapeE_nonneg {q : ℝ} (hq : 0 < q) :
  0 ≤ PhyslibColdAtoms.Depletion.shapeE q
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.shapeE_antitone`

```lean
theorem PhyslibColdAtoms.Depletion.shapeE_antitone :
  AntitoneOn PhyslibColdAtoms.Depletion.shapeE (Set.Ioi 0)
```

### `PhyslibColdAtoms.Depletion.continuousOn_shapeE`

```lean
theorem PhyslibColdAtoms.Depletion.continuousOn_shapeE :
  ContinuousOn PhyslibColdAtoms.Depletion.shapeE (Set.Ioi 0)
```

### `PhyslibColdAtoms.Depletion.primitiveE`

`-(t + t³/24 - t⁵/160)`.

```lean
def PhyslibColdAtoms.Depletion.primitiveE (q : ℝ) : ℝ
```

Definition:

```lean
noncomputable def primitiveE (q : ℝ) : ℝ :=
  -((root q - q) + (root q - q) ^ 3 / 24 - (root q - q) ^ 5 / 160)
```

### `PhyslibColdAtoms.Depletion.hasDerivAt_primitiveE`

```lean
theorem PhyslibColdAtoms.Depletion.hasDerivAt_primitiveE (q : ℝ) :
  HasDerivAt PhyslibColdAtoms.Depletion.primitiveE
    ((PhyslibColdAtoms.Depletion.root q - q) ^ 2 / 2 -
      (PhyslibColdAtoms.Depletion.root q - q) ^ 4 / 16)
    q
```

### `PhyslibColdAtoms.Depletion.tendsto_primitiveE`

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_primitiveE :
  Filter.Tendsto PhyslibColdAtoms.Depletion.primitiveE Filter.atTop (nhds 0)
```

### `PhyslibColdAtoms.Depletion.root_zero`

```lean
theorem PhyslibColdAtoms.Depletion.root_zero : PhyslibColdAtoms.Depletion.root 0 = 2
```

### `PhyslibColdAtoms.Depletion.sq_mul_shapeE`

```lean
theorem PhyslibColdAtoms.Depletion.sq_mul_shapeE {q : ℝ} (hq : 0 < q) :
  q ^ 2 * PhyslibColdAtoms.Depletion.shapeE q =
    (PhyslibColdAtoms.Depletion.root q - q) ^ 2 / 2 -
      (PhyslibColdAtoms.Depletion.root q - q) ^ 4 / 16
```

Hypotheses:

- `hq : 0 < q`

### `PhyslibColdAtoms.Depletion.primitiveE_deriv_nonneg`

```lean
theorem PhyslibColdAtoms.Depletion.primitiveE_deriv_nonneg {q : ℝ} (hq : q ∈ Set.Ioi 0) :
  0 ≤
    (PhyslibColdAtoms.Depletion.root q - q) ^ 2 / 2 -
      (PhyslibColdAtoms.Depletion.root q - q) ^ 4 / 16
```

Hypotheses:

- `hq : q ∈ Set.Ioi 0`

### `PhyslibColdAtoms.Depletion.integrableOn_sq_mul_shapeE`

```lean
theorem PhyslibColdAtoms.Depletion.integrableOn_sq_mul_shapeE :
  MeasureTheory.IntegrableOn (fun q => q ^ 2 * PhyslibColdAtoms.Depletion.shapeE q) (Set.Ioi 0)
    MeasureTheory.volume
```

### `PhyslibColdAtoms.Depletion.integral_sq_mul_shapeE`

`∫₀^∞ q² (1/q² - t²/4) dq = 32/15`.

```lean
theorem PhyslibColdAtoms.Depletion.integral_sq_mul_shapeE :
  ∫ (q : ℝ) in Set.Ioi 0, q ^ 2 * PhyslibColdAtoms.Depletion.shapeE q = 32 / 15
```

## C. A large box

### `PhyslibColdAtoms.Depletion.pairCorrection_eq`

```lean
theorem PhyslibColdAtoms.Depletion.pairCorrection_eq {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {k : ℝ}
  (hk : 0 < k) :
  PhyslibColdAtoms.Depletion.pairCorrection m G k =
    G * PhyslibColdAtoms.Depletion.shapeE (k / PhyslibColdAtoms.Depletion.kappa m G)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hk : 0 < k`

### `PhyslibColdAtoms.Depletion.pairCorrection_nonneg`

```lean
theorem PhyslibColdAtoms.Depletion.pairCorrection_nonneg {m G : ℝ} (hm : 0 < m) (hG : 0 < G) {k : ℝ}
  (hk : 0 < k) : 0 ≤ PhyslibColdAtoms.Depletion.pairCorrection m G k
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`
- `hk : 0 < k`

### `PhyslibColdAtoms.Depletion.pairCorrection_antitone`

```lean
theorem PhyslibColdAtoms.Depletion.pairCorrection_antitone {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  AntitoneOn (PhyslibColdAtoms.Depletion.pairCorrection m G) (Set.Ioi 0)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.pairCorrection_continuousOn`

```lean
theorem PhyslibColdAtoms.Depletion.pairCorrection_continuousOn {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  ContinuousOn (PhyslibColdAtoms.Depletion.pairCorrection m G) (Set.Ioi 0)
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.integral_sq_mul_pairCorrection`

```lean
theorem PhyslibColdAtoms.Depletion.integral_sq_mul_pairCorrection {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  MeasureTheory.IntegrableOn (fun k => k ^ 2 * PhyslibColdAtoms.Depletion.pairCorrection m G k)
      (Set.Ioi 0) MeasureTheory.volume ∧
    ∫ (k : ℝ) in Set.Ioi 0, k ^ 2 * PhyslibColdAtoms.Depletion.pairCorrection m G k =
      32 / 15 * G * PhyslibColdAtoms.Depletion.kappa m G ^ 3
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.boxCorrection`

The correction to the energy per volume, summed over all momenta `k ≠ 0` of a cube with sides `ℓ`.

```lean
def PhyslibColdAtoms.Depletion.boxCorrection (m G ℓ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def boxCorrection (m G ℓ : ℝ) : ℝ :=
  (∑' n : Fin 3 → ℤ, term (pairCorrection m G) (2 * Real.pi / ℓ) n) / 2 / ℓ ^ 3
```

### `PhyslibColdAtoms.Depletion.correctionDensity`

`8κ³gn/(15π²)`.

```lean
def PhyslibColdAtoms.Depletion.correctionDensity (m G : ℝ) : ℝ
```

Definition:

```lean
noncomputable def correctionDensity (m G : ℝ) : ℝ := 8 * kappa m G ^ 3 * G / (15 * Real.pi ^ 2)
```

### `PhyslibColdAtoms.Depletion.tendsto_boxCorrection`

**The energy beyond the mean field**, per volume, in a large box. The sum is over all momenta, with
no cut-off.

```lean
theorem PhyslibColdAtoms.Depletion.tendsto_boxCorrection {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
  (∀ (ℓ : ℝ),
      0 < ℓ →
        Summable
          (PhyslibColdAtoms.BoxSum.term (PhyslibColdAtoms.Depletion.pairCorrection m G)
            (2 * Real.pi / ℓ))) ∧
    Filter.Tendsto (PhyslibColdAtoms.Depletion.boxCorrection m G) Filter.atTop
      (nhds (PhyslibColdAtoms.Depletion.correctionDensity m G))
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 < G`

### `PhyslibColdAtoms.Depletion.correctionDensity_eq`

**Lee, Huang and Yang**: with `g = 4πħ²a/m` the correction is `(128/15√π) √(na³)` times the
mean-field energy `gn²/2`.

```lean
theorem PhyslibColdAtoms.Depletion.correctionDensity_eq {m : ℝ} (hm : 0 < m) {n a : ℝ} (hn : 0 < n)
  (ha : 0 < a) :
  have g := 4 * Real.pi * ↑Constants.ℏ ^ 2 * a / m;
  PhyslibColdAtoms.Depletion.correctionDensity m (g * n) =
    g * n ^ 2 / 2 * (128 / (15 * √Real.pi) * √(n * a ^ 3))
```

Hypotheses:

- `hm : 0 < m`
- `hn : 0 < n`
- `ha : 0 < a`
