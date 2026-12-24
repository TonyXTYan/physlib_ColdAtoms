# The critical temperature of a finite number of atoms

Module `PhyslibColdAtoms.BoseGas.FiniteNumberShift`, source [`PhyslibColdAtoms/BoseGas/FiniteNumberShift.lean`](../../../PhyslibColdAtoms/BoseGas/FiniteNumberShift.lean).

## Overview

`criticalTemp` is the critical temperature for very many atoms. A gas with finitely many atoms has
no sharp transition, so its critical temperature needs a definition. Here `finiteCriticalTemp N` is
**the temperature at which the excited levels can hold exactly `N` atoms**: the sum over excited
levels of the Bose occupation at `μ = E₀` equals `N`. Below it at least `N - N_sat(Θ) > 0` atoms
must sit in the lowest level (`condensed_ge`, `lt_finiteCriticalTemp_iff`), and at it the condensed
fraction still tends to zero for many atoms (`tendsto_condensedFraction_finite`).

## Key results

* `existsUnique_saturated` : this temperature exists and is unique, for every `N > 0` and `d ≥ 2`.
* `tendsto_shift` : in a fixed trap in `d ≥ 3` dimensions
  `k_B T_c^∞(N) - k_B T_c(N) → ζ(d-1)/(2 d ζ(d)) · ∑ ħωᵢ`: the shift tends to a fixed energy.
* `tendsto_relative_shift` : `N^{1/d} (1 - T_c/T_c^∞) → ζ(d-1)/(2 ζ(d)^{1-1/d}) · ω_mean/ω_geom`,
  with the arithmetic and the geometric mean of the trap frequencies.
* `finiteCriticalTemp_lt`, `shift_three_error` : in space, once `∑ ħωᵢ ≤ (4/5) k_B T_c^∞`, the
  finite cloud has the lower critical temperature, and the leading shift is correct up to
  `(∑ ħωᵢ)²/(2 k_B T_c^∞) · (1 + log(1 + k_B T_c^∞/ħω_min)/4)`.
* `shift_coefficient_three` : the number `ζ(2)/(2 ζ(3)^{2/3})` lies between `0.726` and `0.729`.

No interactions, and no density of states: everything starts from the sum over levels.

### `PhyslibColdAtoms.excited_one_lt`

Closer levels hold more atoms at saturation.

```lean
theorem PhyslibColdAtoms.excited_one_lt {d : ℕ} (hd : 2 ≤ d) {x y : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  (hxy : ∀ (i : Fin d), x i < y i) : PhyslibColdAtoms.excited y 1 < PhyslibColdAtoms.excited x 1
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hxy : ∀ (i : Fin d), x i < y i`

### `PhyslibColdAtoms.excited_one_le`

A crude bound on the saturated number, good enough for `T → 0`.

```lean
theorem PhyslibColdAtoms.excited_one_le {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} {c : ℝ} (hc : 0 < c)
  (hcx : ∀ (i : Fin d), c ≤ x i) :
  PhyslibColdAtoms.excited x 1 ≤ PhyslibColdAtoms.boundConst d * PhyslibColdAtoms.zetaSum d / c ^ d
```

Hypotheses:

- `hd : 2 ≤ d`
- `hc : 0 < c`
- `hcx : ∀ (i : Fin d), c ≤ x i`

## A. The definition

### `PhyslibColdAtoms.HarmonicTrap.saturated`

The largest number of atoms that the excited levels hold at temperature `Θ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.saturated {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def saturated (Θ : ℝ) : ℝ := excited (T.spacing kB Θ) 1
```

### `PhyslibColdAtoms.HarmonicTrap.prod_quantum_pos`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.prod_quantum_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) :
  0 < ∏ i, T.quantum i
```

### `PhyslibColdAtoms.HarmonicTrap.prod_spacing`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.prod_spacing {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ : ℝ) : ∏ i, T.spacing kB Θ i = (∏ i, T.quantum i) / (kB.val * Θ) ^ d
```

### `PhyslibColdAtoms.HarmonicTrap.sum_spacing`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.sum_spacing {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ : ℝ) : ∑ i, T.spacing kB Θ i = (∑ i, T.quantum i) / (kB.val * Θ)
```

### `PhyslibColdAtoms.HarmonicTrap.saturated_strictMonoOn`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.saturated_strictMonoOn {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) : StrictMonoOn (T.saturated kB) (Set.Ioi 0)
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.continuousOn_saturated`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.continuousOn_saturated {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {a b : ℝ} (ha : 0 < a) :
  ContinuousOn (T.saturated kB) (Set.Icc a b)
```

Hypotheses:

- `hd : 2 ≤ d`
- `ha : 0 < a`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_saturated_atTop`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_saturated_atTop {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) : Filter.Tendsto (T.saturated kB) Filter.atTop Filter.atTop
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.existsUnique_saturated`

**The definition makes sense**: for every `N > 0` there is one temperature at which the excited
levels hold exactly `N` atoms when they are full.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.existsUnique_saturated {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) : ∃! Θ, 0 < Θ ∧ T.saturated kB Θ = N
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 < N`

### `PhyslibColdAtoms.HarmonicTrap.finiteCriticalTemp`

**Critical temperature of `N` atoms**: the temperature at which the excited levels, when full,
hold exactly `N` atoms (and `0` if there is none, which does not happen for `N > 0`, `d ≥ 2`).

```lean
def PhyslibColdAtoms.HarmonicTrap.finiteCriticalTemp {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def finiteCriticalTemp (N : ℝ) : ℝ :=
  if h : ∃ Θ, 0 < Θ ∧ T.saturated kB Θ = N then h.choose else 0
```

### `PhyslibColdAtoms.HarmonicTrap.finiteCriticalTemp_spec`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.finiteCriticalTemp_spec {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) :
  0 < T.finiteCriticalTemp kB N ∧ T.saturated kB (T.finiteCriticalTemp kB N) = N
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 < N`

### `PhyslibColdAtoms.HarmonicTrap.lt_finiteCriticalTemp_iff`

Below the critical temperature, and only there, the excited levels cannot hold all atoms.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.lt_finiteCriticalTemp_iff {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (kB : BoltzmannConstant) (hd : 2 ≤ d) {N Θ : ℝ} (hN : 0 < N)
  (hΘ : 0 < Θ) : Θ < T.finiteCriticalTemp kB N ↔ T.saturated kB Θ < N
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 < N`
- `hΘ : 0 < Θ`

### `PhyslibColdAtoms.HarmonicTrap.condensed_ge`

The lowest level holds at least the atoms that do not fit into the excited levels.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.condensed_ge {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {N Θ : ℝ} (hN : 0 < N) (hΘ : 0 < Θ) :
  N - T.saturated kB Θ ≤
    PhyslibColdAtoms.fugacity (T.spacing kB Θ) N /
      (1 - PhyslibColdAtoms.fugacity (T.spacing kB Θ) N)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 < N`
- `hΘ : 0 < Θ`

## B. Many atoms

### `PhyslibColdAtoms.HarmonicTrap.tendsto_finiteCriticalTemp`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_finiteCriticalTemp {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (kB : BoltzmannConstant) (hd : 2 ≤ d) :
  Filter.Tendsto (fun N => T.finiteCriticalTemp kB ↑N) Filter.atTop Filter.atTop
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_criticalTemp_ratio`

The ratio of the two critical temperatures tends to one.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_criticalTemp_ratio {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (kB : BoltzmannConstant) (hd : 2 ≤ d) :
  Filter.Tendsto (fun N => T.criticalTemp kB ↑N / T.finiteCriticalTemp kB ↑N) Filter.atTop (nhds 1)
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_condensedFraction_finite`

At this critical temperature the condensed fraction tends to zero: the definition agrees with
the sharp transition of a very large cloud.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_condensedFraction_finite {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (kB : BoltzmannConstant) (hd : 2 ≤ d) :
  Filter.Tendsto (fun N => T.condensedFraction kB (↑N) (T.finiteCriticalTemp kB ↑N)) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_saturated_second`

Second term of the saturated number, in terms of the temperature.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_saturated_second {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 3 ≤ d) :
  Filter.Tendsto
    (fun Θ =>
      (T.saturated kB Θ - PhyslibColdAtoms.zetaSum d * (kB.val * Θ) ^ d / ∏ i, T.quantum i) /
        (kB.val * Θ) ^ (d - 1))
    Filter.atTop
    (nhds ((PhyslibColdAtoms.zetaSum (d - 1) * ∑ i, T.quantum i) / (2 * ∏ i, T.quantum i)))
```

Hypotheses:

- `hd : 3 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_shift`

**Shift of the critical temperature**, `d ≥ 3`. In a fixed trap the critical temperature of `N`
atoms lies below the large-cloud formula by an energy that tends to a constant,
`ζ(d-1)/(2 d ζ(d)) · ∑ ħωᵢ`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_shift {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 3 ≤ d) :
  Filter.Tendsto (fun N => kB.val * T.criticalTemp kB ↑N - kB.val * T.finiteCriticalTemp kB ↑N)
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.zetaSum (d - 1) / (2 * ↑d * PhyslibColdAtoms.zetaSum d) * ∑ i, T.quantum i))
```

Hypotheses:

- `hd : 3 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.criticalTemp_eq_mul`

`k_B T_c^∞ = N^{1/d} · ħ (∏ ωᵢ)^{1/d} / ζ(d)^{1/d}`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.criticalTemp_eq_mul {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {N : ℝ} (hN : 0 ≤ N) :
  kB.val * T.criticalTemp kB N =
    N ^ (↑d)⁻¹ * (↑Constants.ℏ * (∏ i, T.ω i) ^ (↑d)⁻¹ / PhyslibColdAtoms.zetaSum d ^ (↑d)⁻¹)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 ≤ N`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_relative_shift`

**Relative shift**, `d ≥ 3`:
`1 - T_c/T_c^∞ ≈ ζ(d-1)/(2 ζ(d)^{1-1/d}) · (ω_mean/ω_geom) · N^{-1/d}`, where `ω_mean = ∑ ωᵢ / d` and
`ω_geom = (∏ ωᵢ)^{1/d}`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_relative_shift {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 3 ≤ d) :
  Filter.Tendsto (fun N => ↑N ^ (↑d)⁻¹ * (1 - T.finiteCriticalTemp kB ↑N / T.criticalTemp kB ↑N))
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.zetaSum (d - 1) / (2 * PhyslibColdAtoms.zetaSum d ^ (1 - (↑d)⁻¹)) *
        ((∑ i, T.ω i) / ↑d / (∏ i, T.ω i) ^ (↑d)⁻¹)))
```

Hypotheses:

- `hd : 3 ≤ d`

## C. Three dimensions, with an error bound

### `PhyslibColdAtoms.HarmonicTrap.saturated_three_ge`

The saturated number in space from below, for every temperature.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.saturated_three_ge (kB : BoltzmannConstant)
  (T : PhyslibColdAtoms.HarmonicTrap 3) {Θ : ℝ} (hΘ : 0 < Θ) :
  (PhyslibColdAtoms.zetaSum 3 * (kB.val * Θ) ^ 3 +
          (PhyslibColdAtoms.zetaSum 2 * ∑ i, T.quantum i) * (kB.val * Θ) ^ 2 / 2 -
        (∑ i, T.quantum i) ^ 2 * (kB.val * Θ)) /
      ∏ i, T.quantum i ≤
    T.saturated kB Θ
```

Hypotheses:

- `hΘ : 0 < Θ`

### `PhyslibColdAtoms.HarmonicTrap.saturated_three_le`

The saturated number in space from above, for every temperature.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.saturated_three_le (kB : BoltzmannConstant)
  (T : PhyslibColdAtoms.HarmonicTrap 3) {Θ ε : ℝ} (hΘ : 0 < Θ) (hε : 0 < ε)
  (hεq : ∀ (i : Fin 3), ε ≤ T.quantum i) :
  T.saturated kB Θ ≤
    (PhyslibColdAtoms.zetaSum 3 * (kB.val * Θ) ^ 3 +
          (PhyslibColdAtoms.zetaSum 2 * ∑ i, T.quantum i) * (kB.val * Θ) ^ 2 / 2 +
        (∑ i, T.quantum i) ^ 2 * (kB.val * Θ) * (3 / 4 + Real.log (1 + kB.val * Θ / ε) / 4)) /
      ∏ i, T.quantum i
```

Hypotheses:

- `hΘ : 0 < Θ`
- `hε : 0 < ε`
- `hεq : ∀ (i : Fin 3), ε ≤ T.quantum i`

### `PhyslibColdAtoms.HarmonicTrap.finiteCriticalTemp_lt`

**A finite cloud condenses at a lower temperature** than the large-cloud formula says, once
`k_B T_c^∞ ≥ (5/4) ∑ ħωᵢ`. In a round trap 64 atoms are enough.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.finiteCriticalTemp_lt (kB : BoltzmannConstant)
  (T : PhyslibColdAtoms.HarmonicTrap 3) {N : ℝ} (hN : 0 < N)
  (hA : ∑ i, T.quantum i ≤ 4 / 5 * (kB.val * T.criticalTemp kB N)) :
  T.finiteCriticalTemp kB N < T.criticalTemp kB N
```

Hypotheses:

- `hN : 0 < N`
- `hA : ∑ i, T.quantum i ≤ 4 / 5 * (kB.val * T.criticalTemp kB N)`

### `PhyslibColdAtoms.HarmonicTrap.shift_three_error`

**The leading shift with an error bound**, in space, for finite `N`. Write `A = ∑ ħωᵢ` and
`t₀ = k_B T_c^∞`. Once `A ≤ (4/5) t₀`,
`k_B T_c(N) = t₀ - ζ(2)/(6 ζ(3)) A` up to `A²/(2t₀) · (1 + log(1 + t₀/ε)/4)`, where `ε` is the
smallest `ħωᵢ`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.shift_three_error (kB : BoltzmannConstant)
  (T : PhyslibColdAtoms.HarmonicTrap 3) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε)
  (hεq : ∀ (i : Fin 3), ε ≤ T.quantum i)
  (hA : ∑ i, T.quantum i ≤ 4 / 5 * (kB.val * T.criticalTemp kB N)) :
  |kB.val * T.criticalTemp kB N - kB.val * T.finiteCriticalTemp kB N -
        (PhyslibColdAtoms.zetaSum 2 * ∑ i, T.quantum i) / (6 * PhyslibColdAtoms.zetaSum 3)| ≤
    (∑ i, T.quantum i) ^ 2 / (2 * (kB.val * T.criticalTemp kB N)) *
      (1 + Real.log (1 + kB.val * T.criticalTemp kB N / ε) / 4)
```

Hypotheses:

- `hN : 0 < N`
- `hε : 0 < ε`
- `hεq : ∀ (i : Fin 3), ε ≤ T.quantum i`
- `hA : ∑ i, T.quantum i ≤ 4 / 5 * (kB.val * T.criticalTemp kB N)`

### `PhyslibColdAtoms.HarmonicTrap.shift_coefficient_three`

The number in front of `(ω_mean/ω_geom) N^{-1/3}` in space, `ζ(2)/(2 ζ(3)^{2/3}) ≈ 0.73`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.shift_coefficient_three :
  0.726 < PhyslibColdAtoms.zetaSum 2 / (2 * PhyslibColdAtoms.zetaSum 3 ^ (1 - (↑3)⁻¹)) ∧
    PhyslibColdAtoms.zetaSum 2 / (2 * PhyslibColdAtoms.zetaSum 3 ^ (1 - (↑3)⁻¹)) < 0.729
```
