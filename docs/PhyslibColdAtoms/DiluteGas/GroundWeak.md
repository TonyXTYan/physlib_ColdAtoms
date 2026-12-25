# The limit of waves of lowest energy

Module `PhyslibColdAtoms.DiluteGas.GroundWeak`, source [`PhyslibColdAtoms/DiluteGas/GroundWeak.lean`](../../../PhyslibColdAtoms/DiluteGas/GroundWeak.lean).

## Overview

Among all one-atom waves in the trap, take a sequence whose Gross-Pitaevskii energy goes to the lowest value.
Its limit `φ` solves the Gross-Pitaevskii equation, with the derivatives moved onto a smooth test function.

## Key results

* `exists_trial` : waves `ψ ≥ 0` with nearly one atom and nearly the lowest energy.
* `exists_weak_state` : **the limit solves the equation in the weak sense.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, *Phys. Rev. A* **61**, 043602 (2000), appendix A.

## A. Test functions and the lowest energy

### `PhyslibColdAtoms.DiluteGas.IsTest`

A smooth function that vanishes outside a bounded set.

```lean
structure PhyslibColdAtoms.DiluteGas.IsTest (ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : Prop
```

Definition:

```lean
structure IsTest (ψ : Pos 3 → ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  support : HasCompactSupport ψ
```

### `PhyslibColdAtoms.DiluteGas.linEnergy`

The kinetic and the potential energy, in units of `ħ²/2m`.

```lean
def PhyslibColdAtoms.DiluteGas.linEnergy (w ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def linEnergy (w ψ : Pos 3 → ℝ) : ℝ := (∫ x, slopeSq ψ x) + ∫ x, w x * ψ x ^ 2
```

### `PhyslibColdAtoms.DiluteGas.stateEnergies`

The Gross-Pitaevskii energies of one atom.

```lean
def PhyslibColdAtoms.DiluteGas.stateEnergies (w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (c : ℝ) : Set ℝ
```

Definition:

```lean
def stateEnergies (w : Pos 3 → ℝ) (c : ℝ) : Set ℝ :=
  {E | ∃ ψ, IsTest ψ ∧ ∫ x, ψ x ^ 2 = 1 ∧ E = linEnergy w ψ + c * ∫ x, ψ x ^ 4}
```

### `PhyslibColdAtoms.DiluteGas.lowestEnergy`

The lowest Gross-Pitaevskii energy of one atom.

```lean
def PhyslibColdAtoms.DiluteGas.lowestEnergy (w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (c : ℝ) : ℝ
```

Definition:

```lean
noncomputable def lowestEnergy (w : Pos 3 → ℝ) (c : ℝ) : ℝ := sInf (stateEnergies w c)
```

### `PhyslibColdAtoms.DiluteGas.IsTest.integrable`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.integrable {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsTest ψ) {v : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hv : Continuous v) {n : ℕ} (hn : n ≠ 0) :
  MeasureTheory.Integrable (fun x => v x * ψ x ^ n) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hv : Continuous v`
- `hn : n ≠ 0`

### `PhyslibColdAtoms.DiluteGas.IsTest.integrable_pow`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.integrable_pow {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsTest ψ) {n : ℕ} (hn : n ≠ 0) :
  MeasureTheory.Integrable (fun x => ψ x ^ n) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hn : n ≠ 0`

### `PhyslibColdAtoms.DiluteGas.linEnergy_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.linEnergy_nonneg {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) : 0 ≤ PhyslibColdAtoms.DiluteGas.linEnergy w ψ
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`

### `PhyslibColdAtoms.DiluteGas.pow_four_nonneg'`

```lean
theorem PhyslibColdAtoms.DiluteGas.pow_four_nonneg' (t : ℝ) : 0 ≤ t ^ 4
```

### `PhyslibColdAtoms.DiluteGas.slopeSq_mul_const`

```lean
theorem PhyslibColdAtoms.DiluteGas.slopeSq_mul_const (r : ℝ) {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : Differentiable ℝ ψ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.slopeSq (fun y => r * ψ y) x =
    r ^ 2 * PhyslibColdAtoms.DiluteGas.slopeSq ψ x
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.DiluteGas.linEnergy_mul_const`

```lean
theorem PhyslibColdAtoms.DiluteGas.linEnergy_mul_const (w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (r : ℝ)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : Differentiable ℝ ψ) :
  (PhyslibColdAtoms.DiluteGas.linEnergy w fun y => r * ψ y) =
    r ^ 2 * PhyslibColdAtoms.DiluteGas.linEnergy w ψ
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.DiluteGas.stateEnergies_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.stateEnergies_nonneg {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {c : ℝ} (hc : 0 ≤ c) {E : ℝ}
  (hE : E ∈ PhyslibColdAtoms.DiluteGas.stateEnergies w c) : 0 ≤ E
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hc : 0 ≤ c`
- `hE : E ∈ PhyslibColdAtoms.DiluteGas.stateEnergies w c`

### `PhyslibColdAtoms.DiluteGas.lowestEnergy_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.lowestEnergy_nonneg {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {c : ℝ} (hc : 0 ≤ c) :
  0 ≤ PhyslibColdAtoms.DiluteGas.lowestEnergy w c
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.DiluteGas.lowestEnergy_le`

The lowest energy bounds every wave, also when it does not hold exactly one atom.

```lean
theorem PhyslibColdAtoms.DiluteGas.lowestEnergy_le {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {c : ℝ} (hc : 0 ≤ c)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ) :
  PhyslibColdAtoms.DiluteGas.lowestEnergy w c *
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 2) ^ 2 ≤
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 2) * PhyslibColdAtoms.DiluteGas.linEnergy w ψ +
      c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 4
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hc : 0 ≤ c`
- `hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ`

### `PhyslibColdAtoms.DiluteGas.stateEnergies_nonempty`

```lean
theorem PhyslibColdAtoms.DiluteGas.stateEnergies_nonempty {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c : ℝ} : (PhyslibColdAtoms.DiluteGas.stateEnergies w c).Nonempty
```

## B. Waves that are not negative

### `PhyslibColdAtoms.DiluteGas.softAbs`

A smooth version of `|t|`.

```lean
def PhyslibColdAtoms.DiluteGas.softAbs (ε t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def softAbs (ε t : ℝ) : ℝ := √(t ^ 2 + ε ^ 2) - ε
```

### `PhyslibColdAtoms.DiluteGas.softAbs_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.softAbs_nonneg {ε : ℝ} (t : ℝ) :
  0 ≤ PhyslibColdAtoms.DiluteGas.softAbs ε t
```

### `PhyslibColdAtoms.DiluteGas.sqrt_le_add`

```lean
theorem PhyslibColdAtoms.DiluteGas.sqrt_le_add {ε : ℝ} (hε : 0 < ε) (t : ℝ) : √(t ^ 2 + ε ^ 2) ≤ |t| + ε
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.softAbs_sq_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.softAbs_sq_le {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
  PhyslibColdAtoms.DiluteGas.softAbs ε t ^ 2 ≤ t ^ 2
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.le_softAbs_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.le_softAbs_sq {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
  t ^ 2 - 2 * ε * |t| ≤ PhyslibColdAtoms.DiluteGas.softAbs ε t ^ 2
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_softAbs`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_softAbs {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.DiluteGas.softAbs ε) (t / √(t ^ 2 + ε ^ 2)) t
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.contDiff_softAbs`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_softAbs {ε : ℝ} (hε : 0 < ε) :
  ContDiff ℝ 2 (PhyslibColdAtoms.DiluteGas.softAbs ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.softAbs_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.softAbs_zero {ε : ℝ} (hε : 0 < ε) :
  PhyslibColdAtoms.DiluteGas.softAbs ε 0 = 0
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.slopeSq_softAbs_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.slopeSq_softAbs_le {ε : ℝ} (hε : 0 < ε)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : Differentiable ℝ ψ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.slopeSq (fun y => PhyslibColdAtoms.DiluteGas.softAbs ε (ψ y)) x ≤
    PhyslibColdAtoms.DiluteGas.slopeSq ψ x
```

Hypotheses:

- `hε : 0 < ε`
- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.DiluteGas.exists_trial`

**Waves `ψ ≥ 0` with nearly one atom and nearly the lowest energy.**

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_trial {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {c : ℝ} (hc : 0 ≤ c)
  {ε : ℝ} (hε : 0 < ε) :
  ∃ ψ,
    PhyslibColdAtoms.DiluteGas.IsTest ψ ∧
      (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ ψ x) ∧
        1 - ε ≤ ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 2 ∧
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 2 ≤ 1 ∧
            PhyslibColdAtoms.DiluteGas.linEnergy w ψ +
                c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 4 ≤
              PhyslibColdAtoms.DiluteGas.lowestEnergy w c + ε
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hc : 0 ≤ c`
- `hε : 0 < ε`

## C. Limits of integrals

### `PhyslibColdAtoms.DiluteGas.integrable_of_limit`

The lemma of Fatou, for a bounded sequence of integrals.

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_of_limit {F : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {G : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {B : ℝ}
  (hF : ∀ (n : ℕ), MeasureTheory.Integrable (F n) MeasureTheory.volume)
  (h0 : ∀ (n : ℕ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ F n x)
  (hB : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), F n x ≤ B)
  (hlim :
    ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (G x))) :
  MeasureTheory.Integrable G MeasureTheory.volume
```

Hypotheses:

- `hF : ∀ (n : ℕ), MeasureTheory.Integrable (F n) MeasureTheory.volume`
- `h0 : ∀ (n : ℕ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ F n x`
- `hB : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), F n x ≤ B`
- `hlim : ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (G x))`

### `PhyslibColdAtoms.DiluteGas.tendsto_integral_mul_zero`

If `d → 0` in the mean square and `G` is bounded in the mean square, then `∫dG → 0`.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_integral_mul_zero
  {d G : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hd : ∀ (n : ℕ), MeasureTheory.MemLp (d n) 2 MeasureTheory.volume)
  (h0 :
    Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), d n x ^ 2) Filter.atTop
      (nhds 0))
  (hG : ∀ (n : ℕ), MeasureTheory.MemLp (G n) 2 MeasureTheory.volume) {C : ℝ}
  (hC : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), G n x ^ 2 ≤ C) :
  Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), d n x * G n x) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `hd : ∀ (n : ℕ), MeasureTheory.MemLp (d n) 2 MeasureTheory.volume`
- `h0 : Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), d n x ^ 2) Filter.atTop (nhds 0)`
- `hG : ∀ (n : ℕ), MeasureTheory.MemLp (G n) 2 MeasureTheory.volume`
- `hC : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), G n x ^ 2 ≤ C`

### `PhyslibColdAtoms.DiluteGas.IsTest.memLp`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.memLp {η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsTest η) : MeasureTheory.MemLp η 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.IsTest.memLp_pow_three`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.memLp_pow_three {η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsTest η) :
  MeasureTheory.MemLp (fun x => η x ^ 3) 2 MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.IsTest.exists_bound`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.exists_bound {η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsTest η) :
  ∃ C, 0 ≤ C ∧ ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |η x| ≤ C
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.tendsto_integral_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_integral_one {ψ : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : ∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (ψ n))
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume)
  (hlim :
    Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ n x - φ x) ^ 2)
      Filter.atTop (nhds 0))
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
  Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x * g x) Filter.atTop
    (nhds (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x * g x))
```

Hypotheses:

- `hψ : ∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (ψ n)`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hlim : Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ n x - φ x) ^ 2) Filter.atTop (nhds 0)`
- `hg : MeasureTheory.MemLp g 2 MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.tendsto_integral_two`

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_integral_two {ψ : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : ∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (ψ n))
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume)
  (hN : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 ≤ 1)
  (hlim :
    Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ n x - φ x) ^ 2)
      Filter.atTop (nhds 0))
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hg : Continuous g) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |g x| ≤ C) :
  Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 * g x) Filter.atTop
    (nhds (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * g x))
```

Hypotheses:

- `hψ : ∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (ψ n)`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hN : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 ≤ 1`
- `hlim : Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ n x - φ x) ^ 2) Filter.atTop (nhds 0)`
- `hg : Continuous g`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |g x| ≤ C`

### `PhyslibColdAtoms.DiluteGas.tendsto_integral_three`

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_integral_three {ψ : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : ∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (ψ n))
  (hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume)
  (hlim :
    Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ n x - φ x) ^ 2)
      Filter.atTop (nhds 0))
  {B : ℝ} (hQ : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 4 ≤ B)
  (hφ4 : MeasureTheory.Integrable (fun x => φ x ^ 4) MeasureTheory.volume)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hg : Continuous g) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |g x| ≤ C) :
  Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 3 * g x) Filter.atTop
    (nhds (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 3 * g x))
```

Hypotheses:

- `hψ : ∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (ψ n)`
- `hφ : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hlim : Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ n x - φ x) ^ 2) Filter.atTop (nhds 0)`
- `hQ : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 4 ≤ B`
- `hφ4 : MeasureTheory.Integrable (fun x => φ x ^ 4) MeasureTheory.volume`
- `hg : Continuous g`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), |g x| ≤ C`

## D. A linear term must vanish

### `PhyslibColdAtoms.DiluteGas.linear_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.linear_zero {L : ℝ} {R : ℝ → ℝ} (hR : Continuous R)
  (h : ∀ (t : ℝ), 0 ≤ t * L + t ^ 2 * R t) : L = 0
```

Hypotheses:

- `hR : Continuous R`
- `h : ∀ (t : ℝ), 0 ≤ t * L + t ^ 2 * R t`

## E. A wave plus a small test function

### `PhyslibColdAtoms.DiluteGas.integral_slope_mul`

Integration by parts, with a test function `η`.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_slope_mul {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : ContDiff ℝ 1 ψ) (hη : PhyslibColdAtoms.DiluteGas.IsTest η) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∑ a, (fderiv ℝ ψ x) (Pi.single a 1) * (fderiv ℝ η x) (Pi.single a 1) =
    -∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x * PhyslibColdAtoms.DiluteGas.lapR η x
```

Hypotheses:

- `hψ : ContDiff ℝ 1 ψ`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.compactSupport_lapR`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_lapR {η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hη : PhyslibColdAtoms.DiluteGas.IsTest η) : HasCompactSupport (PhyslibColdAtoms.DiluteGas.lapR η)
```

Hypotheses:

- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.slopeSq_add`

```lean
theorem PhyslibColdAtoms.DiluteGas.slopeSq_add {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η) (t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.slopeSq (fun y => ψ y + t * η y) x =
    PhyslibColdAtoms.DiluteGas.slopeSq ψ x +
        2 * t * ∑ a, (fderiv ℝ ψ x) (Pi.single a 1) * (fderiv ℝ η x) (Pi.single a 1) +
      t ^ 2 * PhyslibColdAtoms.DiluteGas.slopeSq η x
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`
- `hη : Differentiable ℝ η`

### `PhyslibColdAtoms.DiluteGas.IsTest.add_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsTest.add_mul {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ) (hη : PhyslibColdAtoms.DiluteGas.IsTest η) (t : ℝ) :
  PhyslibColdAtoms.DiluteGas.IsTest fun x => ψ x + t * η x
```

Hypotheses:

- `hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.integral_quad`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_quad {A B C : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hA : MeasureTheory.Integrable A MeasureTheory.volume)
  (hB : MeasureTheory.Integrable B MeasureTheory.volume)
  (hC : MeasureTheory.Integrable C MeasureTheory.volume) (r s : ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), A x + r * B x + s * C x =
    ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), A x) +
        r * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), B x) +
      s * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), C x
```

Hypotheses:

- `hA : MeasureTheory.Integrable A MeasureTheory.volume`
- `hB : MeasureTheory.Integrable B MeasureTheory.volume`
- `hC : MeasureTheory.Integrable C MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.linEnergy_add`

```lean
theorem PhyslibColdAtoms.DiluteGas.linEnergy_add {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ) (hη : PhyslibColdAtoms.DiluteGas.IsTest η)
  {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hw : Continuous w) (t : ℝ) :
  (PhyslibColdAtoms.DiluteGas.linEnergy w fun x => ψ x + t * η x) =
    PhyslibColdAtoms.DiluteGas.linEnergy w ψ +
        2 * t *
          ((-∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x * PhyslibColdAtoms.DiluteGas.lapR η x) +
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x * (w x * η x)) +
      t ^ 2 * PhyslibColdAtoms.DiluteGas.linEnergy w η
```

Hypotheses:

- `hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`
- `hw : Continuous w`

### `PhyslibColdAtoms.DiluteGas.integral_sq_add`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_sq_add {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ) (hη : PhyslibColdAtoms.DiluteGas.IsTest η) (t : ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ x + t * η x) ^ 2 =
    ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 2) +
        2 * t * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x * η x) +
      t ^ 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), η x ^ 2
```

Hypotheses:

- `hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

### `PhyslibColdAtoms.DiluteGas.integral_four_add`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_four_add {ψ η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ) (hη : PhyslibColdAtoms.DiluteGas.IsTest η) (t : ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ x + t * η x) ^ 4 =
    ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 4) +
        4 * t * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 3 * η x) +
      t ^ 2 *
        (((6 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x ^ 2 * η x ^ 2) +
            4 * t * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ x * η x ^ 3) +
          t ^ 2 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), η x ^ 4)
```

Hypotheses:

- `hψ : PhyslibColdAtoms.DiluteGas.IsTest ψ`
- `hη : PhyslibColdAtoms.DiluteGas.IsTest η`

## F. The equation of the limit

### `PhyslibColdAtoms.DiluteGas.exists_minimising`

A sequence of waves whose energy goes to the lowest value, with a limit.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_minimising {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  {c : ℝ} (hc : 0 ≤ c) :
  ∃ φ u τ,
    MeasureTheory.MemLp φ 2 MeasureTheory.volume ∧
      (∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsTest (u n)) ∧
        (∀ (n : ℕ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ u n x) ∧
          (∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u n x ^ 2 ≤ 1) ∧
            Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u n x ^ 2)
                Filter.atTop (nhds 1) ∧
              Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (u n x - φ x) ^ 2)
                  Filter.atTop (nhds 0) ∧
                (∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                    Filter.Tendsto (fun n => u n x) Filter.atTop (nhds (φ x))) ∧
                  (∀ (n : ℕ),
                      PhyslibColdAtoms.DiluteGas.linEnergy w (u n) +
                          c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u n x ^ 4 ≤
                        PhyslibColdAtoms.DiluteGas.lowestEnergy w c + 1) ∧
                    Filter.Tendsto (fun n => PhyslibColdAtoms.DiluteGas.linEnergy w (u n))
                        Filter.atTop (nhds τ) ∧
                      Filter.Tendsto
                        (fun n => c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u n x ^ 4)
                        Filter.atTop (nhds (PhyslibColdAtoms.DiluteGas.lowestEnergy w c - τ))
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.DiluteGas.equation_of_ineq`

The energy near its lowest value has no linear term.

```lean
theorem PhyslibColdAtoms.DiluteGas.equation_of_ineq {e τ a b c c₁ c₂ c₃ n₀ k₀ q₀ : ℝ}
  (main :
    ∀ (t : ℝ),
      e * (1 + 2 * t * a + t ^ 2 * n₀) ^ 2 ≤
        (1 + 2 * t * a + t ^ 2 * n₀) * (τ + 2 * t * b + t ^ 2 * k₀) +
          (e - τ + 4 * t * c₃ + t ^ 2 * (c * (6 * c₂ + 4 * t * c₁ + t ^ 2 * q₀)))) :
  b + 2 * c₃ = (2 * e - τ) * a
```

Hypotheses:

- `main : ∀ (t : ℝ), e * (1 + 2 * t * a + t ^ 2 * n₀) ^ 2 ≤ (1 + 2 * t * a + t ^ 2 * n₀) * (τ + 2 * t * b + t ^ 2 * k₀) + (e - τ + 4 * t * c₃ + t ^ 2 * (c * (6 * c₂ + 4 * t * c₁ + t ^ 2 * q₀)))`

### `PhyslibColdAtoms.DiluteGas.exists_weak_state`

**The limit of the waves of lowest energy solves the Gross-Pitaevskii equation**
`-Δφ + wφ + 2cφ³ = νφ`, with the derivatives on a test function `η`.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_weak_state {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  {c : ℝ} (hc : 0 ≤ c) :
  ∃ φ ν,
    MeasureTheory.MemLp φ 2 MeasureTheory.volume ∧
      (∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x) ∧
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1 ∧
          MeasureTheory.Integrable (fun x => w x * φ x ^ 2) MeasureTheory.volume ∧
            MeasureTheory.Integrable (fun x => c * φ x ^ 4) MeasureTheory.volume ∧
              0 ≤ ν ∧
                ∀ (η : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ),
                  PhyslibColdAtoms.DiluteGas.IsTest η →
                    ((-∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                              φ x * PhyslibColdAtoms.DiluteGas.lapR η x) +
                          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x * (w x * η x)) +
                        2 * (c * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 3 * η x) =
                      ν * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x * η x
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hc : 0 ≤ c`
