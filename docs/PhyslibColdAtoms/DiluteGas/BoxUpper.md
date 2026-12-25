# `N` atoms in a box: a wave that reaches the coupling `4πħ²a/m`

Module `PhyslibColdAtoms.DiluteGas.BoxUpper`, source [`PhyslibColdAtoms/DiluteGas/BoxUpper.lean`](../../../PhyslibColdAtoms/DiluteGas/BoxUpper.lean).

## Overview

The bound of `BoxEnergy` cannot be improved in a large box: the product of the wave of `PairTrial` over
all pairs of atoms (a Jastrow wave)

  `Φ(x₁, …, x_N) = ∏_{pairs} f(|xᵢ - xⱼ|)`

is unchanged when atoms are exchanged, and has the energy `(g/2) N(N-1)/ℓ³` up to a factor near one and to
terms of order `1/ℓ⁶` from three atoms close together.

## Key results

* `jastrow` : the wave; `jastrow_symm`, `isWave_jastrow`.
* `mean_jastrow_energy_le`, `mean_jastrow_norm_ge` : its energy and its norm.

## References

* R. Jastrow, Phys. Rev. 98, 1479 (1955), for the product over pairs.
* F. J. Dyson, Phys. Rev. 106, 20 (1957), for a bound from above on the energy of a gas of hard spheres.

## A. The wave

### `PhyslibColdAtoms.DiluteGas.pairs`

The pairs of different atoms.

```lean
def PhyslibColdAtoms.DiluteGas.pairs.{u_2} (ι : Type u_2) [Fintype ι] [DecidableEq ι] : Finset (Sym2 ι)
```

Definition:

```lean
def pairs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (Sym2 ι) := univ.filter fun e => ¬ e.IsDiag
```

### `PhyslibColdAtoms.DiluteGas.pairFactor`

The wave of one pair in a configuration of all atoms.

```lean
def PhyslibColdAtoms.DiluteGas.pairFactor.{u_1} {ι : Type u_1}
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  Sym2 ι → ℝ
```

Definition:

```lean
noncomputable def pairFactor (S : ShortRange) (η : ℝ) (X : ι → Pos 3) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j => pairTrial S η (eucl (X i - X j)), fun i j => by
    simp only [eucl_sub_comm (X i) (X j)]⟩
```

### `PhyslibColdAtoms.DiluteGas.pairFactor_mk`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairFactor_mk.{u_1} {ι : Type u_1}
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (i j : ι) :
  PhyslibColdAtoms.DiluteGas.pairFactor S η X s(i, j) =
    PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))
```

### `PhyslibColdAtoms.DiluteGas.jastrow`

**The product over all pairs.**

```lean
def PhyslibColdAtoms.DiluteGas.jastrow.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ℝ
```

Definition:

```lean
noncomputable def jastrow (S : ShortRange) (η : ℝ) (X : ι → Pos 3) : ℝ :=
  ∏ e ∈ pairs ι, pairFactor S η X e
```

### `PhyslibColdAtoms.DiluteGas.jastrow_symm`

Exchanging atoms changes nothing.

```lean
theorem PhyslibColdAtoms.DiluteGas.jastrow_symm.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (σ : Equiv.Perm ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.jastrow S η (X ∘ ⇑σ) = PhyslibColdAtoms.DiluteGas.jastrow S η X
```

### `PhyslibColdAtoms.DiluteGas.jastrow_split`

The factors with atom `i`, and all the others.

```lean
theorem PhyslibColdAtoms.DiluteGas.jastrow_split.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.jastrow S η X =
    (∏ j ∈ Finset.univ.erase i,
        PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))) *
      ∏ e ∈ PhyslibColdAtoms.DiluteGas.pairs ι with i ∉ e,
        PhyslibColdAtoms.DiluteGas.pairFactor S η X e
```

### `PhyslibColdAtoms.DiluteGas.pairFactor_mem`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairFactor_mem.{u_1} {ι : Type u_1}
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (e : Sym2 ι) :
  0 ≤ PhyslibColdAtoms.DiluteGas.pairFactor S η X e ∧
    PhyslibColdAtoms.DiluteGas.pairFactor S η X e ≤ 1
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.jastrow_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.jastrow_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.jastrow S η X
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.jastrow_le`

The wave is at most each of its factors.

```lean
theorem PhyslibColdAtoms.DiluteGas.jastrow_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) {i j : ι} (hij : i ≠ j) :
  PhyslibColdAtoms.DiluteGas.jastrow S η X ≤
    PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hij : i ≠ j`

### `PhyslibColdAtoms.DiluteGas.contDiff_jastrow`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_jastrow.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) : ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.jastrow S η)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.isWave_jastrow`

The product wave is an admissible wave of `N` atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.isWave_jastrow.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) :
  PhyslibColdAtoms.DiluteGas.IsWave S fun X => ↑(PhyslibColdAtoms.DiluteGas.jastrow S η X)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.gradSq_prod_le`

A product of functions of one atom, each between zero and one: its gradient is at most the sum of the
gradients of the factors.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_prod_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) (J : Finset ι) (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) {c : ℝ}
  (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq
      (fun x =>
        ↑(c *
            ∏ j ∈ J,
              PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (x - y j))))
      x ≤
    (∑ j ∈ J,
        |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η
            (PhyslibColdAtoms.DiluteGas.eucl (x - y j))|) ^
      2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hc0 : 0 ≤ c`
- `hc1 : c ≤ 1`

### `PhyslibColdAtoms.DiluteGas.atomDensity_jastrow_le`

**The energy density of the product wave**: a sum over pairs, and terms with three atoms close
together.

```lean
theorem PhyslibColdAtoms.DiluteGas.atomDensity_jastrow_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ}
  (hη : 0 < η) (hη4 : 4 * η < 1) (i : ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.atomDensity S (fun X => ↑(PhyslibColdAtoms.DiluteGas.jastrow S η X)) i
      X ≤
    ∑ j ∈ Finset.univ.erase i,
        (PhyslibColdAtoms.DiluteGas.pairTrialSlope S η
              (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) ^
            2 +
          S.U (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) *
            PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) ^
              2) +
      ∑ j ∈ Finset.univ.erase i,
        ∑ k ∈ (Finset.univ.erase i).erase j,
          |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η
                (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))| *
            |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η
                (PhyslibColdAtoms.DiluteGas.eucl (X i - X k))|
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`

## B. Averages over the cube

### `PhyslibColdAtoms.DiluteGas.lintegral_pair_le`

The average of a function of the distance between two atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_pair_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ℓ : ℝ} (hℓ : 0 < ℓ) {h : ℝ → ℝ} (hh : Measurable h) {K : ℝ}
  (hhK :
    ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        ENNReal.ofReal (h (PhyslibColdAtoms.DiluteGas.eucl x)) ≤
      ENNReal.ofReal K)
  {i j : ι} (hij : i ≠ j) :
  (∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
        (h
          (PhyslibColdAtoms.DiluteGas.eucl
            (X i -
              X j))) ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) ≤
    ENNReal.ofReal (K / ℓ ^ 3)
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hh : Measurable h`
- `hhK : ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ENNReal.ofReal (h (PhyslibColdAtoms.DiluteGas.eucl x)) ≤ ENNReal.ofReal K`
- `hij : i ≠ j`

### `PhyslibColdAtoms.DiluteGas.lintegral_two_pairs_le`

Two distances from one atom are independent up to the walls.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_two_pairs_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ℓ : ℝ} (hℓ : 0 < ℓ) {h : ℝ → ℝ} (hh : Measurable h) {K : ℝ} (hK : 0 ≤ K)
  (hhK :
    ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        ENNReal.ofReal (h (PhyslibColdAtoms.DiluteGas.eucl x)) ≤
      ENNReal.ofReal K)
  {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
  (∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal (h (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))) *
        ENNReal.ofReal
          (h
            (PhyslibColdAtoms.DiluteGas.eucl
              (X i -
                X k))) ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) ≤
    ENNReal.ofReal ((K / ℓ ^ 3) ^ 2)
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hh : Measurable h`
- `hK : 0 ≤ K`
- `hhK : ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ENNReal.ofReal (h (PhyslibColdAtoms.DiluteGas.eucl x)) ≤ ENNReal.ofReal K`
- `hij : i ≠ j`
- `hik : i ≠ k`
- `hjk : j ≠ k`

### `PhyslibColdAtoms.DiluteGas.integrable_mean`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_mean.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ} (hℓ : 0 < ℓ)
  {g : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ}
  (hg : MeasureTheory.IntegrableOn g (PhyslibColdAtoms.DiluteGas.boxes ι ℓ) MeasureTheory.volume) :
  MeasureTheory.Integrable g
    (MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ)
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hg : MeasureTheory.IntegrableOn g (PhyslibColdAtoms.DiluteGas.boxes ι ℓ) MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.one_sub_sum_le_prod`

`∏(1 - tₑ) ≥ 1 - ∑ tₑ` for numbers between zero and one.

```lean
theorem PhyslibColdAtoms.DiluteGas.one_sub_sum_le_prod.{u_2} {α : Type u_2} (s : Finset α) {t : α → ℝ}
  (h0 : ∀ e ∈ s, 0 ≤ t e) (h1 : ∀ e ∈ s, t e ≤ 1) : 1 - ∑ e ∈ s, (1 - t e) ≤ ∏ e ∈ s, t e
```

Hypotheses:

- `h0 : ∀ e ∈ s, 0 ≤ t e`
- `h1 : ∀ e ∈ s, t e ≤ 1`

### `PhyslibColdAtoms.DiluteGas.slopeMass`

The bound on `∫ |∇f|` of `lintegral_slope_le`.

```lean
def PhyslibColdAtoms.DiluteGas.slopeMass (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) : ℝ
```

Definition:

```lean
noncomputable def slopeMass (S : ShortRange) (η : ℝ) : ℝ :=
  4 / 3 * Real.pi * (trialRange S η + 1) ^ 3 + 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)
```

### `PhyslibColdAtoms.DiluteGas.trialRange_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.trialRange_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} :
  0 ≤ PhyslibColdAtoms.DiluteGas.trialRange S η
```

### `PhyslibColdAtoms.DiluteGas.measurable_pairTrial'`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_pairTrial' (S : PhyslibColdAtoms.Scattering.ShortRange)
  {η : ℝ} : Measurable (PhyslibColdAtoms.DiluteGas.pairTrial S η)
```

### `PhyslibColdAtoms.DiluteGas.slopeMass_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.slopeMass_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη4 : 4 * η < 1) :
  0 ≤ PhyslibColdAtoms.DiluteGas.slopeMass S η
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.mean_jastrow_energy_le`

**The energy of the product wave**: `(g/2)N(N-1)/ℓ³` in units of `ħ²/2m`, up to the factor
`1/(1-4η)²` and a term of order `1/ℓ⁶`.

```lean
theorem PhyslibColdAtoms.DiluteGas.mean_jastrow_energy_le.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ℓ : ℝ} (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (hℓ : 0 < ℓ) :
  (∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∑ i,
        PhyslibColdAtoms.DiluteGas.atomDensity S
          (fun X => ↑(PhyslibColdAtoms.DiluteGas.jastrow S η X)) i
          X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) ≤
    ↑(Fintype.card ι) * (↑(Fintype.card ι) - 1) *
        (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / ℓ ^ 3) +
      ↑(Fintype.card ι) ^ 3 * (PhyslibColdAtoms.DiluteGas.slopeMass S η / ℓ ^ 3) ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.mean_jastrow_norm_ge`

**The norm of the product wave** is close to one in a large cube.

```lean
theorem PhyslibColdAtoms.DiluteGas.mean_jastrow_norm_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ℓ : ℝ} (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (hℓ : 0 < ℓ) :
  1 -
      ↑(Fintype.card ι) ^ 2 *
        (4 / 3 * Real.pi * (PhyslibColdAtoms.DiluteGas.trialRange S η + 1) ^ 3 / ℓ ^ 3) ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ‖↑(PhyslibColdAtoms.DiluteGas.jastrow S η X)‖ ^
        2 ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hℓ : 0 < ℓ`
