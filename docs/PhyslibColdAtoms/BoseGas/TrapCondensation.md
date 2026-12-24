# Bose-Einstein condensation of an ideal gas in a harmonic trap

Module `PhyslibColdAtoms.BoseGas.TrapCondensation`, source [`PhyslibColdAtoms/BoseGas/TrapCondensation.lean`](../../../PhyslibColdAtoms/BoseGas/TrapCondensation.lean).

## Overview

`N` bosons without interactions share the levels of a harmonic trap in `d ≥ 2` dimensions. With
`xᵢ = ħωᵢ/kT` the level `n : Fin d → ℕ` lies `∑ xᵢ nᵢ` above the lowest one, in units of `kT`, and
holds `z e^{-∑ xᵢ nᵢ} / (1 - z e^{-∑ xᵢ nᵢ})` atoms on average. The fugacity `z = e^{(μ - E₀)/kT}`
is measured from the lowest level and is fixed by the number of atoms.

The usual treatment replaces the sum over levels by an integral over a smooth density of states.
That step is **not** assumed here: the sum itself is shown to have the textbook limit.

## Key results

* `hasSum_excited` : the atoms outside the lowest level number
  `∑ₖ zᵏ (∏ᵢ 1/(1 - e^{-k xᵢ}) - 1)`, a finite number even at `z = 1`.
* `excited_le_saturated` : the excited levels saturate.
* `existsUnique_fugacity` : each `N > 0` fixes one fugacity `0 < z < 1`.
* `tendsto_excited` : `(∏ᵢ xᵢ) · (atoms in excited levels) → ζ(d)` as the level spacing becomes small
  compared with `kT` and `z → 1`.
* `tendsto_condensed` : with `N ∏ᵢ xᵢ → ν`, the lowest level holds `max 0 (ν - ζ(d))` in the same
  units.

## A. Boltzmann sums over the trap levels

### `PhyslibColdAtoms.hasSum_boltzmann`

The sum of `e^{-∑ xᵢ nᵢ}` over all levels is a product of geometric series.

```lean
theorem PhyslibColdAtoms.hasSum_boltzmann {d : ℕ} {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i) :
  HasSum (fun n => Real.exp (-PhyslibColdAtoms.excitation x n)) (∏ i, (1 - Real.exp (-x i))⁻¹)
```

Hypotheses:

- `hx : ∀ (i : Fin d), 0 < x i`

### `PhyslibColdAtoms.boltz`

`∏ᵢ 1/(1 - e^{-k xᵢ})`, the sum of `e^{-k ∑ xᵢ nᵢ}` over all levels.

```lean
def PhyslibColdAtoms.boltz {d : ℕ} (x : Fin d → ℝ) (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def boltz (x : Fin d → ℝ) (k : ℝ) : ℝ := ∏ i, (1 - exp (-(k * x i)))⁻¹
```

### `PhyslibColdAtoms.hasSum_boltz`

```lean
theorem PhyslibColdAtoms.hasSum_boltz {d : ℕ} {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i) {k : ℝ}
  (hk : 0 < k) :
  HasSum (fun n => Real.exp (-(k * PhyslibColdAtoms.excitation x n))) (PhyslibColdAtoms.boltz x k)
```

Hypotheses:

- `hx : ∀ (i : Fin d), 0 < x i`
- `hk : 0 < k`

### `PhyslibColdAtoms.hasSum_boltz_excited`

```lean
theorem PhyslibColdAtoms.hasSum_boltz_excited {d : ℕ} {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i) {k : ℝ}
  (hk : 0 < k) :
  HasSum (fun n => if n = 0 then 0 else Real.exp (-(k * PhyslibColdAtoms.excitation x n)))
    (PhyslibColdAtoms.boltz x k - 1)
```

Hypotheses:

- `hx : ∀ (i : Fin d), 0 < x i`
- `hk : 0 < k`

### `PhyslibColdAtoms.one_le_boltz`

```lean
theorem PhyslibColdAtoms.one_le_boltz {d : ℕ} {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i) {k : ℝ}
  (hk : 0 < k) : 0 ≤ PhyslibColdAtoms.boltz x k - 1
```

Hypotheses:

- `hx : ∀ (i : Fin d), 0 < x i`
- `hk : 0 < k`

### `PhyslibColdAtoms.boundConst`

The constant `d · d! · e` in the bound below.

```lean
def PhyslibColdAtoms.boundConst (d : ℕ) : ℝ
```

Definition:

```lean
noncomputable def boundConst (d : ℕ) : ℝ := d * (d ! * exp 1)
```

### `PhyslibColdAtoms.boltz_sub_one_le`

**The excited levels are summable in `k`**: the sum over them is at most `d · d! · e / (kc)ᵈ`,
where `c` is a lower bound on the `xᵢ`.

```lean
theorem PhyslibColdAtoms.boltz_sub_one_le {d : ℕ} {x : Fin d → ℝ} {c k : ℝ} (hc : 0 < c)
  (hcx : ∀ (i : Fin d), c ≤ x i) (hk : 0 < k) :
  PhyslibColdAtoms.boltz x k - 1 ≤ PhyslibColdAtoms.boundConst d / (k * c) ^ d
```

Hypotheses:

- `hc : 0 < c`
- `hcx : ∀ (i : Fin d), c ≤ x i`
- `hk : 0 < k`

## B. The atoms outside the lowest level

### `PhyslibColdAtoms.occupation`

Mean number of atoms in level `n` at fugacity `z`, measured from the lowest level.

```lean
def PhyslibColdAtoms.occupation {d : ℕ} (x : Fin d → ℝ) (z : ℝ) (n : Fin d → ℕ) : ℝ
```

Definition:

```lean
noncomputable def occupation (x : Fin d → ℝ) (z : ℝ) (n : Fin d → ℕ) : ℝ :=
  z * exp (-excitation x n) / (1 - z * exp (-excitation x n))
```

### `PhyslibColdAtoms.occupation_eq_bose`

This is the Bose occupation with `(E - μ)/kT = ∑ xᵢ nᵢ - log z`.

```lean
theorem PhyslibColdAtoms.occupation_eq_bose {d : ℕ} (x : Fin d → ℝ) {z : ℝ} (hz : 0 < z) (n : Fin d → ℕ) :
  PhyslibColdAtoms.occupation x z n =
    PhyslibColdAtoms.bose (PhyslibColdAtoms.excitation x n - Real.log z)
```

Hypotheses:

- `hz : 0 < z`

### `PhyslibColdAtoms.occupation_zero`

```lean
theorem PhyslibColdAtoms.occupation_zero {d : ℕ} (x : Fin d → ℝ) (z : ℝ) :
  PhyslibColdAtoms.occupation x z 0 = z / (1 - z)
```

### `PhyslibColdAtoms.excited`

Mean number of atoms outside the lowest level.

```lean
def PhyslibColdAtoms.excited {d : ℕ} (x : Fin d → ℝ) (z : ℝ) : ℝ
```

Definition:

```lean
noncomputable def excited (x : Fin d → ℝ) (z : ℝ) : ℝ :=
  ∑' n : Fin d → ℕ, if n = 0 then 0 else occupation x z n
```

### `PhyslibColdAtoms.series`

The same number as a series in the fugacity.

```lean
def PhyslibColdAtoms.series {d : ℕ} (x : Fin d → ℝ) (z : ℝ) : ℝ
```

Definition:

```lean
noncomputable def series (x : Fin d → ℝ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ (k + 1) * (boltz x (k + 1) - 1)
```

### `PhyslibColdAtoms.exists_lower_bound`

```lean
theorem PhyslibColdAtoms.exists_lower_bound {d : ℕ} {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i) :
  ∃ c, 0 < c ∧ ∀ (i : Fin d), c ≤ x i
```

Hypotheses:

- `hx : ∀ (i : Fin d), 0 < x i`

### `PhyslibColdAtoms.summable_series`

```lean
theorem PhyslibColdAtoms.summable_series {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
  Summable fun k => z ^ (k + 1) * (PhyslibColdAtoms.boltz x (↑k + 1) - 1)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hz1 : z ≤ 1`

### `PhyslibColdAtoms.hasSum_excited`

**Atoms outside the lowest level**, for any fugacity up to and including `z = 1`:
`∑ₖ zᵏ (∏ᵢ 1/(1 - e^{-k xᵢ}) - 1)` with `k ≥ 1`.

```lean
theorem PhyslibColdAtoms.hasSum_excited {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
  HasSum (fun n => if n = 0 then 0 else PhyslibColdAtoms.occupation x z n)
    (PhyslibColdAtoms.series x z)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hz1 : z ≤ 1`

### `PhyslibColdAtoms.excited_eq_series`

```lean
theorem PhyslibColdAtoms.excited_eq_series {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
  (hx : ∀ (i : Fin d), 0 < x i) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
  PhyslibColdAtoms.excited x z = PhyslibColdAtoms.series x z
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hz1 : z ≤ 1`

### `PhyslibColdAtoms.excited_mono`

```lean
theorem PhyslibColdAtoms.excited_mono {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ 1) :
  PhyslibColdAtoms.excited x z ≤ PhyslibColdAtoms.excited x w
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hzw : z ≤ w`
- `hw : w ≤ 1`

### `PhyslibColdAtoms.excited_nonneg`

```lean
theorem PhyslibColdAtoms.excited_nonneg {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ PhyslibColdAtoms.excited x z
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hz1 : z ≤ 1`

### `PhyslibColdAtoms.excited_le_saturated`

**Saturation.** However many atoms there are, the excited levels hold at most `excited x 1`,
which depends on the trap and the temperature only. The rest sit in the lowest level.

```lean
theorem PhyslibColdAtoms.excited_le_saturated {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
  (hx : ∀ (i : Fin d), 0 < x i) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
  PhyslibColdAtoms.excited x z ≤ PhyslibColdAtoms.excited x 1
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hz1 : z ≤ 1`

## C. The number of atoms fixes the fugacity

### `PhyslibColdAtoms.total`

Mean total number of atoms at fugacity `z`.

```lean
def PhyslibColdAtoms.total {d : ℕ} (x : Fin d → ℝ) (z : ℝ) : ℝ
```

Definition:

```lean
noncomputable def total (x : Fin d → ℝ) (z : ℝ) : ℝ := z / (1 - z) + excited x z
```

### `PhyslibColdAtoms.hasSum_total`

The total is the sum of the Bose occupations of all levels.

```lean
theorem PhyslibColdAtoms.hasSum_total {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1) :
  HasSum (PhyslibColdAtoms.occupation x z) (PhyslibColdAtoms.total x z)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hz : 0 ≤ z`
- `hz1 : z < 1`

### `PhyslibColdAtoms.ground_lt_ground`

```lean
theorem PhyslibColdAtoms.ground_lt_ground {z w : ℝ} (hzw : z < w) (hw : w < 1) : z / (1 - z) < w / (1 - w)
```

Hypotheses:

- `hzw : z < w`
- `hw : w < 1`

### `PhyslibColdAtoms.total_strictMonoOn`

```lean
theorem PhyslibColdAtoms.total_strictMonoOn {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
  (hx : ∀ (i : Fin d), 0 < x i) : StrictMonoOn (PhyslibColdAtoms.total x) (Set.Ico 0 1)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`

### `PhyslibColdAtoms.continuousOn_excited`

```lean
theorem PhyslibColdAtoms.continuousOn_excited {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
  (hx : ∀ (i : Fin d), 0 < x i) : ContinuousOn (PhyslibColdAtoms.excited x) (Set.Icc 0 1)
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`

### `PhyslibColdAtoms.existsUnique_fugacity`

**One fugacity for each number of atoms.**

```lean
theorem PhyslibColdAtoms.existsUnique_fugacity {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ}
  (hx : ∀ (i : Fin d), 0 < x i) {N : ℝ} (hN : 0 < N) :
  ∃! z, (0 < z ∧ z < 1) ∧ PhyslibColdAtoms.total x z = N
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hN : 0 < N`

### `PhyslibColdAtoms.fugacity`

The fugacity of `N` atoms in thermal equilibrium: the solution of `total x z = N` in `(0, 1)`,
and `0` if there is none.

```lean
def PhyslibColdAtoms.fugacity {d : ℕ} (x : Fin d → ℝ) (N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def fugacity (x : Fin d → ℝ) (N : ℝ) : ℝ :=
  if h : ∃ z, (0 < z ∧ z < 1) ∧ total x z = N then h.choose else 0
```

### `PhyslibColdAtoms.fugacity_spec`

```lean
theorem PhyslibColdAtoms.fugacity_spec {d : ℕ} (hd : 2 ≤ d) {x : Fin d → ℝ} (hx : ∀ (i : Fin d), 0 < x i)
  {N : ℝ} (hN : 0 < N) :
  (0 < PhyslibColdAtoms.fugacity x N ∧ PhyslibColdAtoms.fugacity x N < 1) ∧
    PhyslibColdAtoms.total x (PhyslibColdAtoms.fugacity x N) = N
```

Hypotheses:

- `hd : 2 ≤ d`
- `hx : ∀ (i : Fin d), 0 < x i`
- `hN : 0 < N`

## D. Many atoms, close levels

### `PhyslibColdAtoms.tendsto_boltz`

```lean
theorem PhyslibColdAtoms.tendsto_boltz {d : ℕ} {w : Fin d → ℝ} (hw : ∀ (i : Fin d), 0 < w i) (hd : d ≠ 0)
  {k : ℝ} (hk : 0 < k) :
  Filter.Tendsto (fun s => s ^ d * (PhyslibColdAtoms.boltz (fun i => s * w i) k - 1))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / ∏ i, w i) * (1 / k ^ d)))
```

Hypotheses:

- `hw : ∀ (i : Fin d), 0 < w i`
- `hd : d ≠ 0`
- `hk : 0 < k`

### `PhyslibColdAtoms.tendsto_excited`

**The excited levels hold `ζ(d) / ∏ᵢ xᵢ` atoms at saturation**, once the level spacings
`xᵢ = s wᵢ` are small compared with `kT`. For `d = 3` this is `N_ex = ζ(3) (kT/ħω̄)³`. The sum over
levels is not replaced by an integral anywhere.

```lean
theorem PhyslibColdAtoms.tendsto_excited.{u_1} {d : ℕ} {ι : Type u_1} {l : Filter ι} (hd : 2 ≤ d)
  {w : Fin d → ℝ} (hw : ∀ (i : Fin d), 0 < w i) {s z : ι → ℝ}
  (hs : Filter.Tendsto s l (nhdsWithin 0 (Set.Ioi 0))) (hz : ∀ᶠ (i : ι) in l, 0 ≤ z i ∧ z i ≤ 1)
  (hz1 : Filter.Tendsto z l (nhds 1)) :
  Filter.Tendsto (fun i => s i ^ d * PhyslibColdAtoms.excited (fun j => s i * w j) (z i)) l
    (nhds (PhyslibColdAtoms.zetaSum d / ∏ j, w j))
```

Hypotheses:

- `hd : 2 ≤ d`
- `hw : ∀ (i : Fin d), 0 < w i`
- `hs : Filter.Tendsto s l (nhdsWithin 0 (Set.Ioi 0))`
- `hz : ∀ᶠ (i : ι) in l, 0 ≤ z i ∧ z i ≤ 1`
- `hz1 : Filter.Tendsto z l (nhds 1)`

### `PhyslibColdAtoms.tendsto_condensed`

**Bose-Einstein condensation.** Let the level spacings `xᵢ = s wᵢ` go to zero while
`N sᵈ → ν`. Then the lowest level holds `max 0 (ν - ζ(d)/∏ wᵢ)` atoms in units of `s⁻ᵈ`: nothing of
order `N` below the critical number, and every atom beyond it.

```lean
theorem PhyslibColdAtoms.tendsto_condensed.{u_1} {d : ℕ} {ι : Type u_1} {l : Filter ι} (hd : 2 ≤ d)
  {w : Fin d → ℝ} (hw : ∀ (i : Fin d), 0 < w i) {s z N : ι → ℝ} {ν : ℝ}
  (hs : Filter.Tendsto s l (nhdsWithin 0 (Set.Ioi 0))) (hz : ∀ᶠ (i : ι) in l, 0 < z i ∧ z i < 1)
  (hN : ∀ᶠ (i : ι) in l, PhyslibColdAtoms.total (fun j => s i * w j) (z i) = N i)
  (hν : Filter.Tendsto (fun i => N i * s i ^ d) l (nhds ν)) :
  Filter.Tendsto (fun i => s i ^ d * (z i / (1 - z i))) l
    (nhds (max 0 (ν - PhyslibColdAtoms.zetaSum d / ∏ j, w j)))
```

Hypotheses:

- `hd : 2 ≤ d`
- `hw : ∀ (i : Fin d), 0 < w i`
- `hs : Filter.Tendsto s l (nhdsWithin 0 (Set.Ioi 0))`
- `hz : ∀ᶠ (i : ι) in l, 0 < z i ∧ z i < 1`
- `hN : ∀ᶠ (i : ι) in l, PhyslibColdAtoms.total (fun j => s i * w j) (z i) = N i`
- `hν : Filter.Tendsto (fun i => N i * s i ^ d) l (nhds ν)`

### `PhyslibColdAtoms.tendsto_condensed_fraction`

The same as a fraction of all atoms: `max 0 (1 - ζ(d) / (ν ∏ wᵢ))`.

```lean
theorem PhyslibColdAtoms.tendsto_condensed_fraction.{u_1} {d : ℕ} {ι : Type u_1} {l : Filter ι} (hd : 2 ≤ d)
  {w : Fin d → ℝ} (hw : ∀ (i : Fin d), 0 < w i) {s z N : ι → ℝ} {ν : ℝ} (hν0 : 0 < ν)
  (hs : Filter.Tendsto s l (nhdsWithin 0 (Set.Ioi 0))) (hz : ∀ᶠ (i : ι) in l, 0 < z i ∧ z i < 1)
  (hN : ∀ᶠ (i : ι) in l, PhyslibColdAtoms.total (fun j => s i * w j) (z i) = N i)
  (hν : Filter.Tendsto (fun i => N i * s i ^ d) l (nhds ν)) :
  Filter.Tendsto (fun i => z i / (1 - z i) / N i) l
    (nhds (max 0 (1 - PhyslibColdAtoms.zetaSum d / (ν * ∏ j, w j))))
```

Hypotheses:

- `hd : 2 ≤ d`
- `hw : ∀ (i : Fin d), 0 < w i`
- `hν0 : 0 < ν`
- `hs : Filter.Tendsto s l (nhdsWithin 0 (Set.Ioi 0))`
- `hz : ∀ᶠ (i : ι) in l, 0 < z i ∧ z i < 1`
- `hN : ∀ᶠ (i : ι) in l, PhyslibColdAtoms.total (fun j => s i * w j) (z i) = N i`
- `hν : Filter.Tendsto (fun i => N i * s i ^ d) l (nhds ν)`
