# A gas divided into cells

Module `PhyslibColdAtoms.DiluteGas.GasCells`, source [`PhyslibColdAtoms/DiluteGas/GasCells.lean`](../../../PhyslibColdAtoms/DiluteGas/GasCells.lean).

## Overview

A gas of any number of atoms in a large cube is divided into cells of side `ℓ`. The repulsion between
atoms of different cells is dropped, which only lowers the energy, and no condition is put on the wave at
the walls of the cells. If `n ≤ p` atoms in one cell have at least the energy `κ n(n-1)`, then `N` atoms
in `M³` cells have at least

  `κ N (k - 1)`, with `k = N/M³` atoms per cell on average,

however the atoms are spread over the cells, provided `p ≥ 2k`. Atoms cannot save energy by crowding into
some cells: a crowded cell is divided into groups of `p` atoms.

## Key results

* `groupDensity` : the energy density of a group of atoms, without the rest.
* `group_ge` : a group in one cell, whatever the other atoms do.
* `cell_ge` : any number of atoms in one cell, `≥ κ ((2k-1)n - k²)`.
* `restrict_boxes` : the large cube as a union of cells.
* `gas_ge` : **the bound above.**

## References

* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998), for the division into cells.

## A. Groups of atoms

### `PhyslibColdAtoms.DiluteGas.region`

Atom `i` in the cube of side `ℓ` with its corner at `t i`.

```lean
def PhyslibColdAtoms.DiluteGas.region.{u_1} {ι : Type u_1} (t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (ℓ : ℝ) : Set (ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
def region (t : ι → Pos 3) (ℓ : ℝ) : Set (ι → Pos 3) := {X | ∀ i, X i - t i ∈ cube ℓ}
```

### `PhyslibColdAtoms.DiluteGas.region_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.region_eq.{u_1} {ι : Type u_1} {ℓ : ℝ}
  (t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.region t ℓ =
    Set.univ.pi fun i => Set.univ.pi fun a => Set.Icc (t i a) (t i a + ℓ)
```

### `PhyslibColdAtoms.DiluteGas.isCompact_region`

```lean
theorem PhyslibColdAtoms.DiluteGas.isCompact_region.{u_1} {ι : Type u_1} {ℓ : ℝ}
  (t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : IsCompact (PhyslibColdAtoms.DiluteGas.region t ℓ)
```

### `PhyslibColdAtoms.DiluteGas.measurableSet_region`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurableSet_region.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ}
  (t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : MeasurableSet (PhyslibColdAtoms.DiluteGas.region t ℓ)
```

### `PhyslibColdAtoms.DiluteGas.groupDensity`

The energy density of the atoms in `A`: their kinetic energy and the repulsion among them. A share `d`
of the kinetic energy is left out where an atom is farther than `R` from all others in `A`.

```lean
def PhyslibColdAtoms.DiluteGas.groupDensity.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d R : ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (A : Finset ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def groupDensity (S : ShortRange) (d R : ℝ) (Ψ : (ι → Pos 3) → ℂ)
    (A : Finset ι) (X : ι → Pos 3) : ℝ :=
  ∑ i ∈ A, (share d R (A.erase i) X (X i) * gradAt i Ψ X +
    ∑ j ∈ A.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.groupDensity_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.groupDensity_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d R : ℝ} (hd1 : d ≤ 1) (A : Finset ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ A X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hd1 : d ≤ 1`

### `PhyslibColdAtoms.DiluteGas.groupDensity_union`

Dropping the repulsion between two groups lowers the energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.groupDensity_union.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d R : ℝ} (hd0 : 0 ≤ d) {A B : Finset ι} (hAB : Disjoint A B)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ A X +
      PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ B X ≤
    PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ (A ∪ B) X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hd0 : 0 ≤ d`
- `hAB : Disjoint A B`

### `PhyslibColdAtoms.DiluteGas.sum_groupDensity_le`

Dropping the repulsion between atoms with different labels.

```lean
theorem PhyslibColdAtoms.DiluteGas.sum_groupDensity_le.{u_1, u_2} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d R : ℝ} (hd0 : 0 ≤ d) {Q : Type u_2} [Fintype Q] [DecidableEq Q] (c : ι → Q)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ∑ q, PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ {i | c i = q} X ≤
    ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hd0 : 0 ≤ d`

### `PhyslibColdAtoms.DiluteGas.measurable_groupDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_groupDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) {d R : ℝ} (A : Finset ι) :
  Measurable (PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ A)
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.integrableOn_groupDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrableOn_groupDensity.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {S : PhyslibColdAtoms.Scattering.ShortRange}
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {P : Set (ι → PhyslibColdAtoms.ManyAtoms.Pos 3)}
  (hP : IsCompact P) (A : Finset ι) :
  MeasureTheory.IntegrableOn (PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ A) P
    MeasureTheory.volume
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hP : IsCompact P`

### `PhyslibColdAtoms.DiluteGas.gradSq_comp_add`

The gradient of a shifted wave.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_comp_add (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ)
  (s x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => φ (y + s)) x =
    PhyslibColdAtoms.ManyAtoms.gradSq φ (x + s)
```

### `PhyslibColdAtoms.DiluteGas.group_ge`

**A group of atoms in one cell**, whatever the others do: a bound for waves of the group alone holds
for the group as a part of the gas.

```lean
theorem PhyslibColdAtoms.DiluteGas.group_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) {t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3}
  {A : Finset ι} {s : PhyslibColdAtoms.ManyAtoms.Pos 3} (hA : ∀ i ∈ A, t i = s) {κ : ℝ} (hκ : 0 ≤ κ)
  (h :
    ∀ (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
      PhyslibColdAtoms.DiluteGas.IsWave S Φ →
        κ *
            ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
              PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Φ Y‖ ^ 2 ≤
          ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
            ∑ k, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ k Y) :
  κ *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
        ‖Ψ X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
      PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ A X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hA : ∀ i ∈ A, t i = s`
- `hκ : 0 ≤ κ`
- `h : ∀ (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Φ → κ * ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Φ Y‖ ^ 2 ≤ ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ k, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ k Y`

## B. One cell

### `PhyslibColdAtoms.DiluteGas.cell_ge`

**Any number of atoms in one cell.** If `n ≤ p` atoms have at least the energy `κ n(n-1)`, then `n`
atoms of any number have at least `κ ((2k-1)n - k²)`, for every `k` with `2k ≤ p`.

```lean
theorem PhyslibColdAtoms.DiluteGas.cell_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) {t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3}
  {s : PhyslibColdAtoms.ManyAtoms.Pos 3} {κ k : ℝ} (hκ : 0 ≤ κ) {p : ℕ} (hp : 0 < p)
  (hkp : 2 * k ≤ ↑p)
  (h :
    ∀ (A : Finset ι),
      A.card ≤ p →
        ∀ (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Φ →
            κ * (↑A.card * (↑A.card - 1)) *
                ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                  PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Φ Y‖ ^ 2 ≤
              ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
                ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ i Y)
  (A : Finset ι) (hA : ∀ i ∈ A, t i = s) :
  κ * ((2 * k - 1) * ↑A.card - k ^ 2) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
        ‖Ψ X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
      PhyslibColdAtoms.DiluteGas.groupDensity S d R Ψ A X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hκ : 0 ≤ κ`
- `hp : 0 < p`
- `hkp : 2 * k ≤ ↑p`
- `h : ∀ (A : Finset ι), A.card ≤ p → ∀ (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Φ → κ * (↑A.card * (↑A.card - 1)) * ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Φ Y‖ ^ 2 ≤ ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ i Y`
- `hA : ∀ i ∈ A, t i = s`

## C. The large cube as a union of cells

### `PhyslibColdAtoms.DiluteGas.corner`

The corner of a cell.

```lean
def PhyslibColdAtoms.DiluteGas.corner (ℓ : ℝ) {M : ℕ} (q : Fin 3 → Fin M) :
  PhyslibColdAtoms.ManyAtoms.Pos 3
```

Definition:

```lean
def corner (ℓ : ℝ) {M : ℕ} (q : Fin 3 → Fin M) : Pos 3 := fun a => (q a : ℝ) * ℓ
```

### `PhyslibColdAtoms.DiluteGas.restrict_boxes`

**The large cube is a union of cells**: an integral over the positions of all atoms is a sum over all
ways to spread them over the cells.

```lean
theorem PhyslibColdAtoms.DiluteGas.restrict_boxes.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ} (hℓ : 0 < ℓ)
  (M : ℕ) :
  MeasureTheory.volume.restrict (PhyslibColdAtoms.DiluteGas.boxes ι (↑M * ℓ)) =
    MeasureTheory.Measure.sum fun c =>
      MeasureTheory.volume.restrict
        (PhyslibColdAtoms.DiluteGas.region (fun i => PhyslibColdAtoms.DiluteGas.corner ℓ (c i)) ℓ)
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.integral_boxes_cells`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_boxes_cells.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) {g : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ}
  (hg :
    ∀ (P : Set (ι → PhyslibColdAtoms.ManyAtoms.Pos 3)),
      IsCompact P → MeasureTheory.IntegrableOn g P MeasureTheory.volume) :
  ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι (↑M * ℓ), g X =
    ∑ c,
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in
        PhyslibColdAtoms.DiluteGas.region (fun i => PhyslibColdAtoms.DiluteGas.corner ℓ (c i)) ℓ,
        g X
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hg : ∀ (P : Set (ι → PhyslibColdAtoms.ManyAtoms.Pos 3)), IsCompact P → MeasureTheory.IntegrableOn g P MeasureTheory.volume`

## D. The gas

### `PhyslibColdAtoms.DiluteGas.gas_ge`

**A gas in a large cube.** If `n ≤ p` atoms in a cell of side `ℓ` have at least the energy `κ n(n-1)`,
then `N` atoms in `M³` cells have at least `κ N (N/M³ - 1)`, provided `p ≥ 2N/M³`. The bound holds for any
`N`, for every wave and however the atoms are spread.

```lean
theorem PhyslibColdAtoms.DiluteGas.gas_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hℓ : 0 < ℓ) {M : ℕ} (hM : 0 < M) {κ : ℝ}
  (hκ : 0 ≤ κ) {p : ℕ} (hp : 0 < p) (hkp : 2 * (↑(Fintype.card ι) / ↑M ^ 3) ≤ ↑p)
  (h :
    ∀ (A : Finset ι),
      A.card ≤ p →
        ∀ (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Φ →
            κ * (↑A.card * (↑A.card - 1)) *
                ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                  PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Φ Y‖ ^ 2 ≤
              ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
                ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ i Y) :
  κ * (↑(Fintype.card ι) * (↑(Fintype.card ι) / ↑M ^ 3 - 1)) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι (↑M * ℓ),
        ‖Ψ X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι (↑M * ℓ),
      ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hℓ : 0 < ℓ`
- `hM : 0 < M`
- `hκ : 0 ≤ κ`
- `hp : 0 < p`
- `hkp : 2 * (↑(Fintype.card ι) / ↑M ^ 3) ≤ ↑p`
- `h : ∀ (A : Finset ι), A.card ≤ p → ∀ (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Φ → κ * (↑A.card * (↑A.card - 1)) * ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Φ Y‖ ^ 2 ≤ ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ i Y`
