# A trapped gas in small cells

Module `PhyslibColdAtoms.DiluteGas.TrapCells`, source [`PhyslibColdAtoms/DiluteGas/TrapCells.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapCells.lean).

## Overview

With the condensate `Φ` taken out of the wave (`TrapWave`), the atoms move without a trap but with the
weight `∏ Φ²`. Space is divided into cells of side `ℓ`, small enough that `Φ` hardly changes across one of
them, and large enough to hold many atoms. The bound for a group of `n ≤ p` atoms in one cell,
`κ n(n-1)`, then holds with the weight as well, up to the factor `(min Φ²/max Φ²)ᵖ`.

A cell `z` may hold any number of atoms, so `n(n-1) ≥ (2k-1)n - k²` is used, with a number `k = k_z` that
can be chosen for each cell. The best choice is the number of atoms that the condensate has there. Far out
`k = 0`, and only the sign of the energy matters.

## Key results

* `tangent_ge` : any number of atoms, from groups of at most `p`.
* `weighted_group_ge` : a group in one cell, with the weight.
* `integral_shift_cells` : space as a union of cells.
* `trapped_ge` : **a bound for the energy of a trapped gas**, for every wave with compact support.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000), for the division into cells with a
  slowly varying density.

## A. Any number of atoms from small groups

### `PhyslibColdAtoms.DiluteGas.tangent_ge`

If every group of `n ≤ p` atoms has at least `κ n(n-1)`, and groups only add energy to one another, then
any number `n` of atoms has at least `κ ((2k-1)n - k²)`, for every `k` with `2k ≤ p`.

```lean
theorem PhyslibColdAtoms.DiluteGas.tangent_ge.{u_1} {ι : Type u_1} [DecidableEq ι] {D : Finset ι → ℝ}
  {κ k I : ℝ} (hκ : 0 ≤ κ) (hI : 0 ≤ I) {p : ℕ} (hp : 0 < p) (hkp : 2 * k ≤ ↑p) {A₀ : Finset ι}
  (hadd : ∀ (A B : Finset ι), Disjoint A B → D A + D B ≤ D (A ∪ B))
  (base : ∀ A ⊆ A₀, A.card ≤ p → κ * (↑A.card * (↑A.card - 1)) * I ≤ D A) :
  κ * ((2 * k - 1) * ↑A₀.card - k ^ 2) * I ≤ D A₀
```

Hypotheses:

- `hκ : 0 ≤ κ`
- `hI : 0 ≤ I`
- `hp : 0 < p`
- `hkp : 2 * k ≤ ↑p`
- `hadd : ∀ (A B : Finset ι), Disjoint A B → D A + D B ≤ D (A ∪ B)`
- `base : ∀ A ⊆ A₀, A.card ≤ p → κ * (↑A.card * (↑A.card - 1)) * I ≤ D A`

## B. One cell

### `PhyslibColdAtoms.DiluteGas.gradAt_others`

The weight of the atoms outside of a group is a constant for the group.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradAt_others.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {F : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hF : ContDiff ℝ 1 F) {A : Finset ι} {i : ι} (hi : i ∈ A)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.gradAt i (fun X => ↑(∏ k ∈ Finset.univ \ A, Φ (X k)) * F X) X =
    (∏ k ∈ Finset.univ \ A, Φ (X k)) ^ 2 * PhyslibColdAtoms.DiluteGas.gradAt i F X
```

Hypotheses:

- `hF : ContDiff ℝ 1 F`
- `hi : i ∈ A`

### `PhyslibColdAtoms.DiluteGas.weighted_group_ge`

**A group of atoms in one cell, with the weight `∏ Φ²` of all atoms.** The bound without the weight
holds up to the largest ratio of the weights of the group.

```lean
theorem PhyslibColdAtoms.DiluteGas.weighted_group_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 1 Φ) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
  (hd1 : d ≤ 1) {F : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hF : PhyslibColdAtoms.DiluteGas.IsWave S F) {t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3}
  {A : Finset ι} {s : PhyslibColdAtoms.ManyAtoms.Pos 3} (hA : ∀ i ∈ A, t i = s) {κ m M : ℝ}
  (hκ : 0 ≤ κ) (hm : 0 < m)
  (hmM :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x - s ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M)
  (h :
    ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
      PhyslibColdAtoms.DiluteGas.IsWave S Y →
        κ *
            ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
              PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤
          ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
            ∑ k, PhyslibColdAtoms.DiluteGas.partDensity S d R Y k Z) :
  κ * (m / M) ^ A.card *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
        PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 * ‖F X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
      PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 * PhyslibColdAtoms.DiluteGas.groupDensity S d R F A X
```

Hypotheses:

- `hΦ : ContDiff ℝ 1 Φ`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hF : PhyslibColdAtoms.DiluteGas.IsWave S F`
- `hA : ∀ i ∈ A, t i = s`
- `hκ : 0 ≤ κ`
- `hm : 0 < m`
- `hmM : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x - s ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M`
- `h : ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Y → κ * ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤ ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ k, PhyslibColdAtoms.DiluteGas.partDensity S d R Y k Z`

### `PhyslibColdAtoms.DiluteGas.weighted_cell_ge`

**Any number of atoms in one cell, with the weight.**

```lean
theorem PhyslibColdAtoms.DiluteGas.weighted_cell_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 1 Φ) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {d R : ℝ} (hd0 : 0 ≤ d)
  (hd1 : d ≤ 1) {F : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hF : PhyslibColdAtoms.DiluteGas.IsWave S F) {t : ι → PhyslibColdAtoms.ManyAtoms.Pos 3}
  {s : PhyslibColdAtoms.ManyAtoms.Pos 3} {κ k τ : ℝ} (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) {p : ℕ} (hp : 0 < p)
  (hkp : 2 * k ≤ ↑p)
  (hk :
    k = 0 ∨
      ∃ m M,
        0 < m ∧
          (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              x - s ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M) ∧
            τ ≤ (m / M) ^ p)
  (hτ : 0 ≤ τ)
  (h :
    ∀ (A : Finset ι),
      A.card ≤ p →
        ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Y →
            κ * (↑A.card * (↑A.card - 1)) *
                ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                  PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤
              ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
                ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Y i Z)
  (A : Finset ι) (hA : ∀ i ∈ A, t i = s) :
  κ * τ * ((2 * k - 1) * ↑A.card - k ^ 2) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
        PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 * ‖F X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.region t ℓ,
      PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 * PhyslibColdAtoms.DiluteGas.groupDensity S d R F A X
```

Hypotheses:

- `hΦ : ContDiff ℝ 1 Φ`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hF : PhyslibColdAtoms.DiluteGas.IsWave S F`
- `hκ : 0 ≤ κ`
- `hℓ : 0 ≤ ℓ`
- `hp : 0 < p`
- `hkp : 2 * k ≤ ↑p`
- `hk : k = 0 ∨ ∃ m M, 0 < m ∧ (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x - s ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M) ∧ τ ≤ (m / M) ^ p`
- `hτ : 0 ≤ τ`
- `h : ∀ (A : Finset ι), A.card ≤ p → ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Y → κ * (↑A.card * (↑A.card - 1)) * ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤ ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Y i Z`
- `hA : ∀ i ∈ A, t i = s`

## C. Space as a union of cells

### `PhyslibColdAtoms.DiluteGas.integral_shift_cells`

An integral over all positions, for a function that vanishes unless all atoms are in a large cube with
its corner at `-s₀`, is a sum over all ways to spread the atoms over the cells.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_shift_cells.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (s₀ : PhyslibColdAtoms.ManyAtoms.Pos 3)
  {g : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ}
  (hg : MeasureTheory.Integrable g MeasureTheory.volume)
  (h0 :
    ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      (∃ i, X i + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ)) → g X = 0) :
  ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), g X =
    ∑ c,
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in
        PhyslibColdAtoms.DiluteGas.region (fun i => PhyslibColdAtoms.DiluteGas.corner ℓ (c i) - s₀)
          ℓ,
        g X
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hg : MeasureTheory.Integrable g MeasureTheory.volume`
- `h0 : ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), (∃ i, X i + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ)) → g X = 0`

## D. The trapped gas

### `PhyslibColdAtoms.DiluteGas.trapped_ge`

**A lower bound for the energy of a trapped gas**, in units of `ħ²/2m`, for every wave with compact
support and any number of atoms. For each cell `z` there is a number `k z` to choose: zero, or at most
`p/2` if `Φ²` hardly changes in the cell. The share `d` of the kinetic energy that the atoms have when
they are farther than `R` from all others comes on top of the bound.

```lean
theorem PhyslibColdAtoms.DiluteGas.trapped_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {d R : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {W : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hW : Continuous W)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (hc : HasCompactSupport Ψ) (hℓ : 0 < ℓ) {M : ℕ} {s₀ : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hs :
    ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      (∃ i, X i + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ)) → Ψ X = 0)
  {κ τ e : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) {p : ℕ} (hp : 0 < p) {k : (Fin 3 → Fin M) → ℝ}
  (hkp : ∀ (z : Fin 3 → Fin M), 2 * k z ≤ ↑p)
  (hk :
    ∀ (z : Fin 3 → Fin M),
      k z = 0 ∨
        ∃ m M',
          0 < m ∧
            (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                x - (PhyslibColdAtoms.DiluteGas.corner ℓ z - s₀) ∈
                    PhyslibColdAtoms.DiluteGas.cube ℓ →
                  m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M') ∧
              τ ≤ (m / M') ^ p)
  (he :
    ∀ (z : Fin 3 → Fin M) (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x - (PhyslibColdAtoms.DiluteGas.corner ℓ z - s₀) ∈ PhyslibColdAtoms.DiluteGas.cube ℓ →
        e ≤ W x - PhyslibColdAtoms.DiluteGas.lapR Φ x / Φ x + κ * τ * (2 * k z - 1))
  (h :
    ∀ (A : Finset ι),
      A.card ≤ p →
        ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Y →
            κ * (↑A.card * (↑A.card - 1)) *
                ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                  PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤
              ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
                ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Y i Z) :
  ((↑(Fintype.card ι) * e - κ * τ * ∑ z, k z ^ 2) *
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) +
      d *
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
            PhyslibColdAtoms.DiluteGas.farDensity R (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) X ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∑ i, (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X + W (X i) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`
- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hW : Continuous W`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`
- `hℓ : 0 < ℓ`
- `hs : ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), (∃ i, X i + s₀ ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ)) → Ψ X = 0`
- `hκ : 0 ≤ κ`
- `hτ : 0 ≤ τ`
- `hp : 0 < p`
- `hkp : ∀ (z : Fin 3 → Fin M), 2 * k z ≤ ↑p`
- `hk : ∀ (z : Fin 3 → Fin M), k z = 0 ∨ ∃ m M', 0 < m ∧ (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x - (PhyslibColdAtoms.DiluteGas.corner ℓ z - s₀) ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → m ≤ Φ x ^ 2 ∧ Φ x ^ 2 ≤ M') ∧ τ ≤ (m / M') ^ p`
- `he : ∀ (z : Fin 3 → Fin M) (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x - (PhyslibColdAtoms.DiluteGas.corner ℓ z - s₀) ∈ PhyslibColdAtoms.DiluteGas.cube ℓ → e ≤ W x - PhyslibColdAtoms.DiluteGas.lapR Φ x / Φ x + κ * τ * (2 * k z - 1)`
- `h : ∀ (A : Finset ι), A.card ≤ p → ∀ (Y : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ), PhyslibColdAtoms.DiluteGas.IsWave S Y → κ * (↑A.card * (↑A.card - 1)) * ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ‖Y Z‖ ^ 2 ≤ ∫ (Z : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ, ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Y i Z`
