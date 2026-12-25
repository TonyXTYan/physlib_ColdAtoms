# A dilute gas has at least the energy of the coupling `4πħ²a/m`

Module `PhyslibColdAtoms.DiluteGas.GasEnergy`, source [`PhyslibColdAtoms/DiluteGas/GasEnergy.lean`](../../../PhyslibColdAtoms/DiluteGas/GasEnergy.lean).

## Overview

Any number `N` of atoms at the density `ρ = N/L³`, in a cube of side `L`, repel each other by a potential
of short range and any strength, or with a hard core. With the coupling `g = 4πħ²a/m` of two atoms, their
energy is at least

  `(g/2) ρ N (1 - small)`,

where the error is small when the density is small. The error does not grow with the number of atoms.
This is the lower half of the theorem of Lieb and Yngvason (1998) on the energy of the dilute Bose gas. It
holds for every wave of the `N` atoms, with or without symmetry under exchange.

The other half, a wave of a large gas that comes this close to `(g/2)ρN`, is in `GasTrial`, and both are
joined in `GasLimit`.

## Key results

* `gasEnergy_ge` : the bound with all its errors.
* `dilute_gas_ge` : **for every `θ > 0`, a gas that is dilute enough has at least `(1-θ)(g/2)ρN`.**

## References

* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998).

### `PhyslibColdAtoms.DiluteGas.small_group_ge`

**A group of at most `p` atoms in a cube**, with one factor for all sizes of the group.

```lean
theorem PhyslibColdAtoms.DiluteGas.small_group_ge.{u_1} {ι : Type u_1} [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {R : ℝ} (hR : S.range < R) (hℓ : 2 * R ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {p : ℕ}
  (hδ : 3 * S.scatteringLength * ↑p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
  (hq : 0 ≤ (1 - 2 * R / ℓ) ^ 3 - (↑p - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) {d : ℝ} (hd0 : 0 ≤ d)
  (hdε : d ≤ 1 - ε) (A : Finset ι) (hA : A.card ≤ p)
  (Φ : (↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (hΦ : PhyslibColdAtoms.DiluteGas.IsWave S Φ) :
  4 * Real.pi * S.scatteringLength / ℓ ^ 3 * PhyslibColdAtoms.DiluteGas.lossFactor S ℓ R ε ↑p *
        (↑A.card * (↑A.card - 1)) *
      ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
        ‖Φ Y‖ ^ 2 ≤
    ∫ (Y : ↥A → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (↥A) ℓ,
      ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Φ i Y
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hR : S.range < R`
- `hℓ : 2 * R ≤ ℓ`
- `hε : 0 < ε`
- `hε1 : ε ≤ 1`
- `hδ : 3 * S.scatteringLength * ↑p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1`
- `hq : 0 ≤ (1 - 2 * R / ℓ) ^ 3 - (↑p - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)`
- `hd0 : 0 ≤ d`
- `hdε : d ≤ 1 - ε`
- `hA : A.card ≤ p`
- `hΦ : PhyslibColdAtoms.DiluteGas.IsWave S Φ`

### `PhyslibColdAtoms.DiluteGas.gasEnergy_ge`

**The energy of a gas in `M³` cells of side `ℓ`.** With `k = N/M³` atoms per cell and `p ≥ 2k`, every
wave of `N` atoms has at least the energy `(g/2) (N/ℓ³) (k - 1)` times the loss factor of `p` atoms in one
cell. In terms of the density `ρ = k/ℓ³` this is `(g/2) ρ N (1 - 1/k)` times that factor.

```lean
theorem PhyslibColdAtoms.DiluteGas.gasEnergy_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ m : ℝ} (hm : 0 < m)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) {M : ℕ} (hM : 0 < M) {R : ℝ} (hR : S.range < R)
  (hℓ : 2 * R ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {p : ℕ} (hp : 0 < p)
  (hkp : 2 * (↑(Fintype.card ι) / ↑M ^ 3) ≤ ↑p)
  (hδ : 3 * S.scatteringLength * ↑p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
  (hq : 0 ≤ (1 - 2 * R / ℓ) ^ 3 - (↑p - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) :
  PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 *
          (↑(Fintype.card ι) / ℓ ^ 3 * (↑(Fintype.card ι) / ↑M ^ 3 - 1)) *
        PhyslibColdAtoms.DiluteGas.lossFactor S ℓ R ε ↑p *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι (↑M * ℓ),
        ‖Ψ X‖ ^ 2 ≤
    PhyslibColdAtoms.DiluteGas.boxEnergy m S (↑M * ℓ) Ψ
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hM : 0 < M`
- `hR : S.range < R`
- `hℓ : 2 * R ≤ ℓ`
- `hε : 0 < ε`
- `hε1 : ε ≤ 1`
- `hp : 0 < p`
- `hkp : 2 * (↑(Fintype.card ι) / ↑M ^ 3) ≤ ↑p`
- `hδ : 3 * S.scatteringLength * ↑p * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1`
- `hq : 0 ≤ (1 - 2 * R / ℓ) ^ 3 - (↑p - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)`

### `PhyslibColdAtoms.DiluteGas.exists_cells`

A cube that holds between `K` and `8K` atoms per cell.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_cells {K N : ℕ} (hK : 0 < K) (hN : K ≤ N) :
  ∃ M, 0 < M ∧ K * M ^ 3 ≤ N ∧ N < 8 * K * M ^ 3
```

Hypotheses:

- `hK : 0 < K`
- `hN : K ≤ N`

### `PhyslibColdAtoms.DiluteGas.dilute_gas_ge`

**The energy of a dilute gas is at least that of the coupling `g = 4πħ²a/m`.** For every repulsive
potential of short range, of any strength and with or without a hard core, and every `θ > 0`, there is a
density `ρ₀` such that every wave of `N` atoms in a cube at a density `ρ = N/L³ ≤ ρ₀` has at least the
energy `(1-θ) (g/2) ρ N`. The density `ρ₀` does not depend on the number of atoms, which only has to be
larger than some `N₀`. This is the lower half of the theorem of Lieb and Yngvason.

```lean
theorem PhyslibColdAtoms.DiluteGas.dilute_gas_ge {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {θ : ℝ} (hθ : 0 < θ) :
  ∃ ρ₀ > 0,
    ∃ N₀,
      ∀ N ≥ N₀,
        ∀ (L : ℝ),
          0 < L →
            ↑N / L ^ 3 ≤ ρ₀ →
              ∀ (Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
                PhyslibColdAtoms.DiluteGas.IsWave S Ψ →
                  (1 - θ) * (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 * (↑N / L ^ 3) * ↑N) *
                      ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) in
                        PhyslibColdAtoms.DiluteGas.boxes (Fin N) L, ‖Ψ X‖ ^ 2 ≤
                    PhyslibColdAtoms.DiluteGas.boxEnergy m S L Ψ
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hθ : 0 < θ`
