# The atoms of a dilute gas in a trap condense

Module `PhyslibColdAtoms.DiluteGas.Condensation`, source [`PhyslibColdAtoms/DiluteGas/Condensation.lean`](../../../PhyslibColdAtoms/DiluteGas/Condensation.lean).

## Overview

`N` atoms with a repulsive interaction of finite range, of any strength and with or without a hard core, are in a trap
of the size `L = λN`. So `Na/L` stays fixed while `N` grows. This file proves that nearly all atoms are in one state of one
atom, the ground state of the Gross-Pitaevskii equation, in every wave whose energy is close enough to the lowest one.

## Idea

Take the condensate out of the wave, `Ψ = ∏φ(xᵢ/L) F`. The lower bound of the energy uses the kinetic energy of `F` only
where an atom is near another one. So half of the rest comes on top of the bound (`trap_lower_far`), and in a wave of
nearly the lowest energy it is small. The atom then hardly moves relative to the condensate outside of small balls about
the others, which fill a small part of the trap, and `cube_hole_le` says that `F` is close to a constant in `xᵢ`.

The number of atoms has to be large, and no number is given for how large. The interaction is not attractive.

## Key results

* `condensation_scaled` : condensation in units of `ħ²/2m`.
* `condensation` : **for a wave of low energy, the share of the condensate is at least `1 - ε`.**
* `exists_condensed_wave` : there are such waves, symmetric under exchange.
* `tendsto_condensate_fraction` : **the share of the condensate tends to one**, with nothing assumed about its state.

## References

* E. H. Lieb, R. Seiringer, *Proof of Bose-Einstein condensation for dilute trapped gases*,
  Phys. Rev. Lett. 88, 170409 (2002).
* E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its Condensation* (2005),
  chapter 7.

## A. What a low energy leaves

### `PhyslibColdAtoms.DiluteGas.integrable_norm_wave`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_norm_wave.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ι : Type u_1} [Fintype ι] {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hc : HasCompactSupport Ψ) :
  MeasureTheory.Integrable (fun X => ‖Ψ X‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.integrable_atomDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_atomDensity.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ι : Type u_1} [Fintype ι] [DecidableEq ι] {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hc : HasCompactSupport Ψ) (i : ι) :
  MeasureTheory.Integrable (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i) MeasureTheory.volume
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.kinetic_le`

The kinetic energy relative to the condensate is bounded.

```lean
theorem PhyslibColdAtoms.DiluteGas.kinetic_le.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ι : Type u_1} [Fintype ι] [DecidableEq ι] {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {w φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν B L : ℝ} (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) (hc0 : 0 ≤ c)
  (hB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B) (hL : 0 < L)
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hc : HasCompactSupport Ψ) :
  (L ^ 2 *
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.DiluteGas.allIn (fun x => φ (L⁻¹ • x)) X ^ 2 *
            ∑ i,
              PhyslibColdAtoms.DiluteGas.gradAt i
                (PhyslibColdAtoms.DiluteGas.quot (fun x => φ (L⁻¹ • x)) Ψ) X) +
      ↑(Fintype.card ι) * (ν - 2 * c * B) *
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 ≤
    L ^ 2 *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∑ i, (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X + L⁻¹ ^ 2 * w (L⁻¹ • X i) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hc0 : 0 ≤ c`
- `hB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 ≤ B`
- `hL : 0 < L`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.tail_le`

Few atoms are where the trap is high.

```lean
theorem PhyslibColdAtoms.DiluteGas.tail_le.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange} {ι : Type u_1}
  [Fintype ι] [DecidableEq ι] {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {D L : ℝ}
  (hL : 0 < L) {P : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hP : MeasurableSet P)
  (hD : ∀ x ∈ P, D ≤ w x) (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hc : HasCompactSupport Ψ) :
  D *
      ∑ i,
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          {X | L⁻¹ • X i ∈ P}.indicator (fun X => ‖Ψ X‖ ^ 2) X ≤
    L ^ 2 *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∑ i, (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X + L⁻¹ ^ 2 * w (L⁻¹ • X i) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hL : 0 < L`
- `hP : MeasurableSet P`
- `hD : ∀ x ∈ P, D ≤ w x`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

## B. The choice of the small numbers

### `PhyslibColdAtoms.DiluteGas.exists_small`

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_small {a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) :
  ∃ x > 0, x ≤ 1 ∧ a * x ≤ e
```

Hypotheses:

- `ha : 0 ≤ a`
- `he : 0 < e`

### `PhyslibColdAtoms.DiluteGas.exists_division`

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_division {a e : ℝ} (he : 0 < e) (k : ℝ) :
  ∃ M, 0 < M ∧ a * (k / ↑M) ^ 2 ≤ e
```

Hypotheses:

- `he : 0 < e`

### `PhyslibColdAtoms.DiluteGas.parts_le`

The three parts of the atoms outside of the condensate.

```lean
theorem PhyslibColdAtoms.DiluteGas.parts_le {ε D e τ T a₅ q C «δ» X T₁ F Z : ℝ} (hX : 0 ≤ X) (hD : 0 < D)
  (hT : 0 ≤ T) (h5 : 0 ≤ a₅) (hq : 0 ≤ q) (hDe : 8 * e ≤ ε * D) (hτ : 8 * τ ≤ ε / 4)
  (hq2 : T * q * C ≤ ε / 4) (hδ : T * a₅ * (4 * «δ») ≤ ε / 4) (h1 : D * T₁ ≤ e * X)
  (h2 : F ≤ 4 * «δ» * X) (h3 : Z ≤ C * X) : 2 * T₁ + 8 * τ * X + T * (a₅ * F + q * Z) ≤ ε * X
```

Hypotheses:

- `hX : 0 ≤ X`
- `hD : 0 < D`
- `hT : 0 ≤ T`
- `h5 : 0 ≤ a₅`
- `hq : 0 ≤ q`
- `hDe : 8 * e ≤ ε * D`
- `hτ : 8 * τ ≤ ε / 4`
- `hq2 : T * q * C ≤ ε / 4`
- `hδ : T * a₅ * (4 * «δ») ≤ ε / 4`
- `h1 : D * T₁ ≤ e * X`
- `h2 : F ≤ 4 * «δ» * X`
- `h3 : Z ≤ C * X`

## C. Condensation

### `PhyslibColdAtoms.DiluteGas.condensation_scaled`

**Condensation, in units of `ħ²/2m`.** For every `ε > 0` there is a `δ > 0` such that a wave of enough
atoms, whose energy per atom is within `δ` of the lowest one, has at least the share `1 - ε` of all atoms in the
state `φ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.condensation_scaled {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {w φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {ν : ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  (hp : MeasureTheory.Integrable (fun x => w x * φ x ^ 2) MeasureTheory.volume) {ε : ℝ}
  (hε : 0 < ε) :
  ∃ «δ» > 0,
    ∃ N₀,
      ∀ n ≥ N₀,
        ∀ (Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Ψ →
            HasCompactSupport Ψ →
              (lam * ↑(n + 1)) ^ 2 *
                    ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
                      ∑ i,
                        (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
                          (lam * ↑(n + 1))⁻¹ ^ 2 * w ((lam * ↑(n + 1))⁻¹ • X i) * ‖Ψ X‖ ^ 2) ≤
                  ↑(n + 1) *
                      ((ν -
                          4 * Real.pi * S.scatteringLength / lam *
                            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4) +
                        «δ») *
                    ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 →
                (1 - ε) *
                    (↑(n + 1) * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2) ≤
                  PhyslibColdAtoms.DiluteGas.occupation
                    (fun x => ↑(PhyslibColdAtoms.DiluteGas.largeState φ (lam * ↑(n + 1)) x)) Ψ
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hp : MeasureTheory.Integrable (fun x => w x * φ x ^ 2) MeasureTheory.volume`
- `hε : 0 < ε`

## D. In physical units

### `PhyslibColdAtoms.DiluteGas.occupation_le`

The state `φ` holds at most all atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.occupation_le {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hχ : Continuous χ) (hn2 : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume)
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2 = 1) {n : ℕ}
  {Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ)
  (hc : HasCompactSupport Ψ) :
  PhyslibColdAtoms.DiluteGas.occupation (fun x => ↑(χ x)) Ψ ≤
    ↑(n + 1) * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hχ : Continuous χ`
- `hn2 : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2 = 1`
- `hΨ : ContDiff ℝ 1 Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.IsCondensate.sub_const`

The potential may be counted from any value.

```lean
theorem PhyslibColdAtoms.DiluteGas.IsCondensate.sub_const {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {c ν : ℝ} {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) (w₀ : ℝ) :
  PhyslibColdAtoms.DiluteGas.IsCondensate (fun x => w x - w₀) c (ν - w₀) φ
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`

### `PhyslibColdAtoms.DiluteGas.trapEnergy_shift`

The energy of the gas in units of `ħ²/2mL²`, with the trap counted from `w₀`.

```lean
theorem PhyslibColdAtoms.DiluteGas.trapEnergy_shift {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V) {L : ℝ} (hL : 0 < L)
  {N : ℕ} {Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hc : HasCompactSupport Ψ) (w₀ : ℝ) :
  L ^ 2 * PhyslibColdAtoms.DiluteGas.trapEnergy m S (PhyslibColdAtoms.DiluteGas.stretch V L) Ψ =
    ↑Constants.ℏ ^ 2 / (2 * m) *
      ((L ^ 2 *
          ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
            ∑ i,
              (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
                L⁻¹ ^ 2 * (V (L⁻¹ • X i) / (↑Constants.ℏ ^ 2 / (2 * m)) - w₀) * ‖Ψ X‖ ^ 2)) +
        ↑N * w₀ * ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `hm : 0 < m`
- `hV : Continuous V`
- `hL : 0 < L`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.condensation`

**The atoms of a dilute gas in a trap condense.**

`N` atoms with a repulsive interaction of finite range, of any strength, are in the trap `V` made larger by the
factor `L = λN`. The trap is continuous and grows at infinity, and `φ` is the condensate: the positive normalised
solution of the Gross-Pitaevskii equation with `g = 4πħ²a/m` per `λ`. Then every wave of enough atoms whose energy per
atom, times `L²`, is close to the Gross-Pitaevskii energy has nearly all atoms in the state `φ`. The wave may be
symmetric or not.

```lean
theorem PhyslibColdAtoms.DiluteGas.condensation {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {μ : ℝ}
  {V φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V)
  (hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  (hφ : ContDiff ℝ 2 φ) (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (heq :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.GrossPitaevskii.gpOperator m
          (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V (fun x => ↑(φ x)) x =
        μ • ↑(φ x))
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  (hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0))
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)) {ε : ℝ} (hε : 0 < ε) :
  ∃ «δ» > 0,
    ∃ N₀,
      ∀ n ≥ N₀,
        ∀ (Ψ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
          PhyslibColdAtoms.DiluteGas.IsWave S Ψ →
            HasCompactSupport Ψ →
              ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 = 1 →
                (lam * ↑(n + 1)) ^ 2 *
                        PhyslibColdAtoms.DiluteGas.trapEnergy m S
                          (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑(n + 1))) Ψ /
                      ↑(n + 1) ≤
                    (PhyslibColdAtoms.ManyAtoms.gpEnergy m
                        (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V fun x => ↑(φ x)) +
                      «δ» →
                  1 - ε ≤
                    PhyslibColdAtoms.DiluteGas.occupation
                        (fun x => ↑(PhyslibColdAtoms.DiluteGas.largeState φ (lam * ↑(n + 1)) x)) Ψ /
                      ↑(n + 1)
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hV : Continuous V`
- `hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hφ : ContDiff ℝ 2 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `heq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.GrossPitaevskii.gpOperator m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V (fun x => ↑(φ x)) x = μ • ↑(φ x)`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.tendsto_condensate_fraction`

**Bose-Einstein condensation of a dilute gas in a trap** (Lieb and Seiringer).

There is a state `φ` of one atom, a positive ground state of the Gross-Pitaevskii equation with the coupling
`g/λ`, `g = 4πħ²a/m`, such that the share of the atoms in `φ(x/L)` tends to one as their number `N` grows, for any
waves whose energy per atom, times `L² = (λN)²`, comes as close to the lowest one as one likes. Nothing is assumed
about the state of the atoms: the repulsion can have any strength and any finite range, and the trap is any
continuously differentiable one that grows at infinity.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_condensate_fraction {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m : ℝ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {V : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : ContDiff ℝ 1 V)
  (hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop) :
  ∃ φ,
    ContDiff ℝ 2 φ ∧
      (∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x) ∧
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1 ∧
          (PhyslibColdAtoms.GrossPitaevskii.IsMinimiser m
              (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V fun x => ↑(φ x)) ∧
            ∀ (Ψ : (n : ℕ) → (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ),
              (∀ (n : ℕ), PhyslibColdAtoms.DiluteGas.IsWave S (Ψ n)) →
                (∀ (n : ℕ), HasCompactSupport (Ψ n)) →
                  (∀ (n : ℕ),
                      ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ n X‖ ^ 2 = 1) →
                    Filter.Tendsto
                        (fun n =>
                          (lam * ↑(n + 1)) ^ 2 *
                              (PhyslibColdAtoms.DiluteGas.trapEnergy m S
                                  (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑(n + 1))) (Ψ n) -
                                PhyslibColdAtoms.DiluteGas.trapGround m S
                                  (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑(n + 1))) (n + 1)) /
                            ↑(n + 1))
                        Filter.atTop (nhds 0) →
                      Filter.Tendsto
                        (fun n =>
                          PhyslibColdAtoms.DiluteGas.occupation
                              (fun x =>
                                ↑(PhyslibColdAtoms.DiluteGas.largeState φ (lam * ↑(n + 1)) x))
                              (Ψ n) /
                            ↑(n + 1))
                        Filter.atTop (nhds 1)
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hV : ContDiff ℝ 1 V`
- `hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`

### `PhyslibColdAtoms.DiluteGas.exists_condensed_wave`

There are such waves: for enough atoms, a wave that is symmetric under exchange, with an energy as close to the
Gross-Pitaevskii energy as one likes, and with nearly all atoms in the state `φ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_condensed_wave {S : PhyslibColdAtoms.Scattering.ShortRange}
  {m : ℝ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam) {μ : ℝ}
  {V φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hV : Continuous V)
  (hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  (hφ : ContDiff ℝ 2 φ) (hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x)
  (heq :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.GrossPitaevskii.gpOperator m
          (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V (fun x => ↑(φ x)) x =
        μ • ↑(φ x))
  (hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1)
  (hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0))
  (hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)) {ε : ℝ} (hε : 0 < ε) :
  ∃ N₀,
    ∀ n ≥ N₀,
      ∃ Ψ,
        PhyslibColdAtoms.DiluteGas.IsWave S Ψ ∧
          HasCompactSupport Ψ ∧
            (∀ (σ : Equiv.Perm (Fin (n + 1))) (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3),
                Ψ (X ∘ ⇑σ) = Ψ X) ∧
              ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 = 1 ∧
                (lam * ↑(n + 1)) ^ 2 *
                        PhyslibColdAtoms.DiluteGas.trapEnergy m S
                          (PhyslibColdAtoms.DiluteGas.stretch V (lam * ↑(n + 1))) Ψ /
                      ↑(n + 1) ≤
                    (PhyslibColdAtoms.ManyAtoms.gpEnergy m
                        (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V fun x => ↑(φ x)) +
                      ε ∧
                  1 - ε ≤
                    PhyslibColdAtoms.DiluteGas.occupation
                        (fun x => ↑(PhyslibColdAtoms.DiluteGas.largeState φ (lam * ↑(n + 1)) x)) Ψ /
                      ↑(n + 1)
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `hV : Continuous V`
- `hinf : Filter.Tendsto V (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hφ : ContDiff ℝ 2 φ`
- `hpos : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < φ x`
- `heq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.GrossPitaevskii.gpOperator m (PhyslibColdAtoms.DiluteGas.pairCoupling m S / lam) V (fun x => ↑(φ x)) x = μ • ↑(φ x)`
- `hn : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 = 1`
- `hdecay : Filter.Tendsto φ (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) (nhds 0)`
- `hf : PhyslibColdAtoms.GrossPitaevskii.FiniteEnergy V fun x => ↑(φ x)`
- `hε : 0 < ε`
