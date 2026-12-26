# A wave of a trapped gas

Module `PhyslibColdAtoms.DiluteGas.TrapTrial`, source [`PhyslibColdAtoms/DiluteGas/TrapTrial.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapTrial.lean).

## Overview

The wave is `Ψ = ∏ Φ(xᵢ) θ(xᵢ) ∏_{pairs} f(|xᵢ - xⱼ|)`, with the condensate `Φ`, a cut-off `θ` that is one
except far out, and the wave `f` of `PairTrial` for each pair. With the condensate taken out (`TrapWave`),
what is left is the wave of `GasTrial` with `χ = θ`, and its energy has the weight `∏ Φ²`.

## Idea

* A pair costs `∫ e₂(xᵢ - xⱼ) Φ(xᵢ)²`, with `e₂` of short range. There `Φ(xᵢ)² ≤ Φ(xⱼ)² + ω`. So atom `i`
  can be taken out as in `GasTrial`, and the pairs cost at most `(4πa N/J) ∑ⱼ ⟨Φ(xⱼ)² + ω⟩`.
* The condensate equation gives `-2b ∑ⱼ ⟨Φ(xⱼ)²⟩`, twice as much with the other sign. So a bound from below
  for `⟨Φ(xⱼ)²⟩` is all that is needed, and that is one more atom taken out.

## Key results

* `lintegral_weighted_le` : the energy of one atom with the weight.
* `density_ge` : the mean of `Φ²` at an atom.
* `trapWave_energy_le` : **the energy of the wave in the trap**, for any number of atoms.

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).

### `PhyslibColdAtoms.DiluteGas.groupWave_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.groupWave_mul.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (A : Finset ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.groupWave S η (fun x => Φ x * θ x) A X =
    (∏ i ∈ A, Φ (X i)) * PhyslibColdAtoms.DiluteGas.groupWave S η θ A X
```

### `PhyslibColdAtoms.DiluteGas.quot_gasWave`

With the condensate taken out, the wave in the trap is a wave without a trap.

```lean
theorem PhyslibColdAtoms.DiluteGas.quot_gasWave.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x) :
  PhyslibColdAtoms.DiluteGas.quot Φ (PhyslibColdAtoms.DiluteGas.gasWave S η fun x => Φ x * θ x) =
    PhyslibColdAtoms.DiluteGas.gasWave S η θ
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`

### `PhyslibColdAtoms.DiluteGas.trapSq`

The square of the wave of the gas in the trap.

```lean
abbrev PhyslibColdAtoms.DiluteGas.trapSq.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ENNReal
```

Definition:

```lean
noncomputable abbrev trapSq (S : ShortRange) (η : ℝ) (Φ θ : Pos 3 → ℝ) (X : ι → Pos 3) : ℝ≥0∞ :=
  ENNReal.ofReal (groupWave S η (fun x => Φ x * θ x) univ X ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.compactSupport_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_mul {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hθc : HasCompactSupport θ) : HasCompactSupport fun x => Φ x * θ x
```

Hypotheses:

- `hθc : HasCompactSupport θ`

### `PhyslibColdAtoms.DiluteGas.integrable_sq_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_sq_mul {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hθc : HasCompactSupport θ) (hΦ : Continuous Φ) (hθ : Continuous θ) :
  MeasureTheory.Integrable (fun x => (Φ x * θ x) ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hθc : HasCompactSupport θ`
- `hΦ : Continuous Φ`
- `hθ : Continuous θ`

### `PhyslibColdAtoms.DiluteGas.remove_atom_space`

`remove_atom` in the whole space.

```lean
theorem PhyslibColdAtoms.DiluteGas.remove_atom_space.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} [Fintype ι]
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hχ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (hχ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) (hχ : Continuous χ)
  (hχi : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume) {J : ℝ} (hJ : 0 < J)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  {A : Finset ι} {i : ι} (hi : i ∉ A) {K' : ℝ} (hK' : 0 ≤ K')
  {F H : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ENNReal} (hF : Measurable F) (hH : Measurable H)
  (hFi :
    ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (y : PhyslibColdAtoms.ManyAtoms.Pos 3),
      F (Function.update X i y) = F X)
  (hHi :
    ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), H (Function.update X i x) ≤ ENNReal.ofReal K') :
  ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      H X * (F X * ENNReal.ofReal (PhyslibColdAtoms.DiluteGas.groupWave S η χ A X ^ 2)) ≤
    ENNReal.ofReal (K' / J) *
      ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        F X * ENNReal.ofReal (PhyslibColdAtoms.DiluteGas.groupWave S η χ (insert i A) X ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `hχ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hχ : Continuous χ`
- `hχi : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume`
- `hJ : 0 < J`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`
- `hi : i ∉ A`
- `hK' : 0 ≤ K'`
- `hF : Measurable F`
- `hH : Measurable H`
- `hFi : ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (y : PhyslibColdAtoms.ManyAtoms.Pos 3), F (Function.update X i y) = F X`
- `hHi : ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), H (Function.update X i x) ≤ ENNReal.ofReal K'`

### `PhyslibColdAtoms.DiluteGas.lintegral_groupWave_ne_zero`

The wave of a gas that has room is not zero.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_groupWave_ne_zero.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} [Fintype ι]
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hχ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (hχ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) (hχ : Continuous χ)
  (hχi : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume) {J : ℝ} (hJ : 0 < J)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η) :
  ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal (PhyslibColdAtoms.DiluteGas.groupWave S η χ Finset.univ X ^ 2) ≠
    0
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `hχ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hχ : Continuous χ`
- `hχi : MeasureTheory.Integrable (fun x => χ x ^ 2) MeasureTheory.volume`
- `hJ : 0 < J`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`

### `PhyslibColdAtoms.DiluteGas.lintegral_weighted_le`

**The energy of one atom, with the weight `∏ Φ²`.**

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_weighted_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Φ x ≤ 1) (hθ : ContDiff ℝ 1 θ)
  (hθc : HasCompactSupport θ) (hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x)
  (hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1) {«δ» J ω : ℝ} (hδ : 0 < «δ»)
  (hJ : 0 < J) (hω : 0 ≤ ω)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (Φ x * θ x) ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  (hωΦ :
    ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.DiluteGas.eucl (x - y) ≤ PhyslibColdAtoms.DiluteGas.trialRange S η →
        Φ x ^ 2 ≤ Φ y ^ 2 + ω)
  (i : ι) :
  ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
        (PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
          PhyslibColdAtoms.DiluteGas.atomDensity S (PhyslibColdAtoms.DiluteGas.gasWave S η θ) i X) ≤
    (ENNReal.ofReal
          ((1 + «δ»⁻¹) *
              ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                  Φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(θ y)) x) /
                J) +
            (1 + «δ») *
              (↑(Fintype.card ι) *
                  (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J * ω) +
                ↑(Fintype.card ι) ^ 2 * (PhyslibColdAtoms.DiluteGas.slopeMass S η / J) ^ 2)) *
        ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.DiluteGas.trapSq S η Φ θ X) +
      ENNReal.ofReal
          ((1 + «δ») * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J)) *
        ∑ j,
          ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
            ENNReal.ofReal (Φ (X j) ^ 2) * PhyslibColdAtoms.DiluteGas.trapSq S η Φ θ X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Φ x ≤ 1`
- `hθ : ContDiff ℝ 1 θ`
- `hθc : HasCompactSupport θ`
- `hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x`
- `hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1`
- `hδ : 0 < «δ»`
- `hJ : 0 < J`
- `hω : 0 ≤ ω`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (Φ x * θ x) ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`
- `hωΦ : ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.eucl (x - y) ≤ PhyslibColdAtoms.DiluteGas.trialRange S η → Φ x ^ 2 ≤ Φ y ^ 2 + ω`

### `PhyslibColdAtoms.DiluteGas.lintegral_one_sub_le`

**The condensate at the place of an atom.** The mean of `1 - Φ(xⱼ)²` is at most
`(∫χ² - ∫Φ²χ²)/J`, with `χ = Φθ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_one_sub_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Φ x ≤ 1) (hθ : ContDiff ℝ 1 θ)
  (hθc : HasCompactSupport θ) (hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x)
  (hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1) {J : ℝ} (hJ : 0 < J)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (Φ x * θ x) ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  (j : ι) :
  ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal (1 - Φ (X j) ^ 2) * PhyslibColdAtoms.DiluteGas.trapSq S η Φ θ X ≤
    ENNReal.ofReal
        ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (1 - Φ x ^ 2) * (Φ x * θ x) ^ 2) / J) *
      ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.trapSq S η Φ θ X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Φ x ≤ 1`
- `hθ : ContDiff ℝ 1 θ`
- `hθc : HasCompactSupport θ`
- `hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x`
- `hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1`
- `hJ : 0 < J`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (Φ x * θ x) ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`

### `PhyslibColdAtoms.DiluteGas.trapLoss`

The part of the energy per atom that vanishes in the limit: the price `D` of the cut-off, the change `ω`
of `Φ²` over the size of a pair, and three atoms close together.

```lean
def PhyslibColdAtoms.DiluteGas.trapLoss (S : PhyslibColdAtoms.Scattering.ShortRange)
  (η «δ» D J ω N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def trapLoss (S : ShortRange) (η δ D J ω N : ℝ) : ℝ :=
  (1 + δ⁻¹) * (D / J) +
    (1 + δ) * (N * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J * ω) +
      N ^ 2 * (slopeMass S η / J) ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.trapWave_energy_le`

**The energy of the wave in the trap**, in units of `ħ²/2m`, for any number `N` of atoms that leave room.
The condensate has `W - ΔΦ/Φ ≤ ν - 2bΦ²`, where `bΦ²` is the energy per atom of a uniform gas of the density
of the condensate.

```lean
theorem PhyslibColdAtoms.DiluteGas.trapWave_energy_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {Φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Φ x ≤ 1) (hθ : ContDiff ℝ 1 θ)
  (hθc : HasCompactSupport θ) (hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x)
  (hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1)
  {W : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hW : Continuous W) {«δ» J ω ν b : ℝ} (hδ : 0 < «δ»)
  (hJ : 0 < J) (hω : 0 ≤ ω)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (Φ x * θ x) ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  (hωΦ :
    ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.DiluteGas.eucl (x - y) ≤ PhyslibColdAtoms.DiluteGas.trialRange S η →
        Φ x ^ 2 ≤ Φ y ^ 2 + ω)
  (hq :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      W x - PhyslibColdAtoms.DiluteGas.lapR Φ x / Φ x ≤ ν - 2 * b * Φ x ^ 2)
  (hb :
    ↑(Fintype.card ι) *
        ((1 + «δ») * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J)) ≤
      2 * b) :
  PhyslibColdAtoms.DiluteGas.IsWave S (PhyslibColdAtoms.DiluteGas.gasWave S η fun x => Φ x * θ x) ∧
    HasCompactSupport (PhyslibColdAtoms.DiluteGas.gasWave S η fun x => Φ x * θ x) ∧
      0 <
          ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
            ‖PhyslibColdAtoms.DiluteGas.gasWave S η (fun x => Φ x * θ x) X‖ ^ 2 ∧
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
            ∑ i,
              (PhyslibColdAtoms.DiluteGas.atomDensity S
                  (PhyslibColdAtoms.DiluteGas.gasWave S η fun x => Φ x * θ x) i X +
                W (X i) * ‖PhyslibColdAtoms.DiluteGas.gasWave S η (fun x => Φ x * θ x) X‖ ^ 2) ≤
          ↑(Fintype.card ι) *
              (ν +
                  PhyslibColdAtoms.DiluteGas.trapLoss S η «δ»
                    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                      Φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(θ y)) x)
                    J ω ↑(Fintype.card ι) -
                (2 * b -
                    ↑(Fintype.card ι) *
                      ((1 + «δ») *
                        (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J))) *
                  (1 -
                    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (1 - Φ x ^ 2) * (Φ x * θ x) ^ 2) /
                      J)) *
            ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
              ‖PhyslibColdAtoms.DiluteGas.gasWave S η (fun x => Φ x * θ x) X‖ ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), Φ x ≤ 1`
- `hθ : ContDiff ℝ 1 θ`
- `hθc : HasCompactSupport θ`
- `hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x`
- `hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1`
- `hW : Continuous W`
- `hδ : 0 < «δ»`
- `hJ : 0 < J`
- `hω : 0 ≤ ω`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (Φ x * θ x) ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`
- `hωΦ : ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.eucl (x - y) ≤ PhyslibColdAtoms.DiluteGas.trialRange S η → Φ x ^ 2 ≤ Φ y ^ 2 + ω`
- `hq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), W x - PhyslibColdAtoms.DiluteGas.lapR Φ x / Φ x ≤ ν - 2 * b * Φ x ^ 2`
- `hb : ↑(Fintype.card ι) * ((1 + «δ») * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J)) ≤ 2 * b`
