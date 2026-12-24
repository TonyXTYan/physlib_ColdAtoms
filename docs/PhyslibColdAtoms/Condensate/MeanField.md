# The mean-field limit: no correlated state does better

Module `PhyslibColdAtoms.Condensate.MeanField`, source [`PhyslibColdAtoms/Condensate/MeanField.lean`](../../../PhyslibColdAtoms/Condensate/MeanField.lean).

## Overview

`N` bosons with the pair interaction `w/(N - 1)`, weak enough that each atom feels a potential of
fixed size. `ManyAtoms.groundEnergy_div_le` says that their lowest energy per atom is at most the
lowest Hartree energy `e`, that of all atoms in one state. Here it is shown that no state of the `N`
atoms, however correlated, does better in the limit `N → ∞`.

The proof covers every interaction `w = w₁ - w₂` with `w₁` and `w₂` measurable and of positive type:
repulsive, attractive or of both signs. Every `w` with an integrable Fourier transform is of this
form. Such a `w` is bounded, so a `1/r` or hard-core interaction is not covered.

## Idea

*Repulsive part.* For `w₁` of positive type, `∑ᵢⱼ w₁(xᵢ - xⱼ)` is at least what a cloud with the density
`Q` of the atoms gives, up to the self-energies `N w₁(0)`, which are small next to `N²`.

*Attractive part.* Here correlations do lower the energy, but bosons cannot have pair correlations
without sharing states. Divide the atoms into `n` atoms at `X` and `k` atoms at `Y`. By symmetry the
attraction may be counted between the groups only, and even twice, if the same amount is put back as a
repulsion among the `Y`. For fixed `Y` the atoms at `X` now see fixed charges, and `w₂` completes a
square again.

*One state.* What is left is the Hartree energy of a mixture: the states of one atom, for each position
of the others. `mixture_ge_integral` says that this is not below `e`.

## Key results

* `energy_ge_positive` : for `w` of positive type, `E/N ≥ e - w(0)/(2(N - 1))` for every state.
* `energy_ge` : for `w = w₁ - w₂` and `N = n + 1 + k`, `E/N ≥ e - w₁(0)/(2n) - w₂(0)/k`.
* `meanFieldLimit` : `ManyAtoms.MeanFieldLimit` holds for these interactions and any `V ≥ 0`.
* `meanFieldLimit_cosTransform` : so it holds for every `w` with an integrable Fourier transform.

Nothing is assumed about a state of lowest energy: that one exists is not needed.

## References

The result and both bounds are known: M. Lewin, *Mean-field limit of Bose systems: rigorous results*,
arXiv:1510.04407, Section 3, where the argument for the attractive part is traced to J.-M. Lévy-Leblond,
*Nonsaturation of gravitational forces*, J. Math. Phys. 10 (1969) 806. Here random samples take the place
of Fourier transforms and of the Hoffmann-Ostenhof inequality for a general density.

## A. Configurations

### `PhyslibColdAtoms.ManyAtoms.measurable_of_continuous_each`

A function that is continuous in the position of each atom is measurable.

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurable_of_continuous_each {d n : ℕ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} :
  (∀ (i : Fin n) (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d),
      Continuous fun y => Φ (Function.update X i y)) →
    Measurable Φ
```

Hypotheses:

- `∀ (i : Fin n) (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), Continuous fun y => Φ (Function.update X i y)`

### `PhyslibColdAtoms.ManyAtoms.consE`

The first atom at `x`, the others at `Y`.

```lean
def PhyslibColdAtoms.ManyAtoms.consE (d n : ℕ) :
  PhyslibColdAtoms.ManyAtoms.Pos d × (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) ≃ᵐ
    (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d)
```

Definition:

```lean
def consE (d n : ℕ) : Pos d × (Fin n → Pos d) ≃ᵐ (Fin (n + 1) → Pos d) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => Pos d) 0).symm
```

### `PhyslibColdAtoms.ManyAtoms.consE_apply`

```lean
theorem PhyslibColdAtoms.ManyAtoms.consE_apply {d n : ℕ}
  (p : PhyslibColdAtoms.ManyAtoms.Pos d × (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d)) :
  (PhyslibColdAtoms.ManyAtoms.consE d n) p = Fin.cons p.1 p.2
```

### `PhyslibColdAtoms.ManyAtoms.measurePreserving_consE`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurePreserving_consE {d n : ℕ} :
  MeasureTheory.MeasurePreserving (⇑(PhyslibColdAtoms.ManyAtoms.consE d n)) MeasureTheory.volume
    MeasureTheory.volume
```

### `PhyslibColdAtoms.ManyAtoms.appendE`

`n` atoms at `X` and `k` more at `Y`.

```lean
def PhyslibColdAtoms.ManyAtoms.appendE (d n k : ℕ) :
  (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) × (Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) ≃ᵐ
    (Fin (n + k) → PhyslibColdAtoms.ManyAtoms.Pos d)
```

Definition:

```lean
def appendE (d n k : ℕ) : (Fin n → Pos d) × (Fin k → Pos d) ≃ᵐ (Fin (n + k) → Pos d) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin n ⊕ Fin k => Pos d).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => Pos d) finSumFinEquiv)
```

### `PhyslibColdAtoms.ManyAtoms.appendE_apply`

```lean
theorem PhyslibColdAtoms.ManyAtoms.appendE_apply {d n k : ℕ}
  (p : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) × (Fin k → PhyslibColdAtoms.ManyAtoms.Pos d)) :
  (PhyslibColdAtoms.ManyAtoms.appendE d n k) p = Fin.append p.1 p.2
```

### `PhyslibColdAtoms.ManyAtoms.measurePreserving_appendE`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurePreserving_appendE {d n k : ℕ} :
  MeasureTheory.MeasurePreserving (⇑(PhyslibColdAtoms.ManyAtoms.appendE d n k)) MeasureTheory.volume
    MeasureTheory.volume
```

### `PhyslibColdAtoms.ManyAtoms.measurePreserving_perm`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurePreserving_perm {d n : ℕ} (σ : Equiv.Perm (Fin n)) :
  MeasureTheory.MeasurePreserving (fun X => X ∘ ⇑σ) MeasureTheory.volume MeasureTheory.volume
```

### `PhyslibColdAtoms.ManyAtoms.integral_perm`

Relabelling the atoms does not change an integral.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_perm {d n : ℕ} (σ : Equiv.Perm (Fin n))
  (F : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℝ) :
  ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), F (X ∘ ⇑σ) =
    ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), F X
```

### `PhyslibColdAtoms.ManyAtoms.exists_perm`

Two different atoms can be relabelled as any two others.

```lean
theorem PhyslibColdAtoms.ManyAtoms.exists_perm {n : ℕ} {i j i' j' : Fin n} (h : i ≠ j) (h' : i' ≠ j') :
  ∃ σ, σ i' = i ∧ σ j' = j
```

Hypotheses:

- `h : i ≠ j`
- `h' : i' ≠ j'`

## B. The distribution of the atoms

### `PhyslibColdAtoms.ManyAtoms.law`

The probability distribution with density `|Φ|²`.

```lean
def PhyslibColdAtoms.ManyAtoms.law.{u_1} {α : Type u_1} [MeasureTheory.MeasureSpace α] (Φ : α → ℂ) :
  MeasureTheory.Measure α
```

Definition:

```lean
noncomputable def law (Φ : α → ℂ) : Measure α :=
  volume.withDensity fun X => ENNReal.ofReal (‖Φ X‖ ^ 2)
```

### `PhyslibColdAtoms.ManyAtoms.integral_law`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_law.{u_1} {α : Type u_1} [MeasureTheory.MeasureSpace α]
  {Φ : α → ℂ} (hm : Measurable Φ) (G : α → ℝ) :
  ∫ (X : α), G X ∂PhyslibColdAtoms.ManyAtoms.law Φ = ∫ (X : α), G X * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hm : Measurable Φ`

### `PhyslibColdAtoms.ManyAtoms.integrable_law_iff`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_law_iff.{u_1} {α : Type u_1} [MeasureTheory.MeasureSpace α]
  {Φ : α → ℂ} (hm : Measurable Φ) {G : α → ℝ} :
  MeasureTheory.Integrable G (PhyslibColdAtoms.ManyAtoms.law Φ) ↔
    MeasureTheory.Integrable (fun X => G X * ‖Φ X‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hm : Measurable Φ`

### `PhyslibColdAtoms.ManyAtoms.isProbabilityMeasure_law`

```lean
theorem PhyslibColdAtoms.ManyAtoms.isProbabilityMeasure_law.{u_1} {α : Type u_1}
  [MeasureTheory.MeasureSpace α] {Φ : α → ℂ} (h1 : ∫ (X : α), ‖Φ X‖ ^ 2 = 1) :
  MeasureTheory.IsProbabilityMeasure (PhyslibColdAtoms.ManyAtoms.law Φ)
```

Hypotheses:

- `h1 : ∫ (X : α), ‖Φ X‖ ^ 2 = 1`

### `PhyslibColdAtoms.ManyAtoms.ae_law`

What holds almost everywhere holds for almost all atoms, and there `Φ ≠ 0`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.ae_law.{u_1} {α : Type u_1} [MeasureTheory.MeasureSpace α] {Φ : α → ℂ}
  (hm : Measurable Φ) {p : α → Prop} (h : ∀ᵐ (X : α), p X) :
  ∀ᵐ (X : α) ∂PhyslibColdAtoms.ManyAtoms.law Φ, p X ∧ Φ X ≠ 0
```

Hypotheses:

- `hm : Measurable Φ`
- `h : ∀ᵐ (X : α), p X`

### `PhyslibColdAtoms.ManyAtoms.integrable_mul_density`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integrable_mul_density.{u_1} {α : Type u_1}
  [MeasureTheory.MeasureSpace α] {Φ : α → ℂ}
  (hi : MeasureTheory.Integrable (fun X => ‖Φ X‖ ^ 2) MeasureTheory.volume) {G : α → ℝ}
  (hG : Measurable G) {C : ℝ} (hC : ∀ (X : α), |G X| ≤ C) :
  MeasureTheory.Integrable (fun X => G X * ‖Φ X‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hi : MeasureTheory.Integrable (fun X => ‖Φ X‖ ^ 2) MeasureTheory.volume`
- `hG : Measurable G`
- `hC : ∀ (X : α), |G X| ≤ C`

### `PhyslibColdAtoms.ManyAtoms.integral_marginal`

Averages over one atom.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_marginal {d n : ℕ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (hm : Measurable Φ) (i : Fin n)
  {U : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hU : Measurable U) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      U x ∂MeasureTheory.Measure.map (fun X => X i) (PhyslibColdAtoms.ManyAtoms.law Φ) =
    ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), U (X i) * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hm : Measurable Φ`
- `hU : Measurable U`

### `PhyslibColdAtoms.ManyAtoms.integral_pairing_average`

If the states `ψ_Y` have on average the density `Q`, then two independent ones have on average the
interaction energy of `Q` with itself.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_pairing_average.{u_2} {d : ℕ} {Ω : Type u_2} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {Q : MeasureTheory.Measure (PhyslibColdAtoms.ManyAtoms.Pos d)}
  [MeasureTheory.IsProbabilityMeasure Q] {ψ : Ω → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hψ : Measurable fun z => ψ z.1 z.2)
  (hint :
    ∀ (Y : Ω),
      MeasureTheory.Integrable (fun x => ‖ψ Y x‖ ^ 2) MeasureTheory.volume ∧
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ Y x‖ ^ 2 ≤ 1)
  (key :
    ∀ (g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ),
      Measurable g →
        (∃ B, ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |g x| ≤ B) →
          ∫ (Y : Ω), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), g x * ‖ψ Y x‖ ^ 2 ∂P =
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), g x ∂Q)
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hwm : Measurable w) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) :
  (Measurable fun z => PhyslibColdAtoms.ManyAtoms.pairing w (ψ z.1) (ψ z.2)) ∧
    ∫ (z : Ω × Ω), PhyslibColdAtoms.ManyAtoms.pairing w (ψ z.1) (ψ z.2) ∂P.prod P =
      ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
        w (z.1 - z.2) ∂Q.prod Q
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `[MeasureTheory.IsProbabilityMeasure Q]`
- `hψ : Measurable fun z => ψ z.1 z.2`
- `hint : ∀ (Y : Ω), MeasureTheory.Integrable (fun x => ‖ψ Y x‖ ^ 2) MeasureTheory.volume ∧ ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖ψ Y x‖ ^ 2 ≤ 1`
- `key : ∀ (g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ), Measurable g → (∃ B, ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |g x| ≤ B) → ∫ (Y : Ω), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), g x * ‖ψ Y x‖ ^ 2 ∂P = ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), g x ∂Q`
- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`

## C. Gases

### `PhyslibColdAtoms.ManyAtoms.IsGas`

Wave functions of `n` bosons with a finite energy, not normalised.

```lean
structure PhyslibColdAtoms.ManyAtoms.IsGas {d n : ℕ} (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) : Prop
```

Definition:

```lean
structure IsGas (V : Pos d → ℝ) (Φ : (Fin n → Pos d) → ℂ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin n)) X, Φ (X ∘ σ) = Φ X
  density : Integrable fun X => ‖Φ X‖ ^ 2
  diff : ∀ i X, Differentiable ℝ fun y => Φ (Function.update X i y)
  kinetic : ∀ i, Integrable (gradSqAt i Φ)
  potential : ∀ i, Integrable fun X => V (X i) * ‖Φ X‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.oneBodyAt`

Kinetic and potential energy of atom `i`.

```lean
def PhyslibColdAtoms.ManyAtoms.oneBodyAt {d n : ℕ} (m : ℝ) (V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (i : Fin n) (Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def oneBodyAt (m : ℝ) (V : Pos d → ℝ) (i : Fin n) (Φ : (Fin n → Pos d) → ℂ) : ℝ :=
  ℏ ^ 2 / (2 * m) * (∫ X, gradSqAt i Φ X) + ∫ X, V (X i) * ‖Φ X‖ ^ 2
```

### `PhyslibColdAtoms.ManyAtoms.IsState.isGas`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsState.isGas {d n : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Ψ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsState V w Ψ) : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsState V w Ψ`

### `PhyslibColdAtoms.ManyAtoms.IsGas.measurable`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsGas.measurable {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) :
  Measurable Φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.gradSqAt_perm`

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSqAt_perm {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (σ : Equiv.Perm (Fin n)) (i : Fin n) (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.gradSqAt i Φ (X ∘ ⇑σ) = PhyslibColdAtoms.ManyAtoms.gradSqAt (σ i) Φ X
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.oneBodyAt_eq`

All atoms have the same energy.

```lean
theorem PhyslibColdAtoms.ManyAtoms.oneBodyAt_eq {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (m : ℝ) (i j : Fin n) :
  PhyslibColdAtoms.ManyAtoms.oneBodyAt m V i Φ = PhyslibColdAtoms.ManyAtoms.oneBodyAt m V j Φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.integral_atom`

All atoms have the same distribution.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_atom {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (U : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) (i j : Fin n) :
  ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), U (X i) * ‖Φ X‖ ^ 2 =
    ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), U (X j) * ‖Φ X‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.integral_two`

All pairs of atoms have the same distribution.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_two {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (F : PhyslibColdAtoms.ManyAtoms.Pos d → PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) {i j i' j' : Fin n}
  (hij : i ≠ j) (hij' : i' ≠ j') :
  ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), F (X i) (X j) * ‖Φ X‖ ^ 2 =
    ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), F (X i') (X j') * ‖Φ X‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `hij : i ≠ j`
- `hij' : i' ≠ j'`

### `PhyslibColdAtoms.ManyAtoms.IsGas.const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.IsGas.const_mul {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (c : ℂ) : PhyslibColdAtoms.ManyAtoms.IsGas V fun X => c * Φ X
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.oneBodyAt_const_mul`

```lean
theorem PhyslibColdAtoms.ManyAtoms.oneBodyAt_const_mul {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (m : ℝ) (i : Fin n) (c : ℂ) :
  (PhyslibColdAtoms.ManyAtoms.oneBodyAt m V i fun X => c * Φ X) =
    ‖c‖ ^ 2 * PhyslibColdAtoms.ManyAtoms.oneBodyAt m V i Φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

## D. One atom, for fixed positions of the others

### `PhyslibColdAtoms.ManyAtoms.slice`

The wave function of the first atom, with the others at `Y`.

```lean
def PhyslibColdAtoms.ManyAtoms.slice {d n : ℕ}
  (Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ)
  (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
def slice (Φ : (Fin (n + 1) → Pos d) → ℂ) (Y : Fin n → Pos d) (x : Pos d) : ℂ := Φ (Fin.cons x Y)
```

### `PhyslibColdAtoms.ManyAtoms.gradSqAt_cons`

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSqAt_cons {d n : ℕ}
  (Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d)
  (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.gradSqAt 0 Φ (Fin.cons x Y) =
    PhyslibColdAtoms.ManyAtoms.gradSq (PhyslibColdAtoms.ManyAtoms.slice Φ Y) x
```

### `PhyslibColdAtoms.ManyAtoms.integral_cons`

Fubini for the first atom.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_cons {d n : ℕ}
  {F : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℝ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  MeasureTheory.Integrable (fun Y => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), F (Fin.cons x Y))
      MeasureTheory.volume ∧
    ∫ (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        F (Fin.cons x Y) =
      ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), F X
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.ae_integrable_cons`

```lean
theorem PhyslibColdAtoms.ManyAtoms.ae_integrable_cons {d n : ℕ}
  {F : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℝ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  ∀ᵐ (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d),
    MeasureTheory.Integrable (fun x => F (Fin.cons x Y)) MeasureTheory.volume
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.ae_isWave_slice`

```lean
theorem PhyslibColdAtoms.ManyAtoms.ae_isWave_slice {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) :
  ∀ᵐ (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d),
    PhyslibColdAtoms.ManyAtoms.IsWave V (PhyslibColdAtoms.ManyAtoms.slice Φ Y)
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.integral_oneBody_slice`

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_oneBody_slice {d n : ℕ}
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) (m : ℝ) :
  MeasureTheory.Integrable
      (fun Y => PhyslibColdAtoms.ManyAtoms.oneBody m V (PhyslibColdAtoms.ManyAtoms.slice Φ Y))
      MeasureTheory.volume ∧
    ∫ (Y : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d),
        PhyslibColdAtoms.ManyAtoms.oneBody m V (PhyslibColdAtoms.ManyAtoms.slice Φ Y) =
      PhyslibColdAtoms.ManyAtoms.oneBodyAt m V 0 Φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.measurable_slice`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurable_slice {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) :
  Measurable fun z => PhyslibColdAtoms.ManyAtoms.slice Φ z.1 z.2
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`

### `PhyslibColdAtoms.ManyAtoms.mixture_ge_gas`

**The mixture of all states that the first atom has, for the possible positions of the others, is
not below the best state.** `Q` is the distribution of the first atom.

```lean
theorem PhyslibColdAtoms.ManyAtoms.mixture_ge_gas {d n : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) {C : ℝ} (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) {m : ℝ}
  (hm : 0 < m) (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e)
  (h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) :
  e ≤
    PhyslibColdAtoms.ManyAtoms.oneBodyAt m V 0 Φ +
      1 / 2 *
        ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
          w
            (z.1 -
              z.2) ∂(MeasureTheory.Measure.map (fun X => X 0)
                (PhyslibColdAtoms.ManyAtoms.law Φ)).prod
            (MeasureTheory.Measure.map (fun X => X 0) (PhyslibColdAtoms.ManyAtoms.law Φ))
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e`
- `h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`

## E. Interactions of positive type

### `PhyslibColdAtoms.ManyAtoms.atoms_ge`

Atoms against a cloud with the distribution `R` and charge `c`, averaged over a gas in which every
atom has the distribution `Q`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.atoms_ge {d n : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w)
  {L : MeasureTheory.Measure (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d)}
  [MeasureTheory.IsProbabilityMeasure L]
  {Q R : MeasureTheory.Measure (PhyslibColdAtoms.ManyAtoms.Pos d)}
  [MeasureTheory.IsProbabilityMeasure R]
  (hQ :
    ∀ (i : Fin n) (U : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ),
      Measurable U →
        ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), U (X i) ∂L =
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), U x ∂Q)
  (c : ℝ) :
  0 ≤
    ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), ∑ i, ∑ j, w (X i - X j) ∂L -
        2 * c *
          (↑n *
            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
              ∫ (y : PhyslibColdAtoms.ManyAtoms.Pos d), w (x - y) ∂R ∂Q) +
      c ^ 2 *
        ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
          w (z.1 - z.2) ∂R.prod R
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `[MeasureTheory.IsProbabilityMeasure L]`
- `[MeasureTheory.IsProbabilityMeasure R]`
- `hQ : ∀ (i : Fin n) (U : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ), Measurable U → ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), U (X i) ∂L = ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), U x ∂Q`

### `PhyslibColdAtoms.ManyAtoms.integral_pairs`

The sum over all pairs, in terms of one pair.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_pairs {d n : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (h1 : ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) {i j : Fin n}
  (hij : i ≠ j) :
  ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d),
      ∑ i, ∑ j, w (X i - X j) ∂PhyslibColdAtoms.ManyAtoms.law Φ =
    ↑n * w 0 +
      ↑n * (↑n - 1) * ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), w (X i - X j) * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `h1 : ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`
- `hij : i ≠ j`

### `PhyslibColdAtoms.ManyAtoms.pair_ge`

**The repulsion between two atoms of a gas is at least that of their clouds**, up to
`w(0)/(n - 1)`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.pair_ge {d n : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {Φ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (h1 : ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) {i j : Fin n} (hij : i ≠ j)
  (hn : 2 ≤ n) :
  ∫ (z : PhyslibColdAtoms.ManyAtoms.Pos d × PhyslibColdAtoms.ManyAtoms.Pos d),
        w
          (z.1 -
            z.2) ∂(MeasureTheory.Measure.map (fun X => X i) (PhyslibColdAtoms.ManyAtoms.law Φ)).prod
          (MeasureTheory.Measure.map (fun X => X i) (PhyslibColdAtoms.ManyAtoms.law Φ)) -
      w 0 / (↑n - 1) ≤
    ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), w (X i - X j) * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `h1 : ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`
- `hij : i ≠ j`
- `hn : 2 ≤ n`

## F. Repulsion only

### `PhyslibColdAtoms.ManyAtoms.energy_ge_positive`

**`N` atoms with an interaction of positive type.** No state has a lower energy per atom than
`e - w(0)/(2(N - 1))`, with `e` any lower bound for the energy of a condensate.

```lean
theorem PhyslibColdAtoms.ManyAtoms.energy_ge_positive {d n : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e)
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) {j : Fin (n + 1)}
  (hj : 0 ≠ j) :
  e - w 0 / (2 * ↑n) ≤
    PhyslibColdAtoms.ManyAtoms.oneBodyAt m V 0 Φ +
      1 / 2 * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), w (X 0 - X j) * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w e`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`
- `hj : 0 ≠ j`

## G. Two groups of atoms

### `PhyslibColdAtoms.ManyAtoms.groupEnergy`

Interaction energy per atom of the group `X`, with the attraction `w₂` counted between the groups
and put back as a repulsion among the `Y`.

```lean
def PhyslibColdAtoms.ManyAtoms.groupEnergy {d n k : ℕ} (w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ)
  (j : Fin (n + 1)) (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d)
  (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) : ℝ
```

Definition:

```lean
noncomputable def groupEnergy (w₁ w₂ : Pos d → ℝ) (j : Fin (n + 1)) (X : Fin (n + 1) → Pos d)
    (Y : Fin k → Pos d) : ℝ :=
  1 / 2 * w₁ (X 0 - X j) - 1 / k * ∑ l, w₂ (X 0 - Y l) +
    1 / 2 * (1 / k) ^ 2 * ∑ l, ∑ l', w₂ (Y l - Y l')
```

### `PhyslibColdAtoms.ManyAtoms.abs_groupEnergy_le`

```lean
theorem PhyslibColdAtoms.ManyAtoms.abs_groupEnergy_le {d n k : ℕ}
  {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hk : 0 < k) (j : Fin (n + 1))
  (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d)
  (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) :
  |PhyslibColdAtoms.ManyAtoms.groupEnergy w₁ w₂ j X Y| ≤ w₁ 0 + 2 * w₂ 0
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hk : 0 < k`

### `PhyslibColdAtoms.ManyAtoms.measurable_groupEnergy`

```lean
theorem PhyslibColdAtoms.ManyAtoms.measurable_groupEnergy {d n k : ℕ}
  {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hm₁ : Measurable w₁) (hm₂ : Measurable w₂)
  (j : Fin (n + 1)) : Measurable fun p => PhyslibColdAtoms.ManyAtoms.groupEnergy w₁ w₂ j p.1 p.2
```

Hypotheses:

- `hm₁ : Measurable w₁`
- `hm₂ : Measurable w₂`

### `PhyslibColdAtoms.ManyAtoms.group_ge_one`

The atoms at `X`, for fixed `Y`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.group_ge_one {d n k : ℕ} {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁) (hm₁ : Measurable w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V (fun x => w₁ x - w₂ x) e) (hk : 0 < k)
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ)
  (h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1) {j : Fin (n + 1)}
  (hj : 0 ≠ j) (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) :
  e - w₁ 0 / (2 * ↑n) ≤
    PhyslibColdAtoms.ManyAtoms.oneBodyAt m V 0 Φ +
      ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d),
        PhyslibColdAtoms.ManyAtoms.groupEnergy w₁ w₂ j X Y * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hm₁ : Measurable w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hm₂ : Measurable w₂`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V (fun x => w₁ x - w₂ x) e`
- `hk : 0 < k`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `h1 : ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 = 1`
- `hj : 0 ≠ j`

### `PhyslibColdAtoms.ManyAtoms.group_ge`

The same for a wave function of any norm.

```lean
theorem PhyslibColdAtoms.ManyAtoms.group_ge {d n k : ℕ} {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁) (hm₁ : Measurable w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V (fun x => w₁ x - w₂ x) e) (hk : 0 < k)
  {Φ : (Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ) {j : Fin (n + 1)} (hj : 0 ≠ j)
  (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) :
  (e - w₁ 0 / (2 * ↑n)) * ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Φ X‖ ^ 2 ≤
    PhyslibColdAtoms.ManyAtoms.oneBodyAt m V 0 Φ +
      ∫ (X : Fin (n + 1) → PhyslibColdAtoms.ManyAtoms.Pos d),
        PhyslibColdAtoms.ManyAtoms.groupEnergy w₁ w₂ j X Y * ‖Φ X‖ ^ 2
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hm₁ : Measurable w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hm₂ : Measurable w₂`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V (fun x => w₁ x - w₂ x) e`
- `hk : 0 < k`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Φ`
- `hj : 0 ≠ j`

### `PhyslibColdAtoms.ManyAtoms.update_append`

```lean
theorem PhyslibColdAtoms.ManyAtoms.update_append {d n k : ℕ} (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d)
  (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) (i : Fin n)
  (y : PhyslibColdAtoms.ManyAtoms.Pos d) :
  Function.update (Fin.append X Y) (Fin.castAdd k i) y = Fin.append (Function.update X i y) Y
```

### `PhyslibColdAtoms.ManyAtoms.gradSqAt_append`

```lean
theorem PhyslibColdAtoms.ManyAtoms.gradSqAt_append {d n k : ℕ}
  (Ψ : (Fin (n + k) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ) (i : Fin n)
  (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.gradSqAt i (fun X => Ψ (Fin.append X Y)) X =
    PhyslibColdAtoms.ManyAtoms.gradSqAt (Fin.castAdd k i) Ψ (Fin.append X Y)
```

### `PhyslibColdAtoms.ManyAtoms.integral_append`

Fubini for the two groups.

```lean
theorem PhyslibColdAtoms.ManyAtoms.integral_append {d n k : ℕ}
  {F : (Fin (n + k) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℝ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  (∀ᵐ (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d),
      MeasureTheory.Integrable (fun X => F (Fin.append X Y)) MeasureTheory.volume) ∧
    MeasureTheory.Integrable
        (fun Y => ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), F (Fin.append X Y))
        MeasureTheory.volume ∧
      ∫ (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d) (X :
          Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), F (Fin.append X Y) =
        ∫ (Z : Fin (n + k) → PhyslibColdAtoms.ManyAtoms.Pos d), F Z
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

### `PhyslibColdAtoms.ManyAtoms.ae_isGas_append`

```lean
theorem PhyslibColdAtoms.ManyAtoms.ae_isGas_append {d n k : ℕ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Ψ : (Fin (n + k) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ) :
  ∀ᵐ (Y : Fin k → PhyslibColdAtoms.ManyAtoms.Pos d),
    PhyslibColdAtoms.ManyAtoms.IsGas V fun X => Ψ (Fin.append X Y)
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ`

### `PhyslibColdAtoms.ManyAtoms.energy_ge`

**`N = n + 1 + k` atoms, repulsion `w₁` and attraction `w₂`.** No state has a lower energy per atom
than `e - w₁(0)/(2n) - w₂(0)/k`, with `e` any lower bound for the energy of a condensate.

```lean
theorem PhyslibColdAtoms.ManyAtoms.energy_ge {d n k : ℕ} {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁) (hm₁ : Measurable w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) {e : ℝ}
  (he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V (fun x => w₁ x - w₂ x) e) (hn : 0 < n)
  (hk : 0 < k) {Ψ : (Fin (n + 1 + k) → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ}
  (h : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ)
  (h1 : ∫ (X : Fin (n + 1 + k) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Ψ X‖ ^ 2 = 1)
  {i j : Fin (n + 1 + k)} (hij : i ≠ j) :
  e - w₁ 0 / (2 * ↑n) - w₂ 0 / ↑k ≤
    PhyslibColdAtoms.ManyAtoms.oneBodyAt m V i Ψ +
      1 / 2 *
        ∫ (X : Fin (n + 1 + k) → PhyslibColdAtoms.ManyAtoms.Pos d),
          (w₁ (X i - X j) - w₂ (X i - X j)) * ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hm₁ : Measurable w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hm₂ : Measurable w₂`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `he : PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V (fun x => w₁ x - w₂ x) e`
- `hn : 0 < n`
- `hk : 0 < k`
- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ`
- `h1 : ∫ (X : Fin (n + 1 + k) → PhyslibColdAtoms.ManyAtoms.Pos d), ‖Ψ X‖ ^ 2 = 1`
- `hij : i ≠ j`

## H. The limit

### `PhyslibColdAtoms.ManyAtoms.manyEnergy_eq`

The energy of `N` bosons with the interaction `w/(N - 1)`, in terms of one atom and one pair.

```lean
theorem PhyslibColdAtoms.ManyAtoms.manyEnergy_eq {d n : ℕ} {V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {Ψ : (Fin n → PhyslibColdAtoms.ManyAtoms.Pos d) → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ)
  (m : ℝ) {i j : Fin n} (hij : i ≠ j) (hn : 2 ≤ n) :
  PhyslibColdAtoms.ManyAtoms.manyEnergy m V (fun x => w x / (↑n - 1)) Ψ =
    ↑n *
      (PhyslibColdAtoms.ManyAtoms.oneBodyAt m V i Ψ +
        1 / 2 * ∫ (X : Fin n → PhyslibColdAtoms.ManyAtoms.Pos d), w (X i - X j) * ‖Ψ X‖ ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.ManyAtoms.IsGas V Ψ`
- `hij : i ≠ j`
- `hn : 2 ≤ n`

### `PhyslibColdAtoms.ManyAtoms.hartreeEnergy`

The lowest energy of a condensate, per atom, with the interaction `w/(N - 1)`.

```lean
def PhyslibColdAtoms.ManyAtoms.hartreeEnergy {d : ℕ} (m : ℝ)
  (V w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def hartreeEnergy (m : ℝ) (V w : Pos d → ℝ) : ℝ :=
  sInf {E | ∃ ψ, IsOneState V w ψ ∧ oneBody m V ψ + 1 / 2 * pairEnergy w ψ = E}
```

### `PhyslibColdAtoms.ManyAtoms.bddBelow_hartree`

```lean
theorem PhyslibColdAtoms.ManyAtoms.bddBelow_hartree {d : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) {C : ℝ} (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) {m : ℝ}
  (hm : 0 < m) {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) :
  BddBelow
    {E |
      ∃ ψ,
        PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ ∧
          PhyslibColdAtoms.ManyAtoms.oneBody m V ψ +
              1 / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w ψ =
            E}
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`

### `PhyslibColdAtoms.ManyAtoms.isHartreeBound_hartreeEnergy`

```lean
theorem PhyslibColdAtoms.ManyAtoms.isHartreeBound_hartreeEnergy {d : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hwm : Measurable w) {C : ℝ}
  (hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) :
  PhyslibColdAtoms.ManyAtoms.IsHartreeBound m V w (PhyslibColdAtoms.ManyAtoms.hartreeEnergy m V w)
```

Hypotheses:

- `hwm : Measurable w`
- `hC : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |w x| ≤ C`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`

### `PhyslibColdAtoms.ManyAtoms.abs_sub_le'`

```lean
theorem PhyslibColdAtoms.ManyAtoms.abs_sub_le' {d : ℕ} {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  |w₁ x - w₂ x| ≤ w₁ 0 + w₂ 0
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`

### `PhyslibColdAtoms.ManyAtoms.product_mem_energies`

`N` atoms in one state have `N` times the Hartree energy.

```lean
theorem PhyslibColdAtoms.ManyAtoms.product_mem_energies {d N : ℕ} {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hwm : Measurable w) (hN : ↑N - 1 ≠ 0) {m : ℝ} {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  ↑N *
      (PhyslibColdAtoms.ManyAtoms.oneBody m V ψ +
        1 / 2 * PhyslibColdAtoms.ManyAtoms.pairEnergy w ψ) ∈
    PhyslibColdAtoms.ManyAtoms.energies N m V fun x => w x / (↑N - 1)
```

Hypotheses:

- `hwm : Measurable w`
- `hN : ↑N - 1 ≠ 0`
- `h : PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`

### `PhyslibColdAtoms.ManyAtoms.groundEnergy_bounds_positive`

**The lowest energy of `N = n + 1` atoms with an interaction of positive type**: within
`w(0)/(2(N - 1))` per atom of the condensate's.

```lean
theorem PhyslibColdAtoms.ManyAtoms.groundEnergy_bounds_positive {d n : ℕ}
  {w : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w)
  (hwm : Measurable w) {m : ℝ} (hm : 0 < m) {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) (hn : 0 < n)
  (hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ) :
  PhyslibColdAtoms.ManyAtoms.hartreeEnergy m V w - w 0 / (2 * ↑n) ≤
      (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1) m V fun x => w x / (↑(n + 1) - 1)) /
        ↑(n + 1) ∧
    (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1) m V fun x => w x / (↑(n + 1) - 1)) / ↑(n + 1) ≤
      PhyslibColdAtoms.ManyAtoms.hartreeEnergy m V w
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hn : 0 < n`
- `hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V w ψ`

### `PhyslibColdAtoms.ManyAtoms.energies_ge`

Every energy of `N = n + 1 + k` atoms is above the condensate's, up to an error of order `1/N`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.energies_ge {d n k : ℕ} {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁) (hm₁ : Measurable w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) (hn : 0 < n) (hk : 0 < k) {E : ℝ}
  (hE :
    E ∈
      PhyslibColdAtoms.ManyAtoms.energies (n + 1 + k) m V fun x =>
        (w₁ x - w₂ x) / (↑(n + 1 + k) - 1)) :
  ↑(n + 1 + k) *
      ((PhyslibColdAtoms.ManyAtoms.hartreeEnergy m V fun x => w₁ x - w₂ x) - w₁ 0 / (2 * ↑n) -
        w₂ 0 / ↑k) ≤
    E
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hm₁ : Measurable w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hm₂ : Measurable w₂`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hn : 0 < n`
- `hk : 0 < k`
- `hE : E ∈ PhyslibColdAtoms.ManyAtoms.energies (n + 1 + k) m V fun x => (w₁ x - w₂ x) / (↑(n + 1 + k) - 1)`

### `PhyslibColdAtoms.ManyAtoms.groundEnergy_bounds`

**The lowest energy of `N = n + 1 + k` atoms**, from both sides.

```lean
theorem PhyslibColdAtoms.ManyAtoms.groundEnergy_bounds {d n k : ℕ}
  {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁) (hm₁ : Measurable w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x) (hn : 0 < n) (hk : 0 < k)
  (hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V (fun x => w₁ x - w₂ x) ψ) :
  (PhyslibColdAtoms.ManyAtoms.hartreeEnergy m V fun x => w₁ x - w₂ x) - w₁ 0 / (2 * ↑n) -
        w₂ 0 / ↑k ≤
      (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1 + k) m V fun x =>
          (w₁ x - w₂ x) / (↑(n + 1 + k) - 1)) /
        ↑(n + 1 + k) ∧
    (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1 + k) m V fun x =>
          (w₁ x - w₂ x) / (↑(n + 1 + k) - 1)) /
        ↑(n + 1 + k) ≤
      PhyslibColdAtoms.ManyAtoms.hartreeEnergy m V fun x => w₁ x - w₂ x
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hm₁ : Measurable w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hm₂ : Measurable w₂`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hn : 0 < n`
- `hk : 0 < k`
- `hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V (fun x => w₁ x - w₂ x) ψ`

### `PhyslibColdAtoms.ManyAtoms.meanFieldLimit`

**The mean-field limit.** For an interaction `w₁ - w₂` with both parts of positive type, the
lowest energy per atom of `N` bosons with the interaction `(w₁ - w₂)/(N - 1)` tends to the lowest
energy of a condensate. The hypothesis `hne` says that there is a state of finite energy at all.

```lean
theorem PhyslibColdAtoms.ManyAtoms.meanFieldLimit {d : ℕ} {w₁ w₂ : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁) (hm₁ : Measurable w₁)
  (hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂) (hm₂ : Measurable w₂) {m : ℝ} (hm : 0 < m)
  {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V (fun x => w₁ x - w₂ x) ψ) :
  PhyslibColdAtoms.ManyAtoms.MeanFieldLimit m V fun x => w₁ x - w₂ x
```

Hypotheses:

- `hw₁ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₁`
- `hm₁ : Measurable w₁`
- `hw₂ : PhyslibColdAtoms.ManyAtoms.IsPositiveType w₂`
- `hm₂ : Measurable w₂`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V (fun x => w₁ x - w₂ x) ψ`

### `PhyslibColdAtoms.ManyAtoms.meanFieldLimit_cosTransform`

**The mean-field limit for every interaction with an integrable Fourier transform** `g`, of any
sign: `w(x) = ∫ g(k) cos(k·x) dk`.

```lean
theorem PhyslibColdAtoms.ManyAtoms.meanFieldLimit_cosTransform {d : ℕ}
  {g : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hg : MeasureTheory.Integrable g MeasureTheory.volume)
  {m : ℝ} (hm : 0 < m) {V : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  (hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x)
  (hne :
    ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V (PhyslibColdAtoms.ManyAtoms.cosTransform g) ψ) :
  PhyslibColdAtoms.ManyAtoms.MeanFieldLimit m V (PhyslibColdAtoms.ManyAtoms.cosTransform g)
```

Hypotheses:

- `hg : MeasureTheory.Integrable g MeasureTheory.volume`
- `hm : 0 < m`
- `hV : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), 0 ≤ V x`
- `hne : ∃ ψ, PhyslibColdAtoms.ManyAtoms.IsOneState V (PhyslibColdAtoms.ManyAtoms.cosTransform g) ψ`
