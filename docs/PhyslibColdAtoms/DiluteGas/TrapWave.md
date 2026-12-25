# Atoms in a trap: taking the condensate out of the wave

Module `PhyslibColdAtoms.DiluteGas.TrapWave`, source [`PhyslibColdAtoms/DiluteGas/TrapWave.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapWave.lean).

## Overview

Let `Φ > 0` be a wave of one atom with `-ΔΦ + WΦ = qΦ`. Every wave of the gas is `Ψ = ∏ Φ(xᵢ) F`, and

  `∫ ∑ᵢ (|∇ᵢΨ|² + W(xᵢ)|Ψ|²) = ∫ ∏ Φ(xₖ)² ∑ᵢ |∇ᵢF|² + ∫ ∑ᵢ q(xᵢ)|Ψ|²`.

There is no cross term. The trap is gone: `F` is the wave of a gas without a trap, with the
slowly varying weight `∏ Φ²`.

## Key results

* `weighted_dir` : the identity at one point and along one direction, up to a total derivative.
* `integral_gradAt_eq` : the identity for all atoms.
* `integral_gradSq_eq` : the identity for one atom.
* `integral_trapped_eq` : **the energy of the trapped gas**, with the condensate taken out.
* `isWave_quot` : `F` vanishes where `Ψ` does, in the hard cores.

## A. One direction

### `PhyslibColdAtoms.DiluteGas.weighted_dir`

`P²|∂(Ψ/P)|² = |∂Ψ|² - ∂(h|Ψ|²) + (∂h + h²)|Ψ|²` where `∂P = hP`.

```lean
theorem PhyslibColdAtoms.DiluteGas.weighted_dir.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Ψ : E → ℂ} {P h : E → ℝ} {X v : E} (hΨ : DifferentiableAt ℝ Ψ X)
  (hP : DifferentiableAt ℝ P X) (hh : DifferentiableAt ℝ h X) (h0 : P X ≠ 0)
  (hv : (fderiv ℝ P X) v = h X * P X) :
  P X ^ 2 * ‖(fderiv ℝ (fun Y => (P Y)⁻¹ • Ψ Y) X) v‖ ^ 2 =
    ‖(fderiv ℝ Ψ X) v‖ ^ 2 - (fderiv ℝ (fun Y => h Y * ‖Ψ Y‖ ^ 2) X) v +
      ((fderiv ℝ h X) v + h X ^ 2) * ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hΨ : DifferentiableAt ℝ Ψ X`
- `hP : DifferentiableAt ℝ P X`
- `hh : DifferentiableAt ℝ h X`
- `h0 : P X ≠ 0`
- `hv : (fderiv ℝ P X) v = h X * P X`

### `PhyslibColdAtoms.DiluteGas.integral_fderiv_zero`

A total derivative of a function with compact support has no integral.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_fderiv_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {G : E → ℝ} (hG : ContDiff ℝ 1 G)
  (hc : HasCompactSupport G) (v : E) : ∫ (X : E), (fderiv ℝ G X) v ∂μ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hG : ContDiff ℝ 1 G`
- `hc : HasCompactSupport G`

## B. The wave of one atom

### `PhyslibColdAtoms.DiluteGas.logSlope`

`∂ₐΦ/Φ`.

```lean
def PhyslibColdAtoms.DiluteGas.logSlope (Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (a : Fin 3)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def logSlope (Φ : Pos 3 → ℝ) (a : Fin 3) (x : Pos 3) : ℝ :=
  fderiv ℝ Φ x (Pi.single a 1) / Φ x
```

### `PhyslibColdAtoms.DiluteGas.lapR`

`ΔΦ` for a real function.

```lean
def PhyslibColdAtoms.DiluteGas.lapR (Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def lapR (Φ : Pos 3 → ℝ) (x : Pos 3) : ℝ :=
  ∑ a, fderiv ℝ (fun y => fderiv ℝ Φ y (Pi.single a 1)) x (Pi.single a 1)
```

### `PhyslibColdAtoms.DiluteGas.contDiff_slope`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_slope {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (a : Fin 3) : ContDiff ℝ 1 fun x => (fderiv ℝ Φ x) (Pi.single a 1)
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`

### `PhyslibColdAtoms.DiluteGas.continuous_lapR`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_lapR {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 2 Φ) : Continuous (PhyslibColdAtoms.DiluteGas.lapR Φ)
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`

### `PhyslibColdAtoms.DiluteGas.contDiff_logSlope`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_logSlope {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x) (a : Fin 3) :
  ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.logSlope Φ a)
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`

### `PhyslibColdAtoms.DiluteGas.sum_logSlope`

```lean
theorem PhyslibColdAtoms.DiluteGas.sum_logSlope {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ∑ a,
      ((fderiv ℝ (PhyslibColdAtoms.DiluteGas.logSlope Φ a) x) (Pi.single a 1) +
        PhyslibColdAtoms.DiluteGas.logSlope Φ a x ^ 2) =
    PhyslibColdAtoms.DiluteGas.lapR Φ x / Φ x
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`

### `PhyslibColdAtoms.DiluteGas.integral_gradSq_eq`

**One atom**: `∫|∇ψ|² = ∫Φ²|∇(ψ/Φ)|² - ∫(ΔΦ/Φ)|ψ|²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_gradSq_eq {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.ManyAtoms.gradSq ψ x =
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        Φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => (Φ y)⁻¹ • ψ y) x) -
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.DiluteGas.lapR Φ x / Φ x * ‖ψ x‖ ^ 2
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hψ : ContDiff ℝ 1 ψ`
- `hc : HasCompactSupport ψ`

## C. All atoms

### `PhyslibColdAtoms.DiluteGas.allIn`

All atoms in the state `Φ`.

```lean
def PhyslibColdAtoms.DiluteGas.allIn.{u_1} {ι : Type u_1} [Fintype ι]
  (Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def allIn (Φ : Pos 3 → ℝ) (X : ι → Pos 3) : ℝ := ∏ i, Φ (X i)
```

### `PhyslibColdAtoms.DiluteGas.allIn_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.allIn_pos.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 < PhyslibColdAtoms.DiluteGas.allIn Φ X
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`

### `PhyslibColdAtoms.DiluteGas.contDiff_allIn`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_allIn.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {n : WithTop ℕ∞} (hΦ : ContDiff ℝ n Φ) :
  ContDiff ℝ n (PhyslibColdAtoms.DiluteGas.allIn Φ)
```

Hypotheses:

- `hΦ : ContDiff ℝ n Φ`

### `PhyslibColdAtoms.DiluteGas.fderiv_comp_apply`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_comp_apply.{u_1} {ι : Type u_1} [Fintype ι]
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3} {i : ι}
  (hg : DifferentiableAt ℝ g (X i)) (v : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  (fderiv ℝ (fun Y => g (Y i)) X) v = (fderiv ℝ g (X i)) (v i)
```

Hypotheses:

- `hg : DifferentiableAt ℝ g (X i)`

### `PhyslibColdAtoms.DiluteGas.fderiv_allIn`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_allIn.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} [DecidableEq ι] (hΦ : ContDiff ℝ 2 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (i : ι) (a : Fin 3) :
  (fderiv ℝ (PhyslibColdAtoms.DiluteGas.allIn Φ) X) (Pi.single i (Pi.single a 1)) =
    PhyslibColdAtoms.DiluteGas.logSlope Φ a (X i) * PhyslibColdAtoms.DiluteGas.allIn Φ X
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`

### `PhyslibColdAtoms.DiluteGas.quot`

`Ψ` without the condensate.

```lean
def PhyslibColdAtoms.DiluteGas.quot.{u_1} {ι : Type u_1} [Fintype ι]
  (Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℂ
```

Definition:

```lean
noncomputable def quot (Φ : Pos 3 → ℝ) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : ℂ := (allIn Φ X)⁻¹ • Ψ X
```

### `PhyslibColdAtoms.DiluteGas.contDiff_quot`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_quot.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hΦ : ContDiff ℝ 2 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) :
  ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.quot Φ Ψ)
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.allIn_sq_mul_norm_quot`

```lean
theorem PhyslibColdAtoms.DiluteGas.allIn_sq_mul_norm_quot.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 * ‖PhyslibColdAtoms.DiluteGas.quot Φ Ψ X‖ ^ 2 = ‖Ψ X‖ ^ 2
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`

### `PhyslibColdAtoms.DiluteGas.isWave_quot`

```lean
theorem PhyslibColdAtoms.DiluteGas.isWave_quot.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hΦ : ContDiff ℝ 2 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} {S : PhyslibColdAtoms.Scattering.ShortRange}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) :
  PhyslibColdAtoms.DiluteGas.IsWave S (PhyslibColdAtoms.DiluteGas.quot Φ Ψ)
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.allIn_sq_mul_gradAt`

One atom of many, up to a total derivative.

```lean
theorem PhyslibColdAtoms.DiluteGas.allIn_sq_mul_gradAt.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} [DecidableEq ι] (hΦ : ContDiff ℝ 2 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
      PhyslibColdAtoms.DiluteGas.gradAt i (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) X =
    PhyslibColdAtoms.DiluteGas.gradAt i Ψ X -
        ∑ a,
          (fderiv ℝ (fun Y => PhyslibColdAtoms.DiluteGas.logSlope Φ a (Y i) * ‖Ψ Y‖ ^ 2) X)
            (Pi.single i (Pi.single a 1)) +
      PhyslibColdAtoms.DiluteGas.lapR Φ (X i) / Φ (X i) * ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.integrable_weight`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_weight.{u_1} {ι : Type u_1} [Fintype ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hc : HasCompactSupport Ψ)
  {g : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ} (hg : Continuous g) (hΨ : Continuous Ψ) :
  MeasureTheory.Integrable (fun X => g X * ‖Ψ X‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hc : HasCompactSupport Ψ`
- `hg : Continuous g`
- `hΨ : Continuous Ψ`

### `PhyslibColdAtoms.DiluteGas.integrable_gradAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_gradAt.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
  (i : ι) : MeasureTheory.Integrable (PhyslibColdAtoms.DiluteGas.gradAt i Ψ) MeasureTheory.volume
```

Hypotheses:

- `hΨ : ContDiff ℝ 1 Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.integral_gradAt_eq`

**The kinetic energy of an atom**, with the condensate taken out of the wave.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_gradAt_eq.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} [DecidableEq ι] (hΦ : ContDiff ℝ 2 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
  (i : ι) :
  MeasureTheory.Integrable
      (fun X =>
        PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
          PhyslibColdAtoms.DiluteGas.gradAt i (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) X)
      MeasureTheory.volume ∧
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.gradAt i Ψ X =
      (∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
            PhyslibColdAtoms.DiluteGas.gradAt i (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) X) -
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.DiluteGas.lapR Φ (X i) / Φ (X i) * ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hΨ : ContDiff ℝ 1 Ψ`
- `hc : HasCompactSupport Ψ`

### `PhyslibColdAtoms.DiluteGas.integrable_repulsion`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_repulsion.{u_1} {ι : Type u_1} [Fintype ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hc : HasCompactSupport Ψ)
  {S : PhyslibColdAtoms.Scattering.ShortRange} (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (i j : ι) :
  MeasureTheory.Integrable (fun X => S.U (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) * ‖Ψ X‖ ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `hc : HasCompactSupport Ψ`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.integral_trapped_eq`

**The energy of the trapped gas**, with the condensate taken out of the wave: what is left is the
energy of a gas without a trap, with the weight `∏ Φ²`, and a potential `q = W - ΔΦ/Φ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_trapped_eq.{u_1} {ι : Type u_1} [Fintype ι]
  {Φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} [DecidableEq ι] (hΦ : ContDiff ℝ 2 Φ)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hc : HasCompactSupport Ψ)
  {S : PhyslibColdAtoms.Scattering.ShortRange} (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {W : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hW : Continuous W) :
  MeasureTheory.Integrable
      (fun X =>
        PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
          ∑ i, PhyslibColdAtoms.DiluteGas.atomDensity S (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) i X)
      MeasureTheory.volume ∧
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∑ i, (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X + W (X i) * ‖Ψ X‖ ^ 2) =
      (∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          PhyslibColdAtoms.DiluteGas.allIn Φ X ^ 2 *
            ∑ i,
              PhyslibColdAtoms.DiluteGas.atomDensity S (PhyslibColdAtoms.DiluteGas.quot Φ Ψ) i X) +
        ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
          ∑ i, (W (X i) - PhyslibColdAtoms.DiluteGas.lapR Φ (X i) / Φ (X i)) * ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hΦ : ContDiff ℝ 2 Φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 < Φ x`
- `hc : HasCompactSupport Ψ`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hW : Continuous W`
