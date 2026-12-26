# Keeping pairs outside the momentum windows in the Bell test

Module `PhyslibColdAtoms.Scattering.WholePairTable`, source [`PhyslibColdAtoms/Scattering/WholePairTable.lean`](../../../PhyslibColdAtoms/Scattering/WholePairTable.lean).

## Overview

Each side first asks whether the atom lies in its two windows, without
resolving which of them. Suppose the two answers always agree. Inside the
windows the splitters mix the two branches and each detector has efficiency
85%. Outside, both sides report no click. A missed atom scores `+1` in
either case. Thus the outcome table has nine entries and uses every pair.

## Key results

* `pairedClicks_law` gives positive or zero probabilities with sum one.
* `pairedClicks_marginals` shows that neither single-atom distribution
  depends on the other setting.
* `pairedClicks_bellS` shows exactly how the fraction inside the windows
  scales the excess of the CHSH value over two.

## Hypotheses

The fraction is independent of the settings. The two losses inside are
independent of one another and of the outcomes. The packet results require
a positive weight in the two branches and use ideal balanced splitters.

### `PhyslibColdAtoms.Scattering.pairedClicks`

The joint click law when both windows pass with probability `p` and
otherwise neither passes. `P` is the two-port law before detector loss.

```lean
def PhyslibColdAtoms.Scattering.pairedClicks (p : ℝ) (P : Fin 2 → Fin 2 → ℝ)
  (i j : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
noncomputable def pairedClicks (p : ℝ) (P : Fin 2 → Fin 2 → ℝ) (i j : Click) : ℝ :=
  p * lossyProb (17 / 20) (17 / 20) P i j +
    (1 - p) * (if i = none ∧ j = none then 1 else 0)
```

### `PhyslibColdAtoms.Scattering.clickProduct`

Both an atom outside its windows and a detector miss score `+1`.

```lean
def PhyslibColdAtoms.Scattering.clickProduct
  (Q : PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ) : ℝ
```

Definition:

```lean
noncomputable def clickProduct (Q : Click → Click → ℝ) : ℝ :=
  ∑ i, ∑ j, value 1 i * value 1 j * Q i j
```

### `PhyslibColdAtoms.Scattering.clickProduct_pairedClicks`

A recorded double miss contributes one to the correlation.

```lean
theorem PhyslibColdAtoms.Scattering.clickProduct_pairedClicks (p : ℝ) (P : Fin 2 → Fin 2 → ℝ) :
  PhyslibColdAtoms.Scattering.clickProduct (PhyslibColdAtoms.Scattering.pairedClicks p P) =
    p * PhyslibQuantumMechanics.Bell.trialCorr (17 / 20) (17 / 20) 1 P + (1 - p)
```

### `PhyslibColdAtoms.Scattering.pairedClicks_bellS`

The excess of the four-setting score over two is multiplied by `p`.

```lean
theorem PhyslibColdAtoms.Scattering.pairedClicks_bellS (p : ℝ) (P : ℝ → ℝ → Fin 2 → Fin 2 → ℝ)
  (a₀ a₁ b₀ b₁ : ℝ) :
  PhyslibQuantumMechanics.Bell.bellS
      (fun a b =>
        PhyslibColdAtoms.Scattering.clickProduct
          (PhyslibColdAtoms.Scattering.pairedClicks p (P a b)))
      a₀ a₁ b₀ b₁ =
    2 +
      p *
        (PhyslibQuantumMechanics.Bell.bellS
            (fun a b => PhyslibQuantumMechanics.Bell.trialCorr (17 / 20) (17 / 20) 1 (P a b)) a₀ a₁
            b₀ b₁ -
          2)
```

### `PhyslibColdAtoms.Scattering.pairedClicks_law`

The full law for two packet branches and the pairs outside the windows.
No settings or outcomes are dropped from the normalisation.

```lean
theorem PhyslibColdAtoms.Scattering.pairedClicks_law.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν)
  (h : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) (a b : ℝ) :
  have Q :=
    PhyslibColdAtoms.Scattering.pairedClicks p
      (PhyslibColdAtoms.Scattering.packetTable ν (fun x => PhyslibQuantumMechanics.Bragg.splitter a)
        (fun x => PhyslibQuantumMechanics.Bragg.splitter b) u w);
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ Q i j) ∧ ∑ i, ∑ j, Q i j = 1
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.pairedSingle`

Each port occurs with probability `17p/40` on its own side.

```lean
def PhyslibColdAtoms.Scattering.pairedSingle (p : ℝ) : PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
noncomputable def pairedSingle (p : ℝ) : Click → ℝ
  | none => 1 - 17 * p / 20
  | some _ => 17 * p / 40
```

### `PhyslibColdAtoms.Scattering.pairedClicks_marginals`

Both single-atom laws are independent of both phases, including the
probability of no click.

```lean
theorem PhyslibColdAtoms.Scattering.pairedClicks_marginals.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (p : ℝ) (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (a b : ℝ) (i : PhyslibQuantumMechanics.Bell.Click) :
  have Q :=
    PhyslibColdAtoms.Scattering.pairedClicks p
      (PhyslibColdAtoms.Scattering.packetTable ν (fun x => PhyslibQuantumMechanics.Bragg.splitter a)
        (fun x => PhyslibQuantumMechanics.Bragg.splitter b) u w);
  ∑ j, Q i j = PhyslibColdAtoms.Scattering.pairedSingle p i ∧
    ∑ j, Q j i = PhyslibColdAtoms.Scattering.pairedSingle p i
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`
