# `S` from whole trials, with several pairs and detectors that miss atoms

Module `PhyslibColdAtoms.Scattering.TrialBell`, source [`PhyslibColdAtoms/Scattering/TrialBell.lean`](../../../PhyslibColdAtoms/Scattering/TrialBell.lean).

## Overview

In `CrossedCollision` each trial holds one pair and `S` counts the pairs that both detectors see. An experiment counts coincidences: one
atom of each kind with fitting momenta, whatever pairs they come from. Here a trial holds any number of independent pairs, and each
detector registers an atom with some probability.

## Key results

* `measurePreserving_split`, `setLIntegral_selected` : from the momenta of the two atoms to the total momentum and the offset.
* `IsWaveOfPair` : the wave of a pair as one function of the two momenta.
* `trialCHSH` : `S` from the mean numbers of coincidences.
* `trialCHSH_ge` : **`S ≥ (S₁ - 4r)/(1 + r)`**, with `S₁` for one pair in each trial and `r` accidental coincidences for each true one.
  The efficiencies of the detectors drop out, because true and accidental coincidences lose the same part.

## Hypotheses

Those of `CrossedCollision` without the one pair in each trial. The laser beams are the same in every trial. The pairs are independent and have the same state, the efficiency of a
detector is the same for all momenta, and the two selected regions of an atom don't overlap. Only coincidences are counted, so the
result assumes that the atoms that are missed are like the others.

## A. From the momenta of the atoms to the total momentum and the offset

### `PhyslibColdAtoms.Scattering.TwoMasses.split`

The momenta of both atoms, up to `±p` or `±p'`, for the total momentum `P` and the offset `x`.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.split (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def TwoMasses.split (y : Space3 × Space3) : Space3 × Space3 := (M.μ₁ • y.1 + y.2, M.μ₂ • y.1 - y.2)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.selected`

The momenta of the two atoms with a total momentum in `W` and an offset in `V`.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (W V : Set PhyslibColdAtoms.Scattering.Space3) :
  Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
def TwoMasses.selected (W V : Set Space3) : Set (Space3 × Space3) := {κ | κ.1 + κ.2 ∈ W ∧ M.μ₂ • κ.1 - M.μ₁ • κ.2 ∈ V}
```

### `PhyslibColdAtoms.Scattering.measurableSet_selected`

```lean
theorem PhyslibColdAtoms.Scattering.measurableSet_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {W V : Set PhyslibColdAtoms.Scattering.Space3} (hW : MeasurableSet W) (hV : MeasurableSet V) :
  MeasurableSet (M.selected W V)
```

Hypotheses:

- `hW : MeasurableSet W`
- `hV : MeasurableSet V`

### `PhyslibColdAtoms.Scattering.split_mem`

```lean
theorem PhyslibColdAtoms.Scattering.split_mem (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (W V : Set PhyslibColdAtoms.Scattering.Space3)
  (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) :
  M.split y ∈ M.selected W V ↔ y ∈ W ×ˢ V
```

### `PhyslibColdAtoms.Scattering.measurePreserving_split`

```lean
theorem PhyslibColdAtoms.Scattering.measurePreserving_split (M : PhyslibColdAtoms.Scattering.TwoMasses) :
  MeasureTheory.MeasurePreserving M.split MeasureTheory.volume MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.setLIntegral_selected`

```lean
theorem PhyslibColdAtoms.Scattering.setLIntegral_selected (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {W V : Set PhyslibColdAtoms.Scattering.Space3} (hW : MeasurableSet W) (hV : MeasurableSet V)
  {g : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3 → ENNReal}
  (hg : Measurable g) :
  ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in
      M.selected W V, g κ =
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in W ×ˢ V,
      g (M.split y)
```

Hypotheses:

- `hW : MeasurableSet W`
- `hV : MeasurableSet V`
- `hg : Measurable g`

### `PhyslibColdAtoms.Scattering.IsWaveOfPair`

**`Φ` is the wave of the pair in the momenta of both atoms**, as a function that can be measured in both together. For each total
momentum it agrees with the relative wave `Ψ P` at almost every relative momentum.

```lean
structure PhyslibColdAtoms.Scattering.IsWaveOfPair (M : PhyslibColdAtoms.Scattering.TwoMasses) (t : ℝ)
  (Ψ Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ) : Prop
```

Definition:

```lean
structure IsWaveOfPair (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (Φ : Space3 → Space3 → ℂ) : Prop where
  measurable : Measurable (Function.uncurry Φ)
  ae : ∀ P, ∀ᵐ K : Space3, Φ (M.μ₁ • P + K) (M.μ₂ • P - K) = atomWave M t Ψ (M.μ₁ • P + K) (M.μ₂ • P - K)
```

### `PhyslibColdAtoms.Scattering.IsWaveOfPair.four`

The four amplitudes for almost every offset.

```lean
theorem PhyslibColdAtoms.Scattering.IsWaveOfPair.four {M : PhyslibColdAtoms.Scattering.TwoMasses} {t : ℝ}
  {Ψ Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ)
  (p p' P : PhyslibColdAtoms.Scattering.Space3) :
  ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3),
    PhyslibColdAtoms.Scattering.fourPair (Φ (p + (M.split (P, x)).1) (-p + (M.split (P, x)).2))
        (Φ (p + (M.split (P, x)).1) (-p' + (M.split (P, x)).2))
        (Φ (p' + (M.split (P, x)).1) (-p + (M.split (P, x)).2))
        (Φ (p' + (M.split (P, x)).1) (-p' + (M.split (P, x)).2)) =
      PhyslibColdAtoms.Scattering.fourState M t Ψ p p' P x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ`

### `PhyslibColdAtoms.Scattering.IsWaveOfPair.lintegral_eq`

The number of pairs of such a wave.

```lean
theorem PhyslibColdAtoms.Scattering.IsWaveOfPair.lintegral_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {t : ℝ} {Ψ Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ) :
  ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
      ‖Φ y.1 y.2‖ₑ ^ 2 =
    ∫⁻ (P : PhyslibColdAtoms.Scattering.Space3) (K : PhyslibColdAtoms.Scattering.Space3),
      ‖PhyslibColdAtoms.Scattering.momenta (Ψ P) K‖ₑ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ`

## B. The pulses in terms of each atom's own momentum

### `PhyslibColdAtoms.Scattering.firstPulses`

The pulses of the first atom at the momentum `κ` up to `p` or `p'`, with the strength of the beams that it sees.

```lean
def PhyslibColdAtoms.Scattering.firstPulses (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def firstPulses (P₀ p p' : Space3) (t φ : ℝ) (κ : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  pulses₁ M (B.seen κ κ) P₀ p p' t φ 0 κ
```

### `PhyslibColdAtoms.Scattering.secondPulses`

The pulses of the second atom at the momentum `κ` up to `-p` or `-p'`.

```lean
def PhyslibColdAtoms.Scattering.secondPulses (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def secondPulses (P₀ p p' : Space3) (t φ : ℝ) (κ : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  pulses₂ M (B.seen κ κ) P₀ p p' t φ 0 (-κ)
```

### `PhyslibColdAtoms.Scattering.firstPulses_split`

```lean
theorem PhyslibColdAtoms.Scattering.firstPulses_split (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (P x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.firstPulses M B P₀ p p' t φ (M.split (P, x)).1 =
    PhyslibColdAtoms.Scattering.pulses₁ M (B.at M P x) P₀ p p' t φ P x
```

### `PhyslibColdAtoms.Scattering.secondPulses_split`

```lean
theorem PhyslibColdAtoms.Scattering.secondPulses_split (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (P x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.secondPulses M B P₀ p p' t φ (M.split (P, x)).2 =
    PhyslibColdAtoms.Scattering.pulses₂ M (B.at M P x) P₀ p p' t φ P x
```

### `PhyslibColdAtoms.Scattering.pulses_facts`

```lean
theorem PhyslibColdAtoms.Scattering.pulses_facts (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) :
  (∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.firstPulses M B P₀ p p' t φ κ ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
    (∀ (κ : PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.secondPulses M B P₀ p p' t φ κ ∈
          Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (∀ (i j : Fin 2),
          Measurable fun κ => PhyslibColdAtoms.Scattering.firstPulses M B P₀ p p' t φ κ i j) ∧
        ∀ (i j : Fin 2),
          Measurable fun κ => PhyslibColdAtoms.Scattering.secondPulses M B P₀ p p' t φ κ i j
```

## C. `S` from the counts of whole trials

### `PhyslibColdAtoms.Scattering.countCorr`

The correlation from four mean counts.

```lean
def PhyslibColdAtoms.Scattering.countCorr (N : Fin 2 → Fin 2 → ENNReal) : ℝ
```

Definition:

```lean
noncomputable def countCorr (N : Fin 2 → Fin 2 → ℝ≥0∞) : ℝ :=
  corr (fun i j => (N i j).toReal) / ((N 0 0).toReal + (N 0 1).toReal + (N 1 0).toReal + (N 1 1).toReal)
```

### `PhyslibColdAtoms.Scattering.countCorr_add`

Counts that are a sum of true and accidental ones.

```lean
theorem PhyslibColdAtoms.Scattering.countCorr_add {N P A : Fin 2 → Fin 2 → ENNReal} {a b : ENNReal}
  (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hP : ∀ (i j : Fin 2), P i j ≠ ⊤) (hA : ∀ (i j : Fin 2), A i j ≠ ⊤)
  (h : ∀ (i j : Fin 2), N i j = a * P i j + b * A i j) :
  PhyslibColdAtoms.Scattering.countCorr N =
    ((a.toReal * PhyslibQuantumMechanics.Bell.corr fun i j => (P i j).toReal) +
        b.toReal * PhyslibQuantumMechanics.Bell.corr fun i j => (A i j).toReal) /
      (a.toReal * (∑ i, ∑ j, P i j).toReal + b.toReal * (∑ i, ∑ j, A i j).toReal)
```

Hypotheses:

- `ha : a ≠ ⊤`
- `hb : b ≠ ⊤`
- `hP : ∀ (i j : Fin 2), P i j ≠ ⊤`
- `hA : ∀ (i j : Fin 2), A i j ≠ ⊤`
- `h : ∀ (i j : Fin 2), N i j = a * P i j + b * A i j`

### `PhyslibColdAtoms.Scattering.abs_corr_toReal_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_toReal_le {A : Fin 2 → Fin 2 → ENNReal}
  (hA : ∀ (i j : Fin 2), A i j ≠ ⊤) :
  |PhyslibQuantumMechanics.Bell.corr fun i j => (A i j).toReal| ≤ (∑ i, ∑ j, A i j).toReal
```

Hypotheses:

- `hA : ∀ (i j : Fin 2), A i j ≠ ⊤`

### `PhyslibColdAtoms.Scattering.trialCHSH`

**`S` from the mean counts of trials with several pairs.** The number of pairs in a trial has the distribution `ρ`, the detectors
register an atom of the first kind with the probability `e₁` and one of the second with `e₂`. The pair has the wave `Φ` when the
mirror pulses come. A coincidence is one atom of each kind with a total momentum closer than `w` to `P₀` and an offset below `η`.

```lean
def PhyslibColdAtoms.Scattering.trialCHSH (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (ρ : MeasureTheory.Measure ℕ) (e₁ e₂ : ENNReal)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η t T₁ T₂ : ℝ)
  (Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def trialCHSH (ρ : Measure ℕ) (e₁ e₂ : ℝ≥0∞) (P₀ : Space3) (w η t T₁ T₂ : ℝ) (Φ : Space3 → Space3 → ℂ) (p p' : Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => countCorr fun i j => meanCount ρ (momentumLaw (pairAfter (firstPulses M B P₀ p p' (t + T₁) φ₁)
      (secondPulses M B P₀ p p' (t + T₂) φ₂) p p' (Metric.ball (M.μ₁ • P₀) (M.μ₁ * w + η)) (Metric.ball (M.μ₂ • P₀) (M.μ₂ * w + η)) Φ))
    ((outcomeSet p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) i j).indicator fun _ => e₁ * e₂)) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.selected_subset`

The regions of the two atoms hold every selected pair.

```lean
theorem PhyslibColdAtoms.Scattering.selected_subset (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (w η : ℝ) :
  M.selected (Metric.ball P₀ w) (Metric.ball 0 η) ⊆
    Metric.ball (M.μ₁ • P₀) (M.μ₁ * w + η) ×ˢ Metric.ball (M.μ₂ • P₀) (M.μ₂ * w + η)
```

### `PhyslibColdAtoms.Scattering.apart_ball`

Two balls that are far enough apart.

```lean
theorem PhyslibColdAtoms.Scattering.apart_ball {p p' c : PhyslibColdAtoms.Scattering.Space3} {R : ℝ}
  (h : 2 * R ≤ ‖p' - p‖) : PhyslibColdAtoms.Scattering.Apart p p' (Metric.ball c R)
```

Hypotheses:

- `h : 2 * R ≤ ‖p' - p‖`

### `PhyslibColdAtoms.Scattering.toReal_outcome`

Outcomes of one pair: from the probabilities to the integrals over the total momentum and the offset.

```lean
theorem PhyslibColdAtoms.Scattering.toReal_outcome (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {U V : PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2) (Fin 2) ℂ}
  (mU : ∀ (i j : Fin 2), Measurable fun κ => U κ i j)
  (mV : ∀ (i j : Fin 2), Measurable fun κ => V κ i j)
  {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (mΦ : Measurable (Function.uncurry Φ)) (p p' : PhyslibColdAtoms.Scattering.Space3)
  {W O : Set PhyslibColdAtoms.Scattering.Space3} (hW : MeasurableSet W) (hO : MeasurableSet O)
  (i j : Fin 2)
  (fin :
    ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in
        M.selected W O,
        ENNReal.ofReal
          (PhyslibQuantumMechanics.Bell.outProb (U κ.1) (V κ.2)
            (PhyslibColdAtoms.Scattering.fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2))
              (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2)))
            i j) ≠
      ⊤) :
  MeasureTheory.IntegrableOn
      (fun y =>
        PhyslibQuantumMechanics.Bell.outProb (U (M.split y).1) (V (M.split y).2)
          (PhyslibColdAtoms.Scattering.fourPair (Φ (p + (M.split y).1) (-p + (M.split y).2))
            (Φ (p + (M.split y).1) (-p' + (M.split y).2))
            (Φ (p' + (M.split y).1) (-p + (M.split y).2))
            (Φ (p' + (M.split y).1) (-p' + (M.split y).2)))
          i j)
      (W ×ˢ O) MeasureTheory.volume ∧
    (∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in
          M.selected W O,
          ENNReal.ofReal
            (PhyslibQuantumMechanics.Bell.outProb (U κ.1) (V κ.2)
              (PhyslibColdAtoms.Scattering.fourPair (Φ (p + κ.1) (-p + κ.2))
                (Φ (p + κ.1) (-p' + κ.2)) (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2)))
              i j)).toReal =
      ∫ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in W ×ˢ O,
        PhyslibQuantumMechanics.Bell.outProb (U (M.split y).1) (V (M.split y).2)
          (PhyslibColdAtoms.Scattering.fourPair (Φ (p + (M.split y).1) (-p + (M.split y).2))
            (Φ (p + (M.split y).1) (-p' + (M.split y).2))
            (Φ (p' + (M.split y).1) (-p + (M.split y).2))
            (Φ (p' + (M.split y).1) (-p' + (M.split y).2)))
          i j
```

Hypotheses:

- `mU : ∀ (i j : Fin 2), Measurable fun κ => U κ i j`
- `mV : ∀ (i j : Fin 2), Measurable fun κ => V κ i j`
- `mΦ : Measurable (Function.uncurry Φ)`
- `hW : MeasurableSet W`
- `hO : MeasurableSet O`
- `fin : ∫⁻ (κ : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3) in M.selected W O, ENNReal.ofReal (PhyslibQuantumMechanics.Bell.outProb (U κ.1) (V κ.2) (PhyslibColdAtoms.Scattering.fourPair (Φ (p + κ.1) (-p + κ.2)) (Φ (p + κ.1) (-p' + κ.2)) (Φ (p' + κ.1) (-p + κ.2)) (Φ (p' + κ.1) (-p' + κ.2))) i j) ≠ ⊤`

### `PhyslibColdAtoms.Scattering.integral_four`

Sums of four integrals.

```lean
theorem PhyslibColdAtoms.Scattering.integral_four.{u_1} {α : Type u_1} [MeasurableSpace α]
  {ν : MeasureTheory.Measure α} {a b c d : α → ℝ} (ha : MeasureTheory.Integrable a ν)
  (hb : MeasureTheory.Integrable b ν) (hc : MeasureTheory.Integrable c ν)
  (hd : MeasureTheory.Integrable d ν) :
  ∫ (y : α), a y + b y + c y + d y ∂ν =
      ∫ (y : α), a y ∂ν + ∫ (y : α), b y ∂ν + ∫ (y : α), c y ∂ν + ∫ (y : α), d y ∂ν ∧
    ∫ (y : α), a y + d y - b y - c y ∂ν =
      ∫ (y : α), a y ∂ν + ∫ (y : α), d y ∂ν - ∫ (y : α), b y ∂ν - ∫ (y : α), c y ∂ν
```

Hypotheses:

- `ha : MeasureTheory.Integrable a ν`
- `hb : MeasureTheory.Integrable b ν`
- `hc : MeasureTheory.Integrable c ν`
- `hd : MeasureTheory.Integrable d ν`

### `PhyslibColdAtoms.Scattering.trialCHSH_ge`

**From one pair in each trial to several.** `r` is the ratio of accidental to true coincidences, `⟨n(n - 1)⟩/⟨n⟩` times the ratio of
the two chances. The efficiencies of the detectors drop out.

```lean
theorem PhyslibColdAtoms.Scattering.trialCHSH_ge {M : PhyslibColdAtoms.Scattering.TwoMasses}
  {B : PhyslibColdAtoms.Scattering.BraggBeams} {ρ : MeasureTheory.Measure ℕ}
  (hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0)
  (hm1 : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤)
  (ho : PhyslibColdAtoms.Scattering.meanOthers ρ ≠ ⊤) {e₁ e₂ : ENNReal} (h₁ : e₁ ≠ 0) (h₁' : e₁ ≠ ⊤)
  (h₂ : e₂ ≠ 0) (h₂' : e₂ ≠ ⊤) {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} {w η : ℝ}
  (hq₁ : 2 * (M.μ₁ * w + η) ≤ ‖p' - p‖) (hq₂ : 2 * (M.μ₂ * w + η) ≤ ‖p' - p‖) {t T₁ T₂ : ℝ}
  {Ψ Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ)
  (h0 :
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
        ‖Φ y.1 y.2‖ₑ ^ 2 ≠
      0)
  (h1 :
    ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3),
        ‖Φ y.1 y.2‖ₑ ^ 2 ≠
      ⊤)
  (hs :
    PhyslibColdAtoms.Scattering.trueShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) ≠
      0)
  {r : ℝ}
  (hr :
    r =
      (PhyslibColdAtoms.Scattering.meanOthers ρ).toReal /
          (PhyslibColdAtoms.Scattering.meanPairs ρ).toReal *
        ((PhyslibColdAtoms.Scattering.accidentalShare Φ p p'
              (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal /
          (PhyslibColdAtoms.Scattering.trueShare Φ p p'
              (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal))
  (a₀ a₁ b₀ b₁ : ℝ) :
  (PhyslibColdAtoms.Scattering.windowCHSH M B (Metric.ball P₀ w) P₀ t T₁ T₂ Ψ p p' (Metric.ball 0 η)
          a₀ a₁ b₀ b₁ -
        4 * r) /
      (1 + r) ≤
    PhyslibColdAtoms.Scattering.trialCHSH M B ρ e₁ e₂ P₀ w η t T₁ T₂ Φ p p' a₀ a₁ b₀ b₁
```

Hypotheses:

- `hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0`
- `hm1 : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤`
- `ho : PhyslibColdAtoms.Scattering.meanOthers ρ ≠ ⊤`
- `h₁ : e₁ ≠ 0`
- `h₁' : e₁ ≠ ⊤`
- `h₂ : e₂ ≠ 0`
- `h₂' : e₂ ≠ ⊤`
- `hq₁ : 2 * (M.μ₁ * w + η) ≤ ‖p' - p‖`
- `hq₂ : 2 * (M.μ₂ * w + η) ≤ ‖p' - p‖`
- `hΦ : PhyslibColdAtoms.Scattering.IsWaveOfPair M t Ψ Φ`
- `h0 : ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), ‖Φ y.1 y.2‖ₑ ^ 2 ≠ 0`
- `h1 : ∫⁻ (y : PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3), ‖Φ y.1 y.2‖ₑ ^ 2 ≠ ⊤`
- `hs : PhyslibColdAtoms.Scattering.trueShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η)) ≠ 0`
- `hr : r = (PhyslibColdAtoms.Scattering.meanOthers ρ).toReal / (PhyslibColdAtoms.Scattering.meanPairs ρ).toReal * ((PhyslibColdAtoms.Scattering.accidentalShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal / (PhyslibColdAtoms.Scattering.trueShare Φ p p' (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))).toReal)`
