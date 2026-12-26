# A Bell test with wave packets instead of sharp momenta

Module `PhyslibColdAtoms.Scattering.PacketBell`, source [`PhyslibColdAtoms/Scattering/PacketBell.lean`](../../../PhyslibColdAtoms/Scattering/PacketBell.lean).

## Overview

In `HaloPairs` each atom has one of two sharp momenta. Here every momentum has a spread. A Bragg
pulse moves an atom from `p` to `p + ħq` and leaves alone the offset `x` of its momentum from the
centre of the packet. So the two branches of the pair, "atom one in the first direction, atom two
opposite" and the same with the second direction, are two functions `u x` and `w x` of the offsets
`x` of both atoms. The detectors do not record `x`, so its values add up as probabilities. The
variable `x` can stand for anything else that nobody records: the total momentum, the time of the
collision, or the label of a mixed initial state.

## Key results

* `packetTable_splitter`, `packetCorr_splitter` : with ideal `π/2` pulses the correlation is
  `-𝒱 cos(φ_A + φ_B - α)`, where **the contrast is the overlap of the two branches**,
  `𝒱 = 2|⟨u, w⟩|/(⟨u, u⟩ + ⟨w, w⟩)`.
* `visibility_le_one`, `one_sub_le_visibility` : `1 - ∫|u - e^{iθ}w|²/(⟨u,u⟩ + ⟨w,w⟩) ≤ 𝒱 ≤ 1`.
* `packet_chsh`, `packet_violation_iff` : the CHSH value is `2√2 𝒱`, and there is a violation for
  some laser phases iff `𝒱 > 1/√2`.
* `visibility_ge_of_slices` : the same for a mixture, or for any number of total momenta together.
* `visibility_flight`, `visibility_echo`, `visibility_dephased_ge` : **a mirror pulse half way makes
  the time of flight drop out** for every packet, and what unequal times cost.
* `packetCorr_pulses` : the correlation for any pulses, also when they depend on the momentum;
  `abs_packetCorr_sub_le` : how far it can be from the ideal one; `abs_bias_pulse_le`,
  `norm_turn_pulse_sub_le` and `abs_packetCorr_detuned_le` : the bound for square Bragg pulses with
  a detuning `Δ` (Doppler shift) in terms of `Δ/Ω`.
* `corr_with_floor`, `violation_with_extra_pairs_iff`, `violation_with_loss_iff` : extra pairs and
  loss on top of the momentum spread.

## Hypotheses

A pulse couples each momentum of an atom only to one other momentum, and the momenta are read out
without error.

## A. One value of the offset

### `PhyslibColdAtoms.Scattering.pulseBias`

How much more often than not an atom from the first momentum leaves the pulse in it.

```lean
def PhyslibColdAtoms.Scattering.pulseBias (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ
```

Definition:

```lean
noncomputable def pulseBias (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Complex.normSq (U 0 0) - Complex.normSq (U 1 0)
```

### `PhyslibColdAtoms.Scattering.pulseTurn`

How the pulse turns the coherence of the two momenta into a difference of the outcomes.

```lean
def PhyslibColdAtoms.Scattering.pulseTurn (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ
```

Definition:

```lean
noncomputable def pulseTurn (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  conj (U 0 0) * U 0 1 - conj (U 1 0) * U 1 1
```

### `PhyslibColdAtoms.Scattering.outProb_selectedPair`

```lean
theorem PhyslibColdAtoms.Scattering.outProb_selectedPair (U V : Matrix (Fin 2) (Fin 2) ℂ) (u w : ℂ)
  (i j : Fin 2) :
  PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.selectedPair u w) i j =
    Complex.normSq (U i 0 * V j 0 * u + U i 1 * V j 1 * w)
```

### `PhyslibColdAtoms.Scattering.normSq_two`

```lean
theorem PhyslibColdAtoms.Scattering.normSq_two (a b : ℂ) :
  Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * ((starRingEnd ℂ) a * b).re
```

### `PhyslibColdAtoms.Scattering.column_facts`

```lean
theorem PhyslibColdAtoms.Scattering.column_facts {U : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
  Complex.normSq (U 0 0) + Complex.normSq (U 1 0) = 1 ∧
    Complex.normSq (U 0 1) + Complex.normSq (U 1 1) = 1 ∧
      Complex.normSq (U 0 0) + Complex.normSq (U 0 1) = 1 ∧
        (starRingEnd ℂ) (U 0 0) * U 0 1 + (starRingEnd ℂ) (U 1 0) * U 1 1 = 0
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.sum_outProb`

The outcomes of one offset add up to its weight.

```lean
theorem PhyslibColdAtoms.Scattering.sum_outProb {U V : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u w : ℂ) :
  ∑ i,
      ∑ j,
        PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.selectedPair u w) i
          j =
    Complex.normSq u + Complex.normSq w
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.corr_outProb`

The correlation of one offset, times its weight.

```lean
theorem PhyslibColdAtoms.Scattering.corr_outProb {U V : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u w : ℂ) :
  PhyslibQuantumMechanics.Bell.corr
      (PhyslibQuantumMechanics.Bell.outProb U V (PhyslibColdAtoms.Scattering.selectedPair u w)) =
    PhyslibColdAtoms.Scattering.pulseBias U * PhyslibColdAtoms.Scattering.pulseBias V *
        (Complex.normSq u + Complex.normSq w) +
      2 *
        (PhyslibColdAtoms.Scattering.pulseTurn U * PhyslibColdAtoms.Scattering.pulseTurn V *
            ((starRingEnd ℂ) u * w)).re
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.normSq_turn_add`

`|turn|² + bias² = 1`: what a pulse does not turn into a difference it leaves as a bias.

```lean
theorem PhyslibColdAtoms.Scattering.normSq_turn_add {U : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
  Complex.normSq (PhyslibColdAtoms.Scattering.pulseTurn U) +
      PhyslibColdAtoms.Scattering.pulseBias U ^ 2 =
    1
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.abs_bias_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_bias_le {U : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : |PhyslibColdAtoms.Scattering.pulseBias U| ≤ 1
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.norm_turn_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_turn_le {U : Matrix (Fin 2) (Fin 2) ℂ}
  (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : ‖PhyslibColdAtoms.Scattering.pulseTurn U‖ ≤ 1
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ`

### `PhyslibColdAtoms.Scattering.conj_ph'`

```lean
theorem PhyslibColdAtoms.Scattering.conj_ph' (φ : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.Bragg.ph φ) = PhyslibQuantumMechanics.Bragg.ph (-φ)
```

### `PhyslibColdAtoms.Scattering.bias_splitter`

An ideal `π/2` pulse has no bias.

```lean
theorem PhyslibColdAtoms.Scattering.bias_splitter (φ : ℝ) :
  PhyslibColdAtoms.Scattering.pulseBias (PhyslibQuantumMechanics.Bragg.splitter φ) = 0
```

### `PhyslibColdAtoms.Scattering.turn_splitter`

An ideal `π/2` pulse turns the whole coherence into a difference of the outcomes.

```lean
theorem PhyslibColdAtoms.Scattering.turn_splitter (φ : ℝ) :
  PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φ) =
    -(Complex.I * PhyslibQuantumMechanics.Bragg.ph (-φ))
```

### `PhyslibColdAtoms.Scattering.turn_splitter_mul`

```lean
theorem PhyslibColdAtoms.Scattering.turn_splitter_mul (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φA) *
      PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φB) =
    -PhyslibQuantumMechanics.Bragg.ph (-(φA + φB))
```

## B. All offsets together

### `PhyslibColdAtoms.Scattering.branchWeight`

The weight of the two branches, the probability to find a pair in the selected packets.

```lean
def PhyslibColdAtoms.Scattering.branchWeight.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) : ℝ
```

Definition:

```lean
noncomputable def branchWeight (ν : Measure X) (u w : X → ℂ) : ℝ :=
  ∫ x, (‖u x‖ ^ 2 + ‖w x‖ ^ 2) ∂ν
```

### `PhyslibColdAtoms.Scattering.branchOverlap`

The overlap `⟨u, w⟩` of the two branches.

```lean
def PhyslibColdAtoms.Scattering.branchOverlap.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) : ℂ
```

Definition:

```lean
noncomputable def branchOverlap (ν : Measure X) (u w : X → ℂ) : ℂ := ∫ x, conj (u x) * w x ∂ν
```

### `PhyslibColdAtoms.Scattering.visibility`

The contrast `𝒱 = 2|⟨u, w⟩|/(⟨u, u⟩ + ⟨w, w⟩)` of the two branches.

```lean
def PhyslibColdAtoms.Scattering.visibility.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) : ℝ
```

Definition:

```lean
noncomputable def visibility (ν : Measure X) (u w : X → ℂ) : ℝ :=
  2 * ‖branchOverlap ν u w‖ / branchWeight ν u w
```

### `PhyslibColdAtoms.Scattering.packetTable`

Probability of the outcome `(i, j)` among the pairs in the selected packets, with a pulse that
may act differently on each offset.

```lean
def PhyslibColdAtoms.Scattering.packetTable.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : X → ℂ) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def packetTable (ν : Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : X → ℂ)
    (i j : Fin 2) : ℝ :=
  (∫ x, outProb (U x) (V x) (selectedPair (u x) (w x)) i j ∂ν) / branchWeight ν u w
```

### `PhyslibColdAtoms.Scattering.packetCorr`

The correlation of the outcomes.

```lean
def PhyslibColdAtoms.Scattering.packetCorr.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : X → ℂ) : ℝ
```

Definition:

```lean
noncomputable def packetCorr (ν : Measure X) (U V : X → Matrix (Fin 2) (Fin 2) ℂ) (u w : X → ℂ) :
    ℝ := corr (packetTable ν U V u w)
```

### `PhyslibColdAtoms.Scattering.integrable_weight`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_weight.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) : MeasureTheory.Integrable (fun x => ‖u x‖ ^ 2 + ‖w x‖ ^ 2) ν
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.integrable_overlap`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_overlap.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) :
  MeasureTheory.Integrable (fun x => (starRingEnd ℂ) (u x) * w x) ν
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.branchWeight_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.branchWeight_nonneg.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) : 0 ≤ PhyslibColdAtoms.Scattering.branchWeight ν u w
```

### `PhyslibColdAtoms.Scattering.integrable_outProb`

```lean
theorem PhyslibColdAtoms.Scattering.integrable_outProb.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {U V : X → Matrix (Fin 2) (Fin 2) ℂ}
  (hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν)
  (mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν) (i j : Fin 2) :
  MeasureTheory.Integrable
    (fun x =>
      PhyslibQuantumMechanics.Bell.outProb (U x) (V x)
        (PhyslibColdAtoms.Scattering.selectedPair (u x) (w x)) i j)
    ν
```

Hypotheses:

- `hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν`
- `mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.packetCorr_pulses`

**The correlation for any pulses**, which may depend on the momentum of the atoms.

```lean
theorem PhyslibColdAtoms.Scattering.packetCorr_pulses.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {U V : X → Matrix (Fin 2) (Fin 2) ℂ}
  (hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν)
  (mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν) :
  PhyslibColdAtoms.Scattering.packetCorr ν U V u w =
    (∫ (x : X),
        PhyslibColdAtoms.Scattering.pulseBias (U x) * PhyslibColdAtoms.Scattering.pulseBias (V x) *
            (‖u x‖ ^ 2 + ‖w x‖ ^ 2) +
          2 *
            (PhyslibColdAtoms.Scattering.pulseTurn (U x) *
                  PhyslibColdAtoms.Scattering.pulseTurn (V x) *
                ((starRingEnd ℂ) (u x) * w x)).re ∂ν) /
      PhyslibColdAtoms.Scattering.branchWeight ν u w
```

Hypotheses:

- `hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν`
- `mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.branchPhase`

The phase of the overlap.

```lean
def PhyslibColdAtoms.Scattering.branchPhase.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) : ℝ
```

Definition:

```lean
noncomputable def branchPhase (ν : Measure X) (u w : X → ℂ) : ℝ := (branchOverlap ν u w).arg
```

### `PhyslibColdAtoms.Scattering.branchOverlap_eq`

```lean
theorem PhyslibColdAtoms.Scattering.branchOverlap_eq.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) :
  PhyslibColdAtoms.Scattering.branchOverlap ν u w =
    ↑‖PhyslibColdAtoms.Scattering.branchOverlap ν u w‖ *
      PhyslibQuantumMechanics.Bragg.ph (PhyslibColdAtoms.Scattering.branchPhase ν u w)
```

### `PhyslibColdAtoms.Scattering.packetTable_splitter`

**The four outcomes with ideal pulses**: `(1 ∓ 𝒱 cos(φ_A + φ_B - α))/4`.

```lean
theorem PhyslibColdAtoms.Scattering.packetTable_splitter.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (φA φB : ℝ) (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.packetTable ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w i j =
    (1 -
        (if i = j then 1 else -1) *
          (PhyslibColdAtoms.Scattering.visibility ν u w *
            Real.cos (φA + φB - PhyslibColdAtoms.Scattering.branchPhase ν u w))) /
      4
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.packetCorr_splitter`

**The correlation with ideal pulses** is a fringe with the contrast `𝒱`.

```lean
theorem PhyslibColdAtoms.Scattering.packetCorr_splitter.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (φA φB : ℝ) :
  PhyslibColdAtoms.Scattering.packetCorr ν (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
      (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w =
    PhyslibColdAtoms.Scattering.visibility ν u w *
      -Real.cos (φA + φB - PhyslibColdAtoms.Scattering.branchPhase ν u w)
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

## C. The contrast

### `PhyslibColdAtoms.Scattering.visibility_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.visibility_nonneg.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) : 0 ≤ PhyslibColdAtoms.Scattering.visibility ν u w
```

### `PhyslibColdAtoms.Scattering.visibility_le_one`

The contrast is at most one.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_le_one.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) : PhyslibColdAtoms.Scattering.visibility ν u w ≤ 1
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.integral_normSq_sub`

```lean
theorem PhyslibColdAtoms.Scattering.integral_normSq_sub.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (θ : ℝ) :
  ∫ (x : X), ‖u x - PhyslibQuantumMechanics.Bragg.ph θ * w x‖ ^ 2 ∂ν =
    PhyslibColdAtoms.Scattering.branchWeight ν u w -
      2 * (PhyslibQuantumMechanics.Bragg.ph θ * PhyslibColdAtoms.Scattering.branchOverlap ν u w).re
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`

### `PhyslibColdAtoms.Scattering.one_sub_le_visibility`

**How little contrast a mismatch of the branches costs**: up to a phase `e^{iθ}`, which only
shifts the fringe, the loss is at most their squared distance over their weight.

```lean
theorem PhyslibColdAtoms.Scattering.one_sub_le_visibility.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (θ : ℝ) :
  1 -
      (∫ (x : X), ‖u x - PhyslibQuantumMechanics.Bragg.ph θ * w x‖ ^ 2 ∂ν) /
        PhyslibColdAtoms.Scattering.branchWeight ν u w ≤
    PhyslibColdAtoms.Scattering.visibility ν u w
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.visibility_eq_one_of_ae_eq`

Two equal branches have full contrast.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_eq_one_of_ae_eq.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν) (h : w =ᵐ[ν] u)
  (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) :
  PhyslibColdAtoms.Scattering.visibility ν u w = 1
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `h : w =ᵐ[ν] u`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.packet_chsh`

**The CHSH value with wave packets** is `2√2 𝒱`.

```lean
theorem PhyslibColdAtoms.Scattering.packet_chsh.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) :
  PhyslibQuantumMechanics.Bell.bellS
      (fun φA φB =>
        PhyslibColdAtoms.Scattering.packetCorr ν
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w)
      (PhyslibColdAtoms.Scattering.branchPhase ν u w)
      (PhyslibColdAtoms.Scattering.branchPhase ν u w + Real.pi / 2) (3 * Real.pi / 4)
      (5 * Real.pi / 4) =
    2 * √2 * PhyslibColdAtoms.Scattering.visibility ν u w
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.packet_violation_iff`

**Wave packets violate the CHSH inequality** for some laser phases iff `𝒱 > 1/√2`.

```lean
theorem PhyslibColdAtoms.Scattering.packet_violation_iff.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS
            (fun φA φB =>
              PhyslibColdAtoms.Scattering.packetCorr ν
                (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
                (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w)
            a₀ a₁ b₀ b₁|) ↔
    1 / √2 < PhyslibColdAtoms.Scattering.visibility ν u w
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.visibility_ge_of_slices`

**Mixtures and other labels.** If the branches differ by at most the fraction `ε` of their
weight for each value `l` of a label, then the contrast of all of them together is at least `1 - ε`.
The label can be the total momentum, or a random initial state.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_ge_of_slices.{u_1, u_2} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {Λ : Type u_2} [MeasurableSpace Λ] {ρ : MeasureTheory.Measure Λ}
  [MeasureTheory.SFinite ρ] [MeasureTheory.SFinite ν] {u w : Λ × X → ℂ}
  (hu : MeasureTheory.MemLp u 2 (ρ.prod ν)) (hw : MeasureTheory.MemLp w 2 (ρ.prod ν))
  (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (ρ.prod ν) u w) {ε : ℝ}
  (h :
    ∀ᵐ (l : Λ) ∂ρ,
      ∫ (x : X), ‖u (l, x) - w (l, x)‖ ^ 2 ∂ν ≤
        ε * PhyslibColdAtoms.Scattering.branchWeight ν (fun x => u (l, x)) fun x => w (l, x)) :
  1 - ε ≤ PhyslibColdAtoms.Scattering.visibility (ρ.prod ν) u w
```

Hypotheses:

- `[MeasureTheory.SFinite ρ]`
- `[MeasureTheory.SFinite ν]`
- `hu : MeasureTheory.MemLp u 2 (ρ.prod ν)`
- `hw : MeasureTheory.MemLp w 2 (ρ.prod ν)`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (ρ.prod ν) u w`
- `h : ∀ᵐ (l : Λ) ∂ρ, ∫ (x : X), ‖u (l, x) - w (l, x)‖ ^ 2 ∂ν ≤ ε * PhyslibColdAtoms.Scattering.branchWeight ν (fun x => u (l, x)) fun x => w (l, x)`

### Free flight between the collision and the pulses

### `PhyslibColdAtoms.Scattering.visibility_common_phase`

A phase that both branches share does not matter.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_common_phase.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) (θ θ' : X → ℝ) :
  (PhyslibColdAtoms.Scattering.visibility ν (fun x => PhyslibQuantumMechanics.Bragg.ph (θ x) * u x)
      fun x => PhyslibQuantumMechanics.Bragg.ph (θ' x) * w x) =
    PhyslibColdAtoms.Scattering.visibility ν u fun x =>
      PhyslibQuantumMechanics.Bragg.ph (θ' x - θ x) * w x
```

### `PhyslibColdAtoms.Scattering.visibility_flight`

**A mirror pulse in the middle removes the phase of the flight.** The atoms fly for the time
`T₁` with the frequencies `ω x` in the first branch and `ω' x` in the second, a mirror pulse
exchanges the momenta, and they fly for the time `T₂`. For every packet only the difference
`T₂ - T₁` is left.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_flight.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) (ω ω' : X → ℝ) (T₁ T₂ : ℝ) :
  (PhyslibColdAtoms.Scattering.visibility ν
      (fun x => PhyslibQuantumMechanics.Bragg.ph (-(ω x * T₁ + ω' x * T₂)) * u x) fun x =>
      PhyslibQuantumMechanics.Bragg.ph (-(ω' x * T₁ + ω x * T₂)) * w x) =
    PhyslibColdAtoms.Scattering.visibility ν u fun x =>
      PhyslibQuantumMechanics.Bragg.ph ((T₂ - T₁) * (ω' x - ω x)) * w x
```

### `PhyslibColdAtoms.Scattering.visibility_echo`

With equal times the flight costs no contrast at all.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_echo.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) (ω ω' : X → ℝ) (T : ℝ) :
  (PhyslibColdAtoms.Scattering.visibility ν
      (fun x => PhyslibQuantumMechanics.Bragg.ph (-(ω x * T + ω' x * T)) * u x) fun x =>
      PhyslibQuantumMechanics.Bragg.ph (-(ω' x * T + ω x * T)) * w x) =
    PhyslibColdAtoms.Scattering.visibility ν u w
```

### `PhyslibColdAtoms.Scattering.visibility_dephased_ge`

A phase between the branches of at most `η` costs at most the contrast `η`.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_dephased_ge.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) {θ : X → ℝ} (mθ : Measurable θ) {η : ℝ} (hη : 0 ≤ η)
  (hθ : ∀ (x : X), |θ x| ≤ η) :
  PhyslibColdAtoms.Scattering.visibility ν u w - η ≤
    PhyslibColdAtoms.Scattering.visibility ν u fun x => PhyslibQuantumMechanics.Bragg.ph (θ x) * w x
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `mθ : Measurable θ`
- `hη : 0 ≤ η`
- `hθ : ∀ (x : X), |θ x| ≤ η`

## D. Pulses that are not ideal

### `PhyslibColdAtoms.Scattering.abs_packetCorr_sub_le`

**The correlation moves by at most the error of the pulses.** Suppose that for every offset the
product of the biases is at most `ζ` and that the product of the turns differs from the ideal one by
at most `δ`. Then the correlation differs from the one with ideal pulses by at most `ζ + δ`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_packetCorr_sub_le.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} {U V : X → Matrix (Fin 2) (Fin 2) ℂ}
  (hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν)
  (mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν)
  (hu : MeasureTheory.MemLp u 2 ν) (hw : MeasureTheory.MemLp w 2 ν)
  (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) {φA φB ζ «δ» : ℝ}
  (hζ :
    ∀ (x : X),
      |PhyslibColdAtoms.Scattering.pulseBias (U x) * PhyslibColdAtoms.Scattering.pulseBias (V x)| ≤
        ζ)
  (hδ :
    ∀ (x : X),
      ‖PhyslibColdAtoms.Scattering.pulseTurn (U x) * PhyslibColdAtoms.Scattering.pulseTurn (V x) -
            PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φA) *
              PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φB)‖ ≤
        «δ») :
  |PhyslibColdAtoms.Scattering.packetCorr ν U V u w -
        PhyslibColdAtoms.Scattering.packetCorr ν
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w| ≤
    ζ + «δ»
```

Hypotheses:

- `hU : ∀ (x : X), U x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `hV : ∀ (x : X), V x ∈ Matrix.unitaryGroup (Fin 2) ℂ`
- `mU : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => U x i j) ν`
- `mV : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun x => V x i j) ν`
- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`
- `hζ : ∀ (x : X), |PhyslibColdAtoms.Scattering.pulseBias (U x) * PhyslibColdAtoms.Scattering.pulseBias (V x)| ≤ ζ`
- `hδ : ∀ (x : X), ‖PhyslibColdAtoms.Scattering.pulseTurn (U x) * PhyslibColdAtoms.Scattering.pulseTurn (V x) - PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φA) * PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φB)‖ ≤ «δ»`

### `PhyslibColdAtoms.Scattering.abs_bellS_sub_le`

`bellS` changes by at most four times the largest change of the correlation.

```lean
theorem PhyslibColdAtoms.Scattering.abs_bellS_sub_le {E E' : ℝ → ℝ → ℝ} {η : ℝ}
  (h : ∀ (a b : ℝ), |E a b - E' a b| ≤ η) (a₀ a₁ b₀ b₁ : ℝ) :
  |PhyslibQuantumMechanics.Bell.bellS E a₀ a₁ b₀ b₁ -
        PhyslibQuantumMechanics.Bell.bellS E' a₀ a₁ b₀ b₁| ≤
    4 * η
```

Hypotheses:

- `h : ∀ (a b : ℝ), |E a b - E' a b| ≤ η`

### `PhyslibColdAtoms.Scattering.rabiFreq_bounds`

`W - Ω ≤ Δ²/2Ω` for `W = √(Ω² + Δ²)`.

```lean
theorem PhyslibColdAtoms.Scattering.rabiFreq_bounds {Ω : ℝ} (hΩ : 0 < Ω) (Δ : ℝ) :
  Ω ≤ PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ ∧
    PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ ≤ Ω + Δ ^ 2 / (2 * Ω)
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.bias_pulse`

The bias of a square pulse.

```lean
theorem PhyslibColdAtoms.Scattering.bias_pulse {Ω : ℝ} (hΩ : 0 < Ω) (Δ φ t : ℝ) :
  PhyslibColdAtoms.Scattering.pulseBias (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t) =
    Real.cos (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t) +
      2 * (Δ / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) ^ 2 *
        Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t / 2) ^ 2
```

Hypotheses:

- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.turn_pulse`

The turn of a square pulse. The second term is a shift of the laser phase by the detuning.

```lean
theorem PhyslibColdAtoms.Scattering.turn_pulse (Ω Δ φ t : ℝ) :
  PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t) =
    PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φ) *
      (↑(Ω / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ *
            Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t)) +
        ↑(2 * (Ω / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) *
                (Δ / PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ) *
              Real.sin (PhyslibQuantumMechanics.Rabi.rabiFreq Ω Δ * t / 2) ^ 2) *
          Complex.I)
```

### `PhyslibColdAtoms.Scattering.abs_bias_pulse_le`

**A detuned `π/2` pulse has a small bias**, of second order in `Δ/Ω`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_bias_pulse_le {Ω t : ℝ} (hΩ : 0 < Ω) (ht : Ω * t = Real.pi / 2)
  (Δ φ : ℝ) :
  |PhyslibColdAtoms.Scattering.pulseBias (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t)| ≤
    3 * (Δ / Ω) ^ 2
```

Hypotheses:

- `hΩ : 0 < Ω`
- `ht : Ω * t = Real.pi / 2`

### `PhyslibColdAtoms.Scattering.norm_turn_pulse_sub_le`

**A detuned `π/2` pulse turns the coherence almost like the ideal one**: the difference is of
first order in `Δ/Ω`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_turn_pulse_sub_le {Ω t : ℝ} (hΩ : 0 < Ω) (ht : Ω * t = Real.pi / 2)
  (Δ φ : ℝ) :
  ‖PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ t) -
        PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φ)‖ ≤
    2 * |Δ / Ω| + 2 * (Δ / Ω) ^ 2
```

Hypotheses:

- `hΩ : 0 < Ω`
- `ht : Ω * t = Real.pi / 2`

### `PhyslibColdAtoms.Scattering.abs_packetCorr_detuned_le`

**The Doppler shift in a Bell test with wave packets.** Square `π/2` pulses with the Rabi
frequencies `ΩA`, `ΩB` act on atoms whose detunings `ΔA x`, `ΔB x` depend on the momentum, with
`|ΔA| ≤ rA ΩA` and `|ΔB| ≤ rB ΩB`. The correlation differs from the one with ideal pulses by at most
`2(rA + rB) + 2(rA² + rB²) + 9rA²rB²`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_packetCorr_detuned_le.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  {ΩA ΩB tA tB rA rB : ℝ} (hA : 0 < ΩA) (hB : 0 < ΩB) (hAt : ΩA * tA = Real.pi / 2)
  (hBt : ΩB * tB = Real.pi / 2) {ΔA ΔB : X → ℝ} (mA : Measurable ΔA) (mB : Measurable ΔB)
  (dA : ∀ (x : X), |ΔA x| ≤ rA * ΩA) (dB : ∀ (x : X), |ΔB x| ≤ rB * ΩB) (φA φB : ℝ) :
  |PhyslibColdAtoms.Scattering.packetCorr ν
          (fun x => PhyslibQuantumMechanics.Bragg.pulse ΩA (ΔA x) φA tA)
          (fun x => PhyslibQuantumMechanics.Bragg.pulse ΩB (ΔB x) φB tB) u w -
        PhyslibColdAtoms.Scattering.packetCorr ν
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w| ≤
    2 * (rA + rB) + 2 * (rA ^ 2 + rB ^ 2) + 9 * (rA ^ 2 * rB ^ 2)
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`
- `hA : 0 < ΩA`
- `hB : 0 < ΩB`
- `hAt : ΩA * tA = Real.pi / 2`
- `hBt : ΩB * tB = Real.pi / 2`
- `mA : Measurable ΔA`
- `mB : Measurable ΔB`
- `dA : ∀ (x : X), |ΔA x| ≤ rA * ΩA`
- `dB : ∀ (x : X), |ΔB x| ≤ rB * ΩB`

### `PhyslibColdAtoms.Scattering.doppler_detuning`

The detuning that a momentum offset `ħx` along the pulse causes: the kinetic energies of the two
coupled momenta differ by `ħ²q·x/m` more than for the centre of the packet.

```lean
theorem PhyslibColdAtoms.Scattering.doppler_detuning.{u_2} {F : Type u_2} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {ħ : ℝ} (m : ℝ) (p q x : F) :
  ħ ^ 2 * ‖p + q + x‖ ^ 2 / (2 * m) - ħ ^ 2 * ‖p + x‖ ^ 2 / (2 * m) -
      (ħ ^ 2 * ‖p + q‖ ^ 2 / (2 * m) - ħ ^ 2 * ‖p‖ ^ 2 / (2 * m)) =
    ħ ^ 2 * inner ℝ q x / m
```

## E. Extra pairs and loss

### `PhyslibColdAtoms.Scattering.corr_with_floor`

The normalised correlation of outcomes that come with a flat floor: with the weight `s` from one
pair, with the weight `f` for each of the four outcomes from atoms of different pairs.

```lean
theorem PhyslibColdAtoms.Scattering.corr_with_floor {P : Fin 2 → Fin 2 → ℝ} (hP : ∑ i, ∑ j, P i j = 1)
  (s f : ℝ) :
  (PhyslibQuantumMechanics.Bell.corr fun i j => s * P i j + f) / ∑ i, ∑ j, (s * P i j + f) =
    s / (s + 4 * f) * PhyslibQuantumMechanics.Bell.corr P
```

Hypotheses:

- `hP : ∑ i, ∑ j, P i j = 1`

### `PhyslibColdAtoms.Scattering.sum_packetTable`

The four outcomes add up to one.

```lean
theorem PhyslibColdAtoms.Scattering.sum_packetTable.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (φA φB : ℝ) :
  ∑ i,
      ∑ j,
        PhyslibColdAtoms.Scattering.packetTable ν
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
          (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w i j =
    1
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.violation_with_extra_pairs_iff`

**Extra pairs and momentum spread together.** A source with thermal pair numbers and `μ` pairs
per mode gives the weights `s = 2μ(1 + μ)` and `f = μ²` (`coincRate_equal_gain` in
`physlib_QuantumOptics`). The contrast is then `𝒱(1 + μ)/(1 + 3μ)`, and there is a violation iff
this exceeds `1/√2`.

```lean
theorem PhyslibColdAtoms.Scattering.violation_with_extra_pairs_iff.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w) {μ : ℝ}
  (hμ : 0 < μ) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS
            (fun φA φB =>
              (PhyslibQuantumMechanics.Bell.corr fun i j =>
                  2 * μ * (1 + μ) *
                      PhyslibColdAtoms.Scattering.packetTable ν
                        (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
                        (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w i j +
                    μ ^ 2) /
                ∑ i,
                  ∑ j,
                    (2 * μ * (1 + μ) *
                        PhyslibColdAtoms.Scattering.packetTable ν
                          (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
                          (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w i j +
                      μ ^ 2))
            a₀ a₁ b₀ b₁|) ↔
    1 / √2 < PhyslibColdAtoms.Scattering.visibility ν u w * ((1 + μ) / (1 + 3 * μ))
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`
- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.violation_with_loss_iff`

**Loss and momentum spread together, with every trial kept.** Each atom is detected with the
probability `η` and a missing atom counts as `c = ±1`. There is a violation for some laser phases
iff `η > 2/(1 + √2 𝒱)`.

```lean
theorem PhyslibColdAtoms.Scattering.violation_with_loss_iff.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  {η c : ℝ} (hη : 0 < η) (hc : c ^ 2 = 1) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS
            (fun φA φB =>
              PhyslibQuantumMechanics.Bell.trialCorr η η c
                (PhyslibColdAtoms.Scattering.packetTable ν
                  (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
                  (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) u w))
            a₀ a₁ b₀ b₁|) ↔
    2 / (1 + √2 * PhyslibColdAtoms.Scattering.visibility ν u w) < η
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`
- `hη : 0 < η`
- `hc : c ^ 2 = 1`
