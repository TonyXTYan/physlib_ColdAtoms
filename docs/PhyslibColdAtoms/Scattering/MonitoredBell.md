# Inspect the Bragg evidence after every incident pair

Module `PhyslibColdAtoms.Scattering.MonitoredBell`, source [`PhyslibColdAtoms/Scattering/MonitoredBell.lean`](../../../PhyslibColdAtoms/Scattering/MonitoredBell.lean).

## Overview

Keep the three outcomes at each station. A negative port contributes
a true bit, the other port or a miss contributes false. Under this map
the sequential product after n trials is exactly the original product
on the first n shots. A failure to cross by n therefore implies a miss
at the prespecified horizon.

## Key results

* `BellLaw.record_change` preserves the change in the win indicator.
* `BellLaw.monitored_eq` identifies the two products on every record.
* `BellLaw.monitored_false_alarm` allows local devices with memory.
* `BellLaw.iid_false_alarm` also covers the original correlation null.
* `BellLaw.monitored_miss` transfers an existing fixed-run power bound.

## Hypotheses

For the local memory model the settings have conditional probability
one quarter even given past records and hidden response tables. The
stake is fixed here. For the original correlation null or the power
transfer, the complete shots are independent with a common law. Every
incident pair counts, including rejections and double misses.

### `PhyslibColdAtoms.Scattering.BellLaw.bit`

True is a negative port. Both a miss and the positive port give false.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.bit : PhyslibQuantumMechanics.Bell.Click → Bool
```

Definition:

```lean
def bit : Click → Bool
  | some 1 => true
  | _ => false
```

### `PhyslibColdAtoms.Scattering.BellLaw.record`

Both settings and both binary outputs, with no coincidence cut.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.record (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibQuantumMechanics.CHSH.Record
```

Definition:

```lean
def record (s : Shot) : CHSH.Record :=
  ((s.1, s.2.1), bit s.2.2.1, bit s.2.2.2)
```

### `PhyslibColdAtoms.Scattering.BellLaw.record_change`

Replacing each local output by its bit preserves all 36 scores.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.record_change (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibQuantumMechanics.CHSH.change (PhyslibColdAtoms.Scattering.BellLaw.record s) =
    PhyslibColdAtoms.Scattering.BellLaw.change s
```

### `PhyslibColdAtoms.Scattering.BellLaw.run`

The experiment retains a full shot before producing its two bits.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.run :
  PhyslibQuantumMechanics.CHSH.Run
    (PhyslibQuantumMechanics.CHSH.past PhyslibColdAtoms.Scattering.BellLaw.Shot)
```

Definition:

```lean
def run : CHSH.Run (CHSH.past Shot) := CHSH.readStream (measurable_of_finite record)
```

### `PhyslibColdAtoms.Scattering.BellLaw.firstShots`

Truncating an infinite record to n incident pairs.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.firstShots (n : ℕ)
  (u : ℕ → PhyslibColdAtoms.Scattering.BellLaw.Shot) (i : Fin n) :
  PhyslibColdAtoms.Scattering.BellLaw.Shot
```

Definition:

```lean
def firstShots (n : ℕ) (u : ℕ → Shot) (i : Fin n) : Shot := u i
```

### `PhyslibColdAtoms.Scattering.BellLaw.firstShots_law`

The independent stream has exactly the original finite sample laws.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.firstShots_law (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (n : ℕ) :
  MeasureTheory.Measure.map (PhyslibColdAtoms.Scattering.BellLaw.firstShots n)
      (MeasureTheory.Measure.infinitePi fun x => Q.shot) =
    Q.trials n
```

### `PhyslibColdAtoms.Scattering.BellLaw.monitored`

Evidence using the same fixed stake at all inspection times.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.monitored {b : ℝ} (hb : b ∈ Set.Icc 0 1) :
  ℕ → (ℕ → PhyslibColdAtoms.Scattering.BellLaw.Shot) → ℝ
```

Definition:

```lean
def monitored (hb : b ∈ Set.Icc (0 : ℝ) 1) :=
  run.evidence (CHSH.constantStake _ b hb) CHSH.change
```

### `PhyslibColdAtoms.Scattering.BellLaw.monitored_eq`

The monitored and terminal products agree pointwise.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.monitored_eq {b : ℝ} (hb : b ∈ Set.Icc 0 1) (n : ℕ)
  (u : ℕ → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibColdAtoms.Scattering.BellLaw.monitored hb n u =
    PhyslibColdAtoms.Scattering.BellLaw.evidence b
      (PhyslibColdAtoms.Scattering.BellLaw.firstShots n u)
```

Hypotheses:

- `hb : b ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.monitored_false_alarm`

A 5% bound over all times under a local model with memory. Every
earlier setting and click is in the observed past.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.monitored_false_alarm {b : ℝ}
  (μ : MeasureTheory.Measure (ℕ → PhyslibColdAtoms.Scattering.BellLaw.Shot))
  [MeasureTheory.IsProbabilityMeasure μ]
  (h : PhyslibColdAtoms.Scattering.BellLaw.run.Local μ (1 / 4)) (hb : b ∈ Set.Icc 0 1) :
  μ.real {u | ∃ n, 20 ≤ PhyslibColdAtoms.Scattering.BellLaw.monitored hb n u} ≤ 1 / 20
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `h : PhyslibColdAtoms.Scattering.BellLaw.run.Local μ (1 / 4)`
- `hb : b ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.iid_false_alarm`

The original local null bounds the four population correlations.
Independence of the complete records then suffices for monitoring, even
without a hidden-state model for the other details of the output tables.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.iid_false_alarm {b : ℝ}
  (L : PhyslibColdAtoms.Scattering.BellLaw) (h : L.IsLocal) (hb : b ∈ Set.Icc 0 1) :
  (MeasureTheory.Measure.infinitePi fun x => L.shot).real
      {u | ∃ n, 20 ≤ PhyslibColdAtoms.Scattering.BellLaw.monitored hb n u} ≤
    1 / 20
```

Hypotheses:

- `h : L.IsLocal`
- `hb : b ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.monitored_miss`

No crossing by n is contained in the fixed-sample miss event.
The existing miss probability therefore also bounds monitored failures.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.monitored_miss {b : ℝ} (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (hb : b ∈ Set.Icc 0 1) (n : ℕ) :
  (MeasureTheory.Measure.infinitePi fun x => Q.shot).real
      {u | ∀ i ≤ n, PhyslibColdAtoms.Scattering.BellLaw.monitored hb i u < 20} ≤
    (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)ᶜ
```

Hypotheses:

- `hb : b ∈ Set.Icc 0 1`
