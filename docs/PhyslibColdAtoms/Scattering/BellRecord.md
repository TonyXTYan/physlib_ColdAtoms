# One recorded pair in a four-setting Bell test

Module `PhyslibColdAtoms.Scattering.BellRecord`, source [`PhyslibColdAtoms/Scattering/BellRecord.lean`](../../../PhyslibColdAtoms/Scattering/BellRecord.lean).

## Overview

Each setting pair has probability one quarter. The two records each say
which port clicked or that neither did. A miss and a positive port score
+1. Only the negative port scores −1. A trial wins when the scores agree
at the first three setting pairs or disagree at the fourth.

Compare the win with the result of always returning two positive scores
on the same settings. Their difference vanishes whenever the scores
agree. This matters when almost all trials are double misses.

## Key results

* `BellLaw.local_chsh_le` bounds the expectation for local responses.
* `BellLaw.win_probability` expresses the win probability in terms of CHSH.
* `BellLaw.change_mean` gives the mean change from two positive scores.
* `BellLaw.change_sq_le` bounds its second moment using a uniform upper
  bound on the chance of at least one click.
* `BellLaw.ControlsErrors` asks for both errors to be at most 5% with
  the same fixed rejection event.
* `BellLaw.change_moments` gives a sharper identity using the fourth
  correlation alone.

## Hypotheses

The setting bits are uniform and independent. The local bound assumes
a common distribution of hidden variables independent of both settings,
and a factorisation of the conditional mean product into local responses.
No trials are discarded. Repeated records use the independent product
of one fixed law.

### `PhyslibColdAtoms.Scattering.BellLaw`

Nine probabilities for each of the four setting pairs.
The two Boolean indices select the first (`false`) or second (`true`) pulse.

```lean
structure PhyslibColdAtoms.Scattering.BellLaw : Type
```

Definition:

```lean
structure BellLaw where
  /-- Conditional probabilities of the two records given the settings. -/
  cell : Bool → Bool → Click → Click → ℝ
  /-- Every recorded probability is nonnegative. -/
  nonneg : ∀ a b i j, 0 ≤ cell a b i j
  /-- Conditional normalisation includes both single misses and the double miss. -/
  total : ∀ a b, ∑ i, ∑ j, cell a b i j = 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.Shot`

Alice's setting, Bob's setting, Alice's record and Bob's record.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.Shot : Type
```

Definition:

```lean
def Shot := Bool × Bool × Click × Click
```

### `PhyslibColdAtoms.Scattering.BellLaw.Shot.mk`

Form a record from the two settings and the two detector outputs.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.Shot.mk (a b : Bool)
  (i j : PhyslibQuantumMechanics.Bell.Click) : PhyslibColdAtoms.Scattering.BellLaw.Shot
```

Definition:

```lean
def Shot.mk (a b : Bool) (i j : Click) : Shot := (a, b, i, j)
```

### `PhyslibColdAtoms.Scattering.BellLaw.instFintypeShot`

There are four settings and nine outcome pairs.

```lean
instance PhyslibColdAtoms.Scattering.BellLaw.instFintypeShot :
  Fintype PhyslibColdAtoms.Scattering.BellLaw.Shot
```

Definition:

```lean
instance : Fintype Shot := inferInstanceAs (Fintype (Bool × Bool × Click × Click))
```

### `PhyslibColdAtoms.Scattering.BellLaw.instMeasurableSpaceShot`

Every event on the finite record space is measurable.

```lean
instance PhyslibColdAtoms.Scattering.BellLaw.instMeasurableSpaceShot :
  MeasurableSpace PhyslibColdAtoms.Scattering.BellLaw.Shot
```

Definition:

```lean
instance : MeasurableSpace Shot := ⊤
```

### `PhyslibColdAtoms.Scattering.BellLaw.instMeasurableSingletonClassShot`

In particular, observing any single record is measurable.

```lean
instance PhyslibColdAtoms.Scattering.BellLaw.instMeasurableSingletonClassShot :
  MeasurableSingletonClass PhyslibColdAtoms.Scattering.BellLaw.Shot
```

### `PhyslibColdAtoms.Scattering.BellLaw.target`

Target product of the local scores. Only the fourth setting pair needs −1.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.target (a b : Bool) : ℝ
```

Definition:

```lean
def target (a b : Bool) : ℝ := if a && b then -1 else 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.win`

One on a win and zero otherwise, with every miss scoring +1.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.win (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℝ
```

Definition:

```lean
def win (s : Shot) : ℝ :=
  if value 1 s.2.2.1 * value 1 s.2.2.2 = target s.1 s.2.1 then 1 else 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.change`

Change in the win indicator relative to always recording two misses.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.change (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℝ
```

Definition:

```lean
def change (s : Shot) : ℝ := win s - if s.1 && s.2.1 then 0 else 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.win_mem`

Every win indicator belongs to the unit interval.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.win_mem (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibColdAtoms.Scattering.BellLaw.win s ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.change_values`

The change is zero or one of the two signs.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.change_values (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibColdAtoms.Scattering.BellLaw.change s = -1 ∨
    PhyslibColdAtoms.Scattering.BellLaw.change s = 0 ∨
      PhyslibColdAtoms.Scattering.BellLaw.change s = 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.chsh`

The signed CHSH combination of the four recorded correlations.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.chsh (Q : PhyslibColdAtoms.Scattering.BellLaw) : ℝ
```

Definition:

```lean
def chsh : ℝ :=
  clickProduct (Q.cell false false) + clickProduct (Q.cell false true) +
    clickProduct (Q.cell true false) - clickProduct (Q.cell true true)
```

### `PhyslibColdAtoms.Scattering.BellLaw.IsLocal`

The local null hypothesis. A common hidden variable has the same law
at all four settings. Each response in [−1,1] depends only on the local
setting and that variable. The mean product factors conditionally.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.IsLocal (Q : PhyslibColdAtoms.Scattering.BellLaw) : Prop
```

Definition:

```lean
def IsLocal (Q : BellLaw) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (A B : Bool → Ω → ℝ),
    (∀ a, AEStronglyMeasurable (A a) μ) ∧ (∀ b, AEStronglyMeasurable (B b) μ) ∧
    (∀ a ω, |A a ω| ≤ 1) ∧ (∀ b ω, |B b ω| ≤ 1) ∧
    ∀ a b, clickProduct (Q.cell a b) = ∫ ω, A a ω * B b ω ∂μ
```

### `PhyslibColdAtoms.Scattering.BellLaw.local_chsh_le`

Independence of the settings from the local hidden variable gives CHSH at most two.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.local_chsh_le (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (h : Q.IsLocal) : Q.chsh ≤ 2
```

Hypotheses:

- `h : Q.IsLocal`

### `PhyslibColdAtoms.Scattering.BellLaw.silent`

The source in which every pair is rejected.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.silent : PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def silent : BellLaw where
  cell _ _ i j := if i = none ∧ j = none then 1 else 0
  nonneg _ _ _ _ := by split <;> norm_num
  total _ _ := by simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num
```

### `PhyslibColdAtoms.Scattering.BellLaw.silent_local`

With two certain misses the deterministic local model attains the null boundary.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.silent_local :
  PhyslibColdAtoms.Scattering.BellLaw.silent.IsLocal ∧
    PhyslibColdAtoms.Scattering.BellLaw.silent.chsh = 2
```

### `PhyslibColdAtoms.Scattering.BellLaw.shot`

The probability measure of a single record, with independent fair setting bits.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.shot (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  MeasureTheory.Measure PhyslibColdAtoms.Scattering.BellLaw.Shot
```

Definition:

```lean
def shot : Measure Shot :=
  (PMF.ofFintype (fun s => ENNReal.ofReal (Q.mass s)) Q.mass_sum).toMeasure
```

### `PhyslibColdAtoms.Scattering.BellLaw.instIsProbabilityMeasureShotShot`

Sampling produces a normalised probability law.

```lean
instance PhyslibColdAtoms.Scattering.BellLaw.instIsProbabilityMeasureShotShot
  (Q : PhyslibColdAtoms.Scattering.BellLaw) : MeasureTheory.IsProbabilityMeasure Q.shot
```

### `PhyslibColdAtoms.Scattering.BellLaw.shot_singleton`

The full record probability is a quarter of the probability conditional on its settings.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.shot_singleton (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  Q.shot.real {s} = Q.cell s.1 s.2.1 s.2.2.1 s.2.2.2 / 4
```

### `PhyslibColdAtoms.Scattering.BellLaw.setting_mass`

Each setting pair occurs with probability one quarter after summing over all records.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.setting_mass (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (a b : Bool) : ∑ i, ∑ j, Q.shot.real {PhyslibColdAtoms.Scattering.BellLaw.Shot.mk a b i j} = 1 / 4
```

### `PhyslibColdAtoms.Scattering.BellLaw.trials`

A fixed number of independent records from the same source and detector law.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.trials (Q : PhyslibColdAtoms.Scattering.BellLaw) (n : ℕ) :
  MeasureTheory.Measure (Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)
```

Definition:

```lean
def trials (n : ℕ) : Measure (Fin n → Shot) := Measure.pi fun _ => Q.shot
```

### `PhyslibColdAtoms.Scattering.BellLaw.ControlsErrors`

False alarm under the local law L and miss under the alternative Q
each have probability at most 5%, with the same rejection region R.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.ControlsErrors (L Q : PhyslibColdAtoms.Scattering.BellLaw)
  {n : ℕ} (R : Set (Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)) : Prop
```

Definition:

```lean
def ControlsErrors (L Q : BellLaw) {n : ℕ} (R : Set (Fin n → Shot)) : Prop :=
  (L.trials n).real R ≤ 1/20 ∧ (Q.trials n).real Rᶜ ≤ 1/20
```

### `PhyslibColdAtoms.Scattering.BellLaw.instIsProbabilityMeasureForallFinShotTrials`

The product measure also has total probability one.

```lean
instance PhyslibColdAtoms.Scattering.BellLaw.instIsProbabilityMeasureForallFinShotTrials
  (Q : PhyslibColdAtoms.Scattering.BellLaw) (n : ℕ) :
  MeasureTheory.IsProbabilityMeasure (Q.trials n)
```

### `PhyslibColdAtoms.Scattering.BellLaw.mean`

Average over the four settings and all nine cells, including missed detections.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.mean (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (f : PhyslibColdAtoms.Scattering.BellLaw.Shot → ℝ) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), f s ∂Q.shot =
    (∑ a, ∑ b, ∑ i, ∑ j, Q.cell a b i j * f (a, b, i, j)) / 4
```

### `PhyslibColdAtoms.Scattering.BellLaw.win_mean`

For fair setting choices the win probability is one half plus one eighth of CHSH.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.win_mean (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      PhyslibColdAtoms.Scattering.BellLaw.win s ∂Q.shot =
    1 / 2 + Q.chsh / 8
```

### `PhyslibColdAtoms.Scattering.BellLaw.win_probability`

Probability of the event that a recorded trial wins the CHSH game.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.win_probability (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.shot.real {s | PhyslibColdAtoms.Scattering.BellLaw.win s = 1} = 1 / 2 + Q.chsh / 8
```

### `PhyslibColdAtoms.Scattering.BellLaw.local_win_le`

A local source wins at most three quarters of the trials in expectation.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.local_win_le (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (h : Q.IsLocal) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      PhyslibColdAtoms.Scattering.BellLaw.win s ∂Q.shot ≤
    3 / 4
```

Hypotheses:

- `h : Q.IsLocal`

### `PhyslibColdAtoms.Scattering.BellLaw.change_mean`

Subtracting the win for two missed detections removes the local benchmark.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.change_mean (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot =
    (Q.chsh - 2) / 8
```

### `PhyslibColdAtoms.Scattering.BellLaw.change_sq_le`

If a double miss has probability at least `1 − f` at every setting pair,
the second moment of the change is at most `f`. The bound includes one-sided misses.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.change_sq_le (Q : PhyslibColdAtoms.Scattering.BellLaw) {f : ℝ}
  (hd : ∀ (a b : Bool), 1 - f ≤ Q.cell a b none none) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤
    f
```

Hypotheses:

- `hd : ∀ (a b : Bool), 1 - f ≤ Q.cell a b none none`

### `PhyslibColdAtoms.Scattering.BellLaw.change_moments`

Since X² + X vanishes except on wins at the fourth setting pair, its
expectation depends only on that setting's correlation.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.change_moments (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot +
      ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot =
    (1 - PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)) / 4
```
