# `S` of whole trials from the counts of one pair

Module `PhyslibColdAtoms.Scattering.TrialMeans`, source [`PhyslibColdAtoms/Scattering/TrialMeans.lean`](../../../PhyslibColdAtoms/Scattering/TrialMeans.lean).

## Overview

`S` from the coincidences of whole trials is close to `S` from the counts of the selected part of one pair, when few pairs are in a trial and the rest of the pair adds little to the counts. The lasers may differ from trial to trial,
and nothing is asked of the way in which the selected part depends on them: a mean over all trials is as close as we like to a mean over finitely many of them.

## Key results

* `exists_few_trials` : finitely many trials have nearly the same means.
* `trialS` : **`S` from the mean numbers of coincidences** in trials with several pairs.
* `trialS_gt` : **the accidental coincidences cost `S` at most `8r`**, where `r` is their number for each true one.

## Hypotheses

Those of `TrialLaw`.

### `PhyslibColdAtoms.Scattering.exists_few_trials`

**Finitely many trials have nearly the same means** as all of them.

```lean
theorem PhyslibColdAtoms.Scattering.exists_few_trials.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ν] {J : Type} [Fintype J]
  {q : J → Ω → ℝ} (hq : ∀ (j : J), MeasureTheory.Integrable (q j) ν) {ε : ℝ} (hε : 0 < ε) :
  ∃ ι x x ν' z,
    MeasureTheory.IsProbabilityMeasure ν' ∧
      (∀ (s : Set ι), MeasurableSet s) ∧
        ∀ (j : J), |∫ (i : ι), q j (z i) ∂ν' - ∫ (ω : Ω), q j ω ∂ν| < ε
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hq : ∀ (j : J), MeasureTheory.Integrable (q j) ν`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.trialS`

**`S` from the mean numbers of coincidences** in trials with several pairs. `μ φ₁ φ₂ ω` is the law of a pair for the laser phases `φ₁`, `φ₂` in the trials with the wander `ω`.

```lean
def PhyslibColdAtoms.Scattering.trialS.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2} [MeasurableSpace X]
  [MeasurableSpace Y] {Ω : Type u_3} [MeasurableSpace Ω] (ν : MeasureTheory.Measure Ω)
  (ρ : MeasureTheory.Measure ℕ) (e₁ e₂ : ENNReal) (μ : ℝ → ℝ → Ω → MeasureTheory.Measure (X × Y))
  (O : Fin 2 → Fin 2 → Set (X × Y)) (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def trialS {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (ρ : Measure ℕ) (e₁ e₂ : ℝ≥0∞) (μ : ℝ → ℝ → Ω → Measure (X × Y)) (O : Fin 2 → Fin 2 → Set (X × Y)) (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => countCorr fun i j => trialCount ν ρ e₁ e₂ (μ φ₁ φ₂) (O i j)) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.trialS_gt`

**The accidental coincidences and the rest of the pair cost `S` at most `8r`.** `c` are the counts of the whole pair, of size `Z`, `p` those of its selected part, and `α` bounds the chance that two atoms of
different pairs are counted.

```lean
theorem PhyslibColdAtoms.Scattering.trialS_gt.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [MeasurableSpace X]
  [MeasurableSpace Y] {Ω : Type} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure ν] {ρ : MeasureTheory.Measure ℕ}
  (hm0 : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0)
  (hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤) {g : ℝ} (g0 : 0 ≤ g)
  (ho :
    PhyslibColdAtoms.Scattering.meanOthers ρ ≤
      ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ)
  {e₁ e₂ : ENNReal} (h₁ : e₁ ≠ 0) (h₁' : e₁ ≠ ⊤) (h₂ : e₂ ≠ 0) (h₂' : e₂ ≠ ⊤)
  {μ : ℝ → ℝ → Ω → MeasureTheory.Measure (X × Y)} {O : Fin 2 → Fin 2 → Set (X × Y)}
  (mO : ∀ (i j : Fin 2), MeasurableSet (O i j)) {a₀ a₁ b₀ b₁ : ℝ}
  {c p : ℝ → ℝ → Ω → Fin 2 → Fin 2 → ℝ} {Z T r x S : ℝ} (Z0 : 0 < Z) (hT : 0 < T) (x0 : 0 < x)
  (pμ : ∀ (φ₁ φ₂ : ℝ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (μ φ₁ φ₂ ω))
  (hμ :
    ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), (μ φ₁ φ₂ ω) (O i j) = ENNReal.ofReal (c φ₁ φ₂ ω i j / Z))
  (c0 : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), 0 ≤ c φ₁ φ₂ ω i j)
  (cZ : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), c φ₁ φ₂ ω i j ≤ Z)
  (meas :
    ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => c φ₁ φ₂ ω i j) ν)
  (near :
    ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, ∀ (ω : Ω) (i j : Fin 2), |c φ₁ φ₂ ω i j - p φ₁ φ₂ ω i j| ≤ x)
  (tot :
    ∀ φ₁ ∈ {a₀, a₁},
      ∀ φ₂ ∈ {b₀, b₁}, ∀ (ω : Ω), T ≤ p φ₁ φ₂ ω 0 0 + p φ₁ φ₂ ω 0 1 + p φ₁ φ₂ ω 1 0 + p φ₁ φ₂ ω 1 1)
  (one :
    ∀ {ι : Type} [inst : MeasurableSpace ι] (ν' : MeasureTheory.Measure ι)
      [MeasureTheory.IsProbabilityMeasure ν'] (z : ι → Ω),
      (∀ (s : Set ι), MeasurableSet s) →
        S <
          PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (k : ι), p φ₁ φ₂ (z k) i j ∂ν')
            a₀ a₁ b₀ b₁)
  {α : ℝ} (α0 : 0 ≤ α)
  (acc :
    ∀ φ₁ ∈ {a₀, a₁},
      ∀ φ₂ ∈ {b₀, b₁},
        ∀ (ω : Ω), ∑ i, ∑ j, ((μ φ₁ φ₂ ω).fst.prod (μ φ₁ φ₂ ω).snd) (O i j) ≤ ENNReal.ofReal α)
  (hr : 8 * x + g * Z * α ≤ r * T) :
  S - 8 * r < PhyslibColdAtoms.Scattering.trialS ν ρ e₁ e₂ μ O a₀ a₁ b₀ b₁
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hm0 : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0`
- `hm : PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤`
- `g0 : 0 ≤ g`
- `ho : PhyslibColdAtoms.Scattering.meanOthers ρ ≤ ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ`
- `h₁ : e₁ ≠ 0`
- `h₁' : e₁ ≠ ⊤`
- `h₂ : e₂ ≠ 0`
- `h₂' : e₂ ≠ ⊤`
- `mO : ∀ (i j : Fin 2), MeasurableSet (O i j)`
- `Z0 : 0 < Z`
- `hT : 0 < T`
- `x0 : 0 < x`
- `pμ : ∀ (φ₁ φ₂ : ℝ) (ω : Ω), MeasureTheory.IsProbabilityMeasure (μ φ₁ φ₂ ω)`
- `hμ : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), (μ φ₁ φ₂ ω) (O i j) = ENNReal.ofReal (c φ₁ φ₂ ω i j / Z)`
- `c0 : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), 0 ≤ c φ₁ φ₂ ω i j`
- `cZ : ∀ (φ₁ φ₂ : ℝ) (ω : Ω) (i j : Fin 2), c φ₁ φ₂ ω i j ≤ Z`
- `meas : ∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => c φ₁ φ₂ ω i j) ν`
- `near : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, ∀ (ω : Ω) (i j : Fin 2), |c φ₁ φ₂ ω i j - p φ₁ φ₂ ω i j| ≤ x`
- `tot : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, ∀ (ω : Ω), T ≤ p φ₁ φ₂ ω 0 0 + p φ₁ φ₂ ω 0 1 + p φ₁ φ₂ ω 1 0 + p φ₁ φ₂ ω 1 1`
- `one : ∀ {ι : Type} [inst : MeasurableSpace ι] (ν' : MeasureTheory.Measure ι) [MeasureTheory.IsProbabilityMeasure ν'] (z : ι → Ω), (∀ (s : Set ι), MeasurableSet s) → S < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => ∫ (k : ι), p φ₁ φ₂ (z k) i j ∂ν') a₀ a₁ b₀ b₁`
- `α0 : 0 ≤ α`
- `acc : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, ∀ (ω : Ω), ∑ i, ∑ j, ((μ φ₁ φ₂ ω).fst.prod (μ φ₁ φ₂ ω).snd) (O i j) ≤ ENNReal.ofReal α`
- `hr : 8 * x + g * Z * α ≤ r * T`
