# How many atoms a gentle pulse sends to the wrong rungs

Module `PhyslibColdAtoms.Scattering.StrayAtoms`, source [`PhyslibColdAtoms/Scattering/StrayAtoms.lean`](../../../PhyslibColdAtoms/Scattering/StrayAtoms.lean).

## Overview

A step to a wrong rung is detuned by the energy that the atom would gain, so its push turns fast, and a slow pulse does little there. An integration by parts makes this a bound: the amplitude
that goes astray falls like one over the detuning.

## Key results

* `norm_integral_fast_le` : a push that turns fast does little.
* `Gentle` : a pulse with a bounded strength and a bounded slope. It may start and end with a jump.
* `norm_stray_le` : **the stray amplitude is at most `B(m + d(m'/2 + m²B/4))/ν`** for a pulse of the duration `d`, the largest strength `m` and the largest slope `m'`, a beam with the largest
  relative strength `B`, and a wrong step that is detuned by `ν`.
* `stray_eq_zero` : one pulse reaches only the rungs `-1` and `2`.

## Hypotheses

The strength of the pulse has a bounded derivative between its two ends.

## A. A fast phase

### `PhyslibColdAtoms.Scattering.norm_integral_fast_le`

**A push that turns fast does little.** The push is `p e^{iνr} w` with a slow strength `p` and a slow amplitude `w`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_integral_fast_le {p p' : ℝ → ℝ} {w w' : ℝ → ℂ} {ν m m' D α β : ℝ}
  (hν : 0 < |ν|) (hαβ : α ≤ β) (dp : ∀ (r : ℝ), HasDerivAt p (p' r) r) (cw : Continuous w)
  (dw : ∀ r ∈ Set.Ico α β, HasDerivWithinAt w (w' r) (Set.Ici r) r)
  (hp : ∀ r ∈ Set.Icc α β, |p r| ≤ m) (hp' : ∀ r ∈ Set.Icc α β, |p' r| ≤ m')
  (hw : ∀ r ∈ Set.Icc α β, ‖w r‖ ≤ 1) (hw' : ∀ r ∈ Set.Ico α β, ‖w' r‖ ≤ D) :
  ‖∫ (r : ℝ) in α..β, ↑(p r) * (PhyslibQuantumMechanics.Bragg.ph (r * ν) * w r)‖ ≤
    (2 * m + (β - α) * (m' + m * D)) / |ν|
```

Hypotheses:

- `hν : 0 < |ν|`
- `hαβ : α ≤ β`
- `dp : ∀ (r : ℝ), HasDerivAt p (p' r) r`
- `cw : Continuous w`
- `dw : ∀ r ∈ Set.Ico α β, HasDerivWithinAt w (w' r) (Set.Ici r) r`
- `hp : ∀ r ∈ Set.Icc α β, |p r| ≤ m`
- `hp' : ∀ r ∈ Set.Icc α β, |p' r| ≤ m'`
- `hw : ∀ r ∈ Set.Icc α β, ‖w r‖ ≤ 1`
- `hw' : ∀ r ∈ Set.Ico α β, ‖w' r‖ ≤ D`

### `PhyslibColdAtoms.Scattering.integral_congr_between`

```lean
theorem PhyslibColdAtoms.Scattering.integral_congr_between {f f' : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y)
  (h : ∀ r ∈ Set.Ioo x y, f r = f' r) : ∫ (r : ℝ) in x..y, f r = ∫ (r : ℝ) in x..y, f' r
```

Hypotheses:

- `hxy : x ≤ y`
- `h : ∀ r ∈ Set.Ioo x y, f r = f' r`

## B. Gentle pulses

### `PhyslibColdAtoms.Scattering.Gentle`

**A gentle pulse**: its Rabi frequency is at most `m`, and changes at most at the rate `m'`.

```lean
structure PhyslibColdAtoms.Scattering.Gentle (P : PhyslibQuantumMechanics.Bragg.PulseShape) (m m' : ℝ) : Prop
```

Definition:

```lean
structure Gentle (P : PulseShape) (m m' : ℝ) : Prop where
  deriv : ∃ p' : ℝ → ℝ, (∀ t, HasDerivAt P.strength (p' t) t) ∧ ∀ t ∈ Icc 0 P.duration, |p' t| ≤ m'
  le : ∀ t ∈ Icc 0 P.duration, P.strength t ≤ m
```

### `PhyslibColdAtoms.Scattering.spill`

The bound for the amplitude of the atoms that a gentle pulse sends astray. `B` is the largest strength of the beam, and `ν` the smallest detuning of a wrong step.

```lean
def PhyslibColdAtoms.Scattering.spill (P : PhyslibQuantumMechanics.Bragg.PulseShape) (B ν m m' : ℝ) : ℝ
```

Definition:

```lean
noncomputable def spill (P : PulseShape) (B ν m m' : ℝ) : ℝ := B * (m + P.duration * (m' / 2 + m ^ 2 * B / 4)) / ν
```

### `PhyslibColdAtoms.Scattering.stray_eq_zero`

No atom goes further than one step beyond the two states, as long as the lasers are quiet.

```lean
theorem PhyslibColdAtoms.Scattering.stray_eq_zero.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S} {q : ρ} (h2 : rung q ≠ 2) (h1 : rung q ≠ -1)
  (h01 : rung q ≠ 0 ∧ rung q ≠ 1) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2)
  (s : ℝ) (κ : S) :
  (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).stray u σ₀ σ₁ W q b s κ = 0
```

Hypotheses:

- `h2 : rung q ≠ 2`
- `h1 : rung q ≠ -1`
- `h01 : rung q ≠ 0 ∧ rung q ≠ 1`

### `PhyslibColdAtoms.Scattering.norm_stray_le`

**A gentle pulse sends few atoms astray.** `ν` is the detuning of the first wrong step, for this momentum.

```lean
theorem PhyslibColdAtoms.Scattering.norm_stray_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ρ : Type u_2} {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S} {m m' : ℝ}
  (hP : PhyslibColdAtoms.Scattering.Gentle P m m') (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i))
  (cg : Continuous g) (g0 : ∀ (v : S), 0 ≤ g v) {B : ℝ} (hB : ∀ (v : S), g v ≤ B)
  (cu : Continuous u) {σ₀ σ₁ : ℝ} (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁) {ν : ℝ} (hν : 0 < ν)
  {q : ρ} {κ : S}
  (gap :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.hop φ (PhyslibColdAtoms.Scattering.rungs rung (Sum.inr q))
            (PhyslibColdAtoms.Scattering.rungs rung (Sum.inl a)) ≠
          0 →
        ν ≤ |energy (Sum.inr q) κ - energy (Sum.inl a) κ|)
  (b : Fin 2) {s : ℝ} (hs : s ∈ Set.Icc σ₀ σ₁) :
  ‖(PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).stray u σ₀ σ₁
        (PhyslibColdAtoms.Scattering.beamMatrix (fun a => energy (Sum.inl a)) P s₀ g0 φ u) q b s
        κ‖ ≤
    PhyslibColdAtoms.Scattering.spill P B ν m m'
```

Hypotheses:

- `[BorelSpace S]`
- `hP : PhyslibColdAtoms.Scattering.Gentle P m m'`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i)`
- `cg : Continuous g`
- `g0 : ∀ (v : S), 0 ≤ g v`
- `hB : ∀ (v : S), g v ≤ B`
- `cu : Continuous u`
- `h0 : σ₀ ≤ s₀`
- `h1 : s₀ + P.duration ≤ σ₁`
- `hν : 0 < ν`
- `gap : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.hop φ (PhyslibColdAtoms.Scattering.rungs rung (Sum.inr q)) (PhyslibColdAtoms.Scattering.rungs rung (Sum.inl a)) ≠ 0 → ν ≤ |energy (Sum.inr q) κ - energy (Sum.inl a) κ|`
- `hs : s ∈ Set.Icc σ₀ σ₁`
