# Beams of light that are good enough exist

Module `PhyslibColdAtoms.Scattering.LightBeamsExist`, source [`PhyslibColdAtoms/Scattering/LightBeamsExist.lean`](../../../PhyslibColdAtoms/Scattering/LightBeamsExist.lean).

## Overview

`SixTail.light_two_gaussian_chsh_square` asks for light far enough from the resonance, slow enough pulses and wide enough beams. This file shows that such light exists, for each photon momentum of the first beams and each quantum field that the atoms emit photons into. The pulses are square with the
Rabi frequency `Ω`, and both beams of a pulse are equally strong, with the Rabi frequency `√(2|D|Ω)`. The light may be above the resonance of an atom or below it.

## Key results

* `FlyingAtom.exists_light` : for one atom, the light is off by at most `540 Ω/ω_r + 24 y` and a rest that vanishes for a large detuning. `ω_r` is the recoil frequency, and `y` is how much the strength of the beams changes from place to place.
* `FlyingAtom.exists_light_all`, `exists_light_beams_all` : the same light does it for all photon momenta and all modes with a common bound.
* `exists_light_beams` : **for any `ε` there are pulses that cost at most `ε`, made of light that is off by at most `ε`**.

## Hypotheses

As for `exists_gentle_beams`, the part `θ₀` in the proof is tiny. It shows that such light exists, and isn't a design for an experiment.

## A. One atom

### `PhyslibColdAtoms.Scattering.flatLight`

Two equal beams with the Rabi frequency `u|D|`.

```lean
def PhyslibColdAtoms.Scattering.flatLight {u D : ℝ} (hu : 0 ≤ u) (hD : D ≠ 0) :
  PhyslibColdAtoms.Scattering.LightFields
```

Definition:

```lean
noncomputable def flatLight {u D : ℝ} (hu : 0 ≤ u) (hD : D ≠ 0) : LightFields where
  shape _ := 1
  slope _ := 0
  deriv s := hasDerivAt_const s 1
  w₁ := u * |D|
  w₂ := u * |D|
  D := D
  w₁_nonneg := by positivity
  w₂_nonneg := by positivity
  D_ne := hD
```

### `PhyslibColdAtoms.Scattering.flatLight_shift`

```lean
theorem PhyslibColdAtoms.Scattering.flatLight_shift {u D : ℝ} (hu : 0 ≤ u) (hD : D ≠ 0) (T g : ℝ) :
  (PhyslibColdAtoms.Scattering.flatLight hu hD).lightShift 0 T g = u ^ 2 * D / 2 * T * g
```

Hypotheses:

- `hu : 0 ≤ u`
- `hD : D ≠ 0`

### `PhyslibColdAtoms.Scattering.lightOff_flat_le`

The bound `lightOff` for two equal beams that make a square pulse with an area of at most `4`.

```lean
theorem PhyslibColdAtoms.Scattering.lightOff_flat_le {u D Ω ν R T : ℝ} (hu : 0 ≤ u) (hD : 0 < D)
  (hΩ : 0 < Ω) (hν : 0 ≤ ν) (hR : 0 < R) (hT : 0 ≤ T) (h : u ^ 2 * D = 2 * Ω) (hA : Ω * T ≤ 4) :
  PhyslibColdAtoms.Scattering.lightOff (u * D) 0 D ν R T ≤
    90 * Ω / R + u * (2 * (1 + 10 * Ω / R) + 4 / Ω * (ν * (1 + 10 * Ω / R) + 2 * Ω))
```

Hypotheses:

- `hu : 0 ≤ u`
- `hD : 0 < D`
- `hΩ : 0 < Ω`
- `hν : 0 ≤ ν`
- `hR : 0 < R`
- `hT : 0 ≤ T`
- `h : u ^ 2 * D = 2 * Ω`
- `hA : Ω * T ≤ 4`

### `PhyslibColdAtoms.Scattering.PassOn.mono`

A larger rate bounds what the excited states go on to as well.

```lean
theorem PhyslibColdAtoms.Scattering.PassOn.mono {ε : Type} [Fintype ε] {m : ε → Option ℤ} {K : ε → ε → ℂ}
  {β β' : ℝ} (h : PhyslibColdAtoms.Scattering.PassOn m K β) (hβ : β ≤ β') :
  PhyslibColdAtoms.Scattering.PassOn m K β'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.PassOn m K β`
- `hβ : β ≤ β'`

### `PhyslibColdAtoms.Scattering.FlyingAtom.exists_light_all`

**Light for one atom.** The pulses are square with the Rabi frequency `Ω` and areas of at most `4`. In the beams the strength is `1` up to `y` at all places of the atom. The light is so far from the resonance that
it is off by at most `540 Ω/ω_r + 24 y + z`. The same fields `F` do it for all photon momenta up to `q` and all modes with a rate of emission up to `β`. `red` tells whether it is below the resonance or above it.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.exists_light_all (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  {Ω y z R : ℝ} (hΩ : 0 < Ω) (hz : 0 < z) (y0 : 0 ≤ y) (hr : 0 < A.recoil)
  (hM : ∀ (s : ℝ), A.mirror.strength s = Ω) (hS : ∀ (s : ℝ), A.split.strength s = Ω)
  (hTM : Ω * A.mirror.duration ≤ 4) (hTS : Ω * A.split.duration ≤ 4)
  (b₁ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ 1)
  (b₂ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ 1)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (y₁ : ∀ κ ∈ D₁, ∀ (a : Fin 2), |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y)
  (y₂ :
    ∀ κ ∈ D₁,
      ∀ (c : Fin 2 × Fin 2),
        |A.splitBeam.strength (κ + (1 / 2) • (A.site c.1 + A.site c.2)) - 1| ≤ y)
  (red : Bool) {q β : ℝ} (q0 : 0 ≤ q) (M0 : 0 ≤ β) :
  ∃ F w V,
    (F.D < 0 ↔ red = true) ∧
      ∀ {ρ X Γ K : Type} [inst : Fintype X] [inst_1 : Fintype Γ] [inst_2 : Fintype K]
        [inst_3 : DecidableEq K] {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} (N : ℕ)
        (M : PhyslibColdAtoms.Scattering.FieldModes K)
        {photon : PhyslibColdAtoms.Scattering.Space3},
        ‖photon‖ ≤ q →
          M.rate ≤ β →
            (PhyslibColdAtoms.Scattering.Rungs r fun b => some (x b)) →
              Function.Injective γ →
                ∃ ℓ,
                  ℓ.InField M γ photon ∧
                    (ℓ.mirror = F ∧ ℓ.split = F) ∧
                      ℓ.Beams D₁ 1 w 0 V β (4 * y) 1 1 ∧
                        ℓ.off w 0 V β (4 * y) ≤ 540 * Ω / A.recoil + 24 * y + z
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hz : 0 < z`
- `y0 : 0 ≤ y`
- `hr : 0 < A.recoil`
- `hM : ∀ (s : ℝ), A.mirror.strength s = Ω`
- `hS : ∀ (s : ℝ), A.split.strength s = Ω`
- `hTM : Ω * A.mirror.duration ≤ 4`
- `hTS : Ω * A.split.duration ≤ 4`
- `b₁ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ 1`
- `b₂ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ 1`
- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `y₁ : ∀ κ ∈ D₁, ∀ (a : Fin 2), |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y`
- `y₂ : ∀ κ ∈ D₁, ∀ (c : Fin 2 × Fin 2), |A.splitBeam.strength (κ + (1 / 2) • (A.site c.1 + A.site c.2)) - 1| ≤ y`
- `q0 : 0 ≤ q`
- `M0 : 0 ≤ β`

### `PhyslibColdAtoms.Scattering.FlyingAtom.exists_light`

**Light for one atom.** The pulses are square with the Rabi frequency `Ω` and areas of at most `4`. In the beams the strength is `1` up to `y` at all places of the atom. For any photon momentum there is light so far from the resonance that
it is off by at most `540 Ω/ω_r + 24 y + z`. `red` tells whether it is below the resonance or above it.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.exists_light (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  {Ω y z R : ℝ} (hΩ : 0 < Ω) (hz : 0 < z) (y0 : 0 ≤ y) (hr : 0 < A.recoil)
  (hM : ∀ (s : ℝ), A.mirror.strength s = Ω) (hS : ∀ (s : ℝ), A.split.strength s = Ω)
  (hTM : Ω * A.mirror.duration ≤ 4) (hTS : Ω * A.split.duration ≤ 4)
  (b₁ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ 1)
  (b₂ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ 1)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (y₁ : ∀ κ ∈ D₁, ∀ (a : Fin 2), |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y)
  (y₂ :
    ∀ κ ∈ D₁,
      ∀ (c : Fin 2 × Fin 2),
        |A.splitBeam.strength (κ + (1 / 2) • (A.site c.1 + A.site c.2)) - 1| ≤ y)
  (photon : PhyslibColdAtoms.Scattering.Space3) (red : Bool) {K : Type} [Fintype K] [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) :
  ∃ V,
    ∀ {ρ X Γ : Type} [inst : Fintype X] [inst_1 : Fintype Γ] {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
      (N : ℕ),
      (PhyslibColdAtoms.Scattering.Rungs r fun b => some (x b)) →
        Function.Injective γ →
          ∃ ℓ w,
            ℓ.InField M γ photon ∧
              (ℓ.mirror.D < 0 ↔ red = true) ∧
                ℓ.Beams D₁ 1 w 0 V M.rate (4 * y) 1 1 ∧
                  ℓ.off w 0 V M.rate (4 * y) ≤ 540 * Ω / A.recoil + 24 * y + z
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hz : 0 < z`
- `y0 : 0 ≤ y`
- `hr : 0 < A.recoil`
- `hM : ∀ (s : ℝ), A.mirror.strength s = Ω`
- `hS : ∀ (s : ℝ), A.split.strength s = Ω`
- `hTM : Ω * A.mirror.duration ≤ 4`
- `hTS : Ω * A.split.duration ≤ 4`
- `b₁ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ 1`
- `b₂ : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ 1`
- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `y₁ : ∀ κ ∈ D₁, ∀ (a : Fin 2), |A.mirrorBeam.strength (κ + A.site a) - 1| ≤ y`
- `y₂ : ∀ κ ∈ D₁, ∀ (c : Fin 2 × Fin 2), |A.splitBeam.strength (κ + (1 / 2) • (A.site c.1 + A.site c.2)) - 1| ≤ y`

## B. Two atoms in Gaussian beams

### `PhyslibColdAtoms.Scattering.TwoMasses.norm_selected_le`

The momenta of both atoms of a selected pair are in a ball.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.norm_selected_le (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {P₀ : PhyslibColdAtoms.Scattering.Space3} {w η : ℝ}
  {κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3}
  (hκ : κ ∈ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))) :
  ‖WithLp.fst κ‖ ≤ ‖P₀‖ + w + |η| ∧ ‖WithLp.snd κ‖ ≤ ‖P₀‖ + w + |η|
```

Hypotheses:

- `hκ : κ ∈ PhyslibColdAtoms.Scattering.bothIn (M.selected (Metric.ball P₀ w) (Metric.ball 0 η))`

### `PhyslibColdAtoms.Scattering.BraggBeams.IsGaussian`

**The pulses come in Gaussian beams**, and the pair flies through their middle. The strengths of the pulses are bounded.

```lean
def PhyslibColdAtoms.Scattering.BraggBeams.IsGaussian (B : PhyslibColdAtoms.Scattering.BraggBeams)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
def BraggBeams.IsGaussian (B : BraggBeams) (M : TwoMasses) (P₀ p p' : Space3) : Prop :=
  ∃ (l : BraggLasers) (b c : ℝ), 0 < b ∧ (∀ s, l.mirror₁.strength s ≤ c ∧ l.mirror₂.strength s ≤ c ∧ l.split₁.strength s ≤ c ∧ l.split₂.strength s ≤ c) ∧ B = .gaussian l M P₀ p p' b
```

### `PhyslibColdAtoms.Scattering.exists_light_beams_all`

**Light that is good enough exists**, for all photon momenta up to `q` and all modes with rates of emission up to `β₁` and `β₂` at once. For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then there are pulses in Gaussian beams that cost at most `ε`. Each is made of two beams of
light in the fields `F₁` or `F₂`, below the resonance or above it as `red₁` and `red₂` tell. The lasers of both atoms together are off by at most `ε`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_light_beams_all {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E,
              E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                E.mismatch ^ 2 ≤ ε ∧
                  ∀ {r₀ : ℝ},
                    0 < r₀ →
                      ∀ (η : ℝ) {q β₁ β₂ : ℝ},
                        0 ≤ q →
                          0 ≤ β₁ →
                            0 ≤ β₂ →
                              ∀ (red₁ red₂ : Bool),
                                ∃ B,
                                  B.IsGaussian M P₀ p p' ∧
                                    B.Uniform ∧
                                      (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                        ∀ (T₁ T₂ : ℝ),
                                          ∃ F₁ F₂ w₁ V₁ Y w₂ V₂,
                                            (F₁.D < 0 ↔ red₁ = true) ∧
                                              (F₂.D < 0 ↔ red₂ = true) ∧
                                                ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ : Type}
                                                  [inst : Fintype X₁] [inst_1 : Fintype X₂]
                                                  [inst_2 : Fintype Γ₁] [inst_3 : Fintype Γ₂]
                                                  [inst_4 : Fintype K₁] [inst_5 : Fintype K₂]
                                                  [inst_6 : DecidableEq K₁]
                                                  [inst_7 : DecidableEq K₂] {r₁ : ρ₁ → ℤ}
                                                  {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ}
                                                  {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
                                                  (M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁),
                                                  ⋯
```

Hypotheses:

- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_light_beams`

**Light that is good enough exists.** For any `ε > 0` the window may have a radius up to the part `θ₀` of the momentum `|p' - p|` that the lasers give. Then there are pulses in Gaussian beams that cost at most `ε`. These beams are uniformly continuous, as `light_trials_two_gaussian_chsh_square` asks. Each is made of two beams of
light, for any photon momenta of the first beams, below the resonance or above it as `red₁` and `red₂` tell. The atoms emit photons into the modes `M₁` and `M₂` of the light field, whatever these are. The lasers of both atoms together are off by at most `ε`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_light_beams {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E,
              E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                E.mismatch ^ 2 ≤ ε ∧
                  ∀ {r₀ : ℝ},
                    0 < r₀ →
                      ∀ (η : ℝ) (photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3)
                        (red₁ red₂ : Bool) {K₁ K₂ : Type} [inst : Fintype K₁] [inst_1 : Fintype K₂]
                        [inst_2 : DecidableEq K₁] [inst_3 : DecidableEq K₂]
                        (M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁)
                        (M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂),
                        ∃ B,
                          B.IsGaussian M P₀ p p' ∧
                            B.Uniform ∧
                              (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                ∀ (T₁ T₂ : ℝ) {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ : Type} [inst_4 : Fintype X₁]
                                  [inst_5 : Fintype X₂] [inst_6 : Fintype Γ₁] [inst_7 : Fintype Γ₂]
                                  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ}
                                  {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ),
                                  (PhyslibColdAtoms.Scattering.Rungs r₁ fun b => some (x₁ b)) →
                                    (PhyslibColdAtoms.Scattering.Rungs r₂ fun b => some (x₂ b)) →
                                      Function.Injective γ₁ →
                                        Function.Injective γ₂ → ∃ ℓ₁ ℓ₂ w₁ V₁ Y w₂, ⋯
```

Hypotheses:

- `hε : 0 < ε`
