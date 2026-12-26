# One atom on its ladder of momentum states

Module `PhyslibColdAtoms.Scattering.LadderAtom`, source [`PhyslibColdAtoms/Scattering/LadderAtom.lean`](../../../PhyslibColdAtoms/Scattering/LadderAtom.lean).

## Overview

The energies, velocities and lasers of a `FlyingAtom` on all rungs of its ladder. In the frame that turns with the lasers the rung `n` has the energy `E₀ - nΔ + n(n - 1)ω_r`, with the detuning `Δ` of the
atom and the recoil frequency `ω_r = c‖p' - p‖²`. So the two rungs `0` and `1` are resonant, and every other step isn't.

## Key results

* `FlyingAtom.rungEnergy_eq` : the energies on the ladder.
* `FlyingAtom.recoil_le_gap` : **a wrong step from one of the two states is detuned by at least `ω_r`**, for an atom with a Doppler shift of at most `ω_r`.
* `FlyingAtom.mirrorLadder`, `FlyingAtom.splitLadder` : the two pulses on the ladder. On the two states they are `mirrorLaser` and `splitLaser`.
* `spread_quiet` : what a quiet pulse does to an atom at one momentum.
* `weighs_astray`, `weighs_all` : **how many atoms are astray after one pulse and after two**, and how many there are in all.

## Hypotheses

Kinetic energies `c‖κ + p‖²`, and a constant laser frequency during a pulse, which `SweptFlight` drops.

## A. The energies on the ladder

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungSite`

The momentum of a rung: the lasers give an atom the momentum `p' - p` per step.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.rungSite.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ) :
  PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def rungSite (i : Fin 2 ⊕ ρ) : Space3 := A.p + (rungs rung i : ℝ) • (A.p' - A.p)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungEnergy`

The energies over `ħ` in the frame that turns with the lasers, once per step.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.rungEnergy.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ)
  (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def rungEnergy (i : Fin 2 ⊕ ρ) (κ : Space3) : ℝ := A.c * ‖κ + A.rungSite rung i‖ ^ 2 - rungs rung i * A.freq
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁`

**The kinetic energy of one atom over `ħ`**, `ακ²`, up to a shift of the momentum and a constant.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ (α : ℝ)
  (E : PhyslibColdAtoms.Scattering.Space3 → ℝ) : Prop
```

Definition:

```lean
def Kinetic₁ (α : ℝ) (E : Space3 → ℝ) : Prop := ∃ (b : Space3) (c : ℝ), ∀ κ, E κ = α * ‖κ‖ ^ 2 + ⟪b, κ⟫_ℝ + c
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.kinetic₁_shift`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.kinetic₁_shift (α : ℝ)
  (q : PhyslibColdAtoms.Scattering.Space3) (d : ℝ) :
  PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α fun κ => α * ‖κ + q‖ ^ 2 + d
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.kinetic₁_rungEnergy`

All rungs have the kinetic energy of the same atom.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.kinetic₁_rungEnergy.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ) :
  PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ A.c (A.rungEnergy rung i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungVelocity`

The velocities.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.rungVelocity.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ)
  (κ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def rungVelocity (i : Fin 2 ⊕ ρ) (κ : Space3) : Space3 := (2 * A.c) • (κ + A.rungSite rung i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.recoil`

The energy of one wrong step, `c‖p' - p‖²`. For an atom that takes the momentum `ħ(p' - p)` it is the recoil frequency.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.recoil (A : PhyslibColdAtoms.Scattering.FlyingAtom) : ℝ
```

Definition:

```lean
noncomputable def recoil : ℝ := A.c * ‖A.p' - A.p‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungSite_inl`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.rungSite_inl.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (a : Fin 2) :
  A.rungSite rung (Sum.inl a) = A.site a
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungEnergy_inl`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.rungEnergy_inl.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (a : Fin 2) :
  A.rungEnergy rung (Sum.inl a) = A.energy a
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungVelocity_inl`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.rungVelocity_inl.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (a : Fin 2) :
  A.rungVelocity rung (Sum.inl a) = A.velocity a
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_rungEnergy`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_rungEnergy.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ) :
  Continuous (A.rungEnergy rung i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_rungVelocity`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_rungVelocity.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ) :
  Continuous (A.rungVelocity rung i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.rungEnergy_eq`

**The energies on the ladder**: resonant steps, and a detuning that grows with the distance from the two states.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.rungEnergy_eq.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (i : Fin 2 ⊕ ρ)
  (κ : PhyslibColdAtoms.Scattering.Space3) :
  A.rungEnergy rung i κ =
    A.energy 0 κ - ↑(PhyslibColdAtoms.Scattering.rungs rung i) * A.detuning κ +
      ↑(PhyslibColdAtoms.Scattering.rungs rung i) *
          (↑(PhyslibColdAtoms.Scattering.rungs rung i) - 1) *
        A.recoil
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.recoil_le_gap`

**A wrong step is detuned by at least the recoil frequency**, for an atom whose Doppler shift is smaller than that.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.recoil_le_gap.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) {q : ρ}
  (h01 : rung q ≠ 0 ∧ rung q ≠ 1) {κ : PhyslibColdAtoms.Scattering.Space3}
  (hκ : |A.detuning κ| ≤ A.recoil) (φ : ℝ) (a : Fin 2)
  (h :
    PhyslibColdAtoms.Scattering.hop φ (PhyslibColdAtoms.Scattering.rungs rung (Sum.inr q))
        (PhyslibColdAtoms.Scattering.rungs rung (Sum.inl a)) ≠
      0) :
  A.recoil ≤ |A.rungEnergy rung (Sum.inr q) κ - A.rungEnergy rung (Sum.inl a) κ|
```

Hypotheses:

- `h01 : rung q ≠ 0 ∧ rung q ≠ 1`
- `hκ : |A.detuning κ| ≤ A.recoil`
- `h : PhyslibColdAtoms.Scattering.hop φ (PhyslibColdAtoms.Scattering.rungs rung (Sum.inr q)) (PhyslibColdAtoms.Scattering.rungs rung (Sum.inl a)) ≠ 0`

## B. The two pulses on the ladder

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorLadder`

The mirror pulse.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.mirrorLadder.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def mirrorLadder : Lasers (Fin 2 ⊕ ρ) Space3 := ladder (A.rungEnergy rung) rung A.mirror 0 A.mirrorProfile A.χ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitLadder`

The splitting pulse, with the laser phase `φ`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.splitLadder.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (φ : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def splitLadder (φ : ℝ) : Lasers (Fin 2 ⊕ ρ) Space3 :=
  ladder (A.rungEnergy rung) rung A.split (A.mirror.duration + A.delay) A.splitProfile (φ + A.freq * A.delay)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorLadder_two`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirrorLadder_two.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) :
  (A.mirrorLadder rung).two = A.mirrorLaser
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitLadder_two`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.splitLadder_two.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) (φ : ℝ) :
  (A.splitLadder rung φ).two = A.splitLaser φ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.ladder_flies`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.ladder_flies.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) :
  (A.mirrorLadder rung).quiet.Flies (A.rungVelocity rung)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorSpread`

What the quiet mirror pulse does to an atom from the state `n`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.mirrorSpread.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) [DecidableEq ρ] (σ : ℝ)
  (n : Fin 2 ⊕ ρ) : ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ
```

Definition:

```lean
noncomputable def mirrorSpread (σ : ℝ) (n : Fin 2 ⊕ ρ) : ℝ → Space3 → Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ :=
  (A.mirrorLadder rung).spread (A.rungVelocity rung n) 0 σ (beamMatrix (fun a => A.rungEnergy rung (.inl a)) A.mirror 0 A.mirrorProfile_nonneg A.χ (A.rungVelocity rung n))
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitSpread`

What the quiet splitting pulse does to the part `c` of the atom.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.splitSpread.{u_1} {ρ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) [DecidableEq ρ] (φ ρ₀ ρ₁ : ℝ)
  (c : (Fin 2 ⊕ ρ) × (Fin 2 ⊕ ρ)) :
  ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ
```

Definition:

```lean
noncomputable def splitSpread (φ ρ₀ ρ₁ : ℝ) (c : (Fin 2 ⊕ ρ) × (Fin 2 ⊕ ρ)) : ℝ → Space3 → Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ :=
  (A.splitLadder rung φ).spread (fun κ => (1 / 2 : ℝ) • (A.rungVelocity rung c.1 κ + A.rungVelocity rung c.2 κ)) ρ₀ ρ₁
    (beamMatrix (fun a => A.rungEnergy rung (.inl a)) A.split (A.mirror.duration + A.delay) A.splitProfile_nonneg (φ + A.freq * A.delay)
      (fun κ => (1 / 2 : ℝ) • (A.rungVelocity rung c.1 κ + A.rungVelocity rung c.2 κ)))
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorSpread_turns`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirrorSpread_turns.{u_1} {ρ : Type u_1} [Fintype ρ]
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) [DecidableEq ρ] {B : ℝ}
  (hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ B) {σ : ℝ}
  (hσ : 0 ≤ σ) (n : Fin 2 ⊕ ρ) :
  (A.mirrorLadder rung).quiet.Turns (A.rungVelocity rung n) 0 σ (A.mirrorSpread rung σ n)
```

Hypotheses:

- `hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.mirrorBeam.strength κ ≤ B`
- `hσ : 0 ≤ σ`

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitSpread_turns`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.splitSpread_turns.{u_1} {ρ : Type u_1} [Fintype ρ]
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ → ℤ) [DecidableEq ρ] {B : ℝ}
  (hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ B) (φ : ℝ) {ρ₀ ρ₁ : ℝ}
  (hρ : ρ₀ ≤ ρ₁) (c : (Fin 2 ⊕ ρ) × (Fin 2 ⊕ ρ)) :
  (A.splitLadder rung φ).quiet.Turns
    (fun κ => (1 / 2) • (A.rungVelocity rung c.1 κ + A.rungVelocity rung c.2 κ)) ρ₀ ρ₁
    (A.splitSpread rung φ ρ₀ ρ₁ c)
```

Hypotheses:

- `hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A.splitBeam.strength κ ≤ B`
- `hρ : ρ₀ ≤ ρ₁`

## C. How many atoms go astray

### `PhyslibColdAtoms.Scattering.sum_norm_sq_column`

The columns of a unitary matrix have the length one.

```lean
theorem PhyslibColdAtoms.Scattering.sum_norm_sq_column.{u_2} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (b : ι) : ∑ a, ‖U a b‖ ^ 2 = 1
```

Hypotheses:

- `hU : U ∈ Matrix.unitaryGroup ι ℂ`

### `PhyslibColdAtoms.Scattering.QuietMatrix`

**What a quiet pulse does to one atom at one momentum**: a lossless beam splitter for the two states, at most the amplitude `X` for each of the two rungs next to them, and nothing for the atoms that are
already astray.

```lean
structure PhyslibColdAtoms.Scattering.QuietMatrix.{u_1} {ρ : Type u_1} [DecidableEq ρ] (rung : ρ → ℤ) (X : ℝ)
  (U : Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ) : Prop
```

Definition:

```lean
structure QuietMatrix (rung : ρ → ℤ) (X : ℝ) (U : Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ) : Prop where
  two : ∀ b, ∑ a, ‖U (.inl a) (.inl b)‖ ^ 2 ≤ 1
  stray : ∀ q b, ‖U (.inr q) (.inl b)‖ ≤ X * nextTo rung q
  back : ∀ a q, U (.inl a) (.inr q) = 0
  stay : ∀ q q', U (.inr q) (.inr q') = if q = q' then 1 else 0
```

### `PhyslibColdAtoms.Scattering.nextTo_sq`

```lean
theorem PhyslibColdAtoms.Scattering.nextTo_sq.{u_1} {ρ : Type u_1} (rung : ρ → ℤ) (q : ρ) :
  PhyslibColdAtoms.Scattering.nextTo rung q ^ 2 = PhyslibColdAtoms.Scattering.nextTo rung q
```

### `PhyslibColdAtoms.Scattering.Weighs`

**Weights that a quiet pulse keeps in bounds.** `χ` weighs the states after the pulse, and `w` is what this makes of an atom in each state before it. From one of the two states that is `α` after one pulse
and at most `β` after two.

```lean
structure PhyslibColdAtoms.Scattering.Weighs.{u_1} {ρ : Type u_1} [Fintype ρ] [DecidableEq ρ] (rung : ρ → ℤ)
  (X : ℝ) (χ w : Fin 2 ⊕ ρ → ℝ) (α β : ℝ) : Prop
```

Definition:

```lean
structure Weighs (rung : ρ → ℤ) (X : ℝ) (χ w : Fin 2 ⊕ ρ → ℝ) (α β : ℝ) : Prop where
  weight_nonneg : ∀ j, 0 ≤ χ j
  nonneg : ∀ j, 0 ≤ w j
  one : ∀ {U}, QuietMatrix rung X U → ∀ b, ∑ j, χ j ^ 2 * ‖U j b‖ ^ 2 ≤ w b ^ 2
  start : ∀ b, w (.inl b) = α
  two : ∀ {U}, QuietMatrix rung X U → ∀ b, ∑ k, ‖U k (.inl b)‖ * w k ≤ β
```

### `PhyslibColdAtoms.Scattering.sum_stray_sq_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_stray_sq_le.{u_1} {ρ : Type u_1} [Fintype ρ] {rung : ρ → ℤ} {X : ℝ}
  (hr : Function.Injective rung) {y : ρ → ℝ} (y0 : ∀ (q : ρ), 0 ≤ y q)
  (h : ∀ (q : ρ), y q ≤ X * PhyslibColdAtoms.Scattering.nextTo rung q) : ∑ q, y q ^ 2 ≤ 2 * X ^ 2
```

Hypotheses:

- `hr : Function.Injective rung`
- `y0 : ∀ (q : ρ), 0 ≤ y q`
- `h : ∀ (q : ρ), y q ≤ X * PhyslibColdAtoms.Scattering.nextTo rung q`

### `PhyslibColdAtoms.Scattering.sum_two_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_two_le {y : Fin 2 → ℝ} (h : ∑ a, y a ^ 2 ≤ 1) : ∑ a, y a ≤ √2
```

Hypotheses:

- `h : ∑ a, y a ^ 2 ≤ 1`

### `PhyslibColdAtoms.Scattering.weighs_astray`

**The atoms that are astray**: at most `√2 X` after one pulse, and at most `4X` after two.

```lean
theorem PhyslibColdAtoms.Scattering.weighs_astray.{u_1} {ρ : Type u_1} [Fintype ρ] [DecidableEq ρ]
  {rung : ρ → ℤ} {X : ℝ} (hr : Function.Injective rung) (X0 : 0 ≤ X) :
  PhyslibColdAtoms.Scattering.Weighs rung X PhyslibColdAtoms.Scattering.astray
    (Sum.elim (fun x => √2 * X) fun x => 1) (√2 * X) (4 * X)
```

Hypotheses:

- `hr : Function.Injective rung`
- `X0 : 0 ≤ X`

### `PhyslibColdAtoms.Scattering.weighs_all`

**All atoms**: at most `√(1 + 2X²)` after one pulse. Quiet lasers don't keep the number of atoms, because they feed the wrong rungs and take nothing from the two states.

```lean
theorem PhyslibColdAtoms.Scattering.weighs_all.{u_1} {ρ : Type u_1} [Fintype ρ] [DecidableEq ρ]
  {rung : ρ → ℤ} {X : ℝ} (hr : Function.Injective rung) (X0 : 0 ≤ X) :
  PhyslibColdAtoms.Scattering.Weighs rung X 1 (Sum.elim (fun x => √(1 + 2 * X ^ 2)) fun x => 1)
    (√(1 + 2 * X ^ 2)) (√2 * √(1 + 2 * X ^ 2) + 2 * X)
```

Hypotheses:

- `hr : Function.Injective rung`
- `X0 : 0 ≤ X`

### `PhyslibColdAtoms.Scattering.spread_quiet`

**A quiet pulse on a ladder**, for an atom whose Doppler shift is smaller than the recoil frequency.

```lean
theorem PhyslibColdAtoms.Scattering.spread_quiet.{u_1} {ρ : Type u_1} [DecidableEq ρ] {rung : ρ → ℤ} {X : ℝ}
  {energy : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} {φ : ℝ}
  {u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3} {m m' : ℝ}
  (hP : PhyslibColdAtoms.Scattering.Gentle P m m') (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i))
  (cg : Continuous g) (g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v) {B : ℝ}
  (hB : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B) (cu : Continuous u) {σ₀ σ₁ : ℝ}
  (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁) {ν : ℝ} (hν : 0 < ν)
  {κ : PhyslibColdAtoms.Scattering.Space3} (h01 : ∀ (q : ρ), rung q ≠ 0 ∧ rung q ≠ 1)
  (gap :
    ∀ (q : ρ) (a : Fin 2),
      PhyslibColdAtoms.Scattering.hop φ (PhyslibColdAtoms.Scattering.rungs rung (Sum.inr q))
            (PhyslibColdAtoms.Scattering.rungs rung (Sum.inl a)) ≠
          0 →
        ν ≤ |energy (Sum.inr q) κ - energy (Sum.inl a) κ|)
  (hX : PhyslibColdAtoms.Scattering.spill P B ν m m' ≤ X) (X0 : 0 ≤ X) {s : ℝ}
  (hs : s ∈ Set.Icc σ₀ σ₁) :
  PhyslibColdAtoms.Scattering.QuietMatrix rung X
    ((PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).spread u σ₀ σ₁
      (PhyslibColdAtoms.Scattering.beamMatrix (fun a => energy (Sum.inl a)) P s₀ g0 φ u) s κ)
```

Hypotheses:

- `hP : PhyslibColdAtoms.Scattering.Gentle P m m'`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i)`
- `cg : Continuous g`
- `g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v`
- `hB : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B`
- `cu : Continuous u`
- `h0 : σ₀ ≤ s₀`
- `h1 : s₀ + P.duration ≤ σ₁`
- `hν : 0 < ν`
- `h01 : ∀ (q : ρ), rung q ≠ 0 ∧ rung q ≠ 1`
- `gap : ∀ (q : ρ) (a : Fin 2), PhyslibColdAtoms.Scattering.hop φ (PhyslibColdAtoms.Scattering.rungs rung (Sum.inr q)) (PhyslibColdAtoms.Scattering.rungs rung (Sum.inl a)) ≠ 0 → ν ≤ |energy (Sum.inr q) κ - energy (Sum.inl a) κ|`
- `hX : PhyslibColdAtoms.Scattering.spill P B ν m m' ≤ X`
- `X0 : 0 ≤ X`
- `hs : s ∈ Set.Icc σ₀ σ₁`
