# The contrast of a Bell test on a collision halo

Module `PhyslibColdAtoms.Scattering.HaloContrast`, source [`PhyslibColdAtoms/Scattering/HaloContrast.lean`](../../../PhyslibColdAtoms/Scattering/HaloContrast.lean).

## Overview

Two atoms collide as wave packets in a potential that depends on the distance only. Two selections
of the relative wave vector, `p + x` and `p' + x` with `|p| = |p'|` and `x` in a small region `B`,
are the two branches of a Bell test: a Bragg pulse carries `p + x` to `p' + x` on atom one and the
opposite one on atom two. `PacketBell` gives the contrast as the overlap of the two branches. Here
the collision itself gives the branches.

## Key results

* `halo_visibility_ge` : **the contrast after a collision of any two wave packets**, for every
  radial, bounded potential and to all orders. It is at least `1 - (A + ε)²/N`, where `N` is the
  weight of the two selections, `ε` is the bound of `norm_anisotropy_le` for everything beyond the
  s-wave, and `A` measures how much the wave changes across one selection when the offset is
  mirrored at the plane between the two directions.
* `norm_sq_offset_sub`, `radial_mismatch_le` : why `A` is small: the energies of `p + x` and of its
  mirror image differ by `2⟨p - p', x⟩`, the Doppler shift of the Bragg pulse.
* `gaussShell_visibility` : a closed formula for a Gaussian selection of width `w` on a halo whose
  thickness is `s`, for directions at the angle `ϑ`:
  `𝒱 = (1 + ρ² sin²ϑ/(4(1 + ρ)))^{-1/2}` with `ρ = w²/s²`. Opposite directions have full contrast;
  `gaussShell_violation_iff` : there is a violation iff `ρ² sin²ϑ < 4(1 + ρ)`.

## Hypotheses

The initial packet has no weight in the two selections. In the closed formula the halo is flat
across a selection.

## A. Two selections and a mirror between them

### `PhyslibColdAtoms.Scattering.norm_sq_toLp`

```lean
theorem PhyslibColdAtoms.Scattering.norm_sq_toLp.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {f : X → ℂ} (hf : MeasureTheory.MemLp f 2 ν) :
  ‖MeasureTheory.MemLp.toLp f hf‖ ^ 2 = ∫ (x : X), ‖f x‖ ^ 2 ∂ν
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 ν`

### `PhyslibColdAtoms.Scattering.sqrt_integral_add_le`

The triangle inequality for the root of `∫|f|²`.

```lean
theorem PhyslibColdAtoms.Scattering.sqrt_integral_add_le.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {f g : X → ℂ} (hf : MeasureTheory.MemLp f 2 ν)
  (hg : MeasureTheory.MemLp g 2 ν) :
  √(∫ (x : X), ‖f x + g x‖ ^ 2 ∂ν) ≤ √(∫ (x : X), ‖f x‖ ^ 2 ∂ν) + √(∫ (x : X), ‖g x‖ ^ 2 ∂ν)
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 ν`
- `hg : MeasureTheory.MemLp g 2 ν`

### `PhyslibColdAtoms.Scattering.branch`

The branch of a wave at the wave vectors `p + x`.

```lean
def PhyslibColdAtoms.Scattering.branch.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (D : ↥(PhyslibColdAtoms.Scattering.Packet S)) (p x : S) : ℂ
```

Definition:

```lean
noncomputable def branch (D : Packet S) (p : S) (x : S) : ℂ := D (p + x)
```

### `PhyslibColdAtoms.Scattering.memLp_branch`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_branch.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (D : ↥(PhyslibColdAtoms.Scattering.Packet S)) (p : S) (B : Set S) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.branch D p) 2 (MeasureTheory.volume.restrict B)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.visibility_ge_of_mirror`

**Two selections that a mirror `σ` exchanges.** If the wave changes under the mirror by at most
`ε`, the two branches overlap up to `ε` and the change across one selection.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_ge_of_mirror.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {σ : S ≃ₗᵢ[ℝ] S} (hσ : ∀ (x : S), σ (σ x) = x) {D : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  {ε : ℝ} (hε : ‖(PhyslibColdAtoms.Scattering.turnedOp σ) D - D‖ ≤ ε) {p p' : S} (hp : σ p = p')
  {B : Set S} (hB : MeasurableSet B) (hσB : ∀ x ∈ B, σ x ∈ B)
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (PhyslibColdAtoms.Scattering.branch D p) (PhyslibColdAtoms.Scattering.branch D p')) :
  1 -
      (√(∫ (x : S) in B, ‖↑↑D (p + x) - ↑↑D (p + σ x)‖ ^ 2) + ε) ^ 2 /
        PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
          (PhyslibColdAtoms.Scattering.branch D p) (PhyslibColdAtoms.Scattering.branch D p') ≤
    PhyslibColdAtoms.Scattering.visibility (MeasureTheory.volume.restrict B)
      (PhyslibColdAtoms.Scattering.branch D p) (PhyslibColdAtoms.Scattering.branch D p')
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hσ : ∀ (x : S), σ (σ x) = x`
- `hε : ‖(PhyslibColdAtoms.Scattering.turnedOp σ) D - D‖ ≤ ε`
- `hp : σ p = p'`
- `hB : MeasurableSet B`
- `hσB : ∀ x ∈ B, σ x ∈ B`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B) (PhyslibColdAtoms.Scattering.branch D p) (PhyslibColdAtoms.Scattering.branch D p')`

### `PhyslibColdAtoms.Scattering.mirror`

The mirror that exchanges two wave vectors of the same length.

```lean
def PhyslibColdAtoms.Scattering.mirror.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] (p p' : S) : S ≃ₗᵢ[ℝ] S
```

Definition:

```lean
noncomputable def mirror (p p' : S) : S ≃ₗᵢ[ℝ] S := (ℝ ∙ (p - p'))ᗮ.reflection
```

### `PhyslibColdAtoms.Scattering.halo_visibility_ge`

**The contrast of a Bell test after a collision of wave packets.** The potential and the kinetic
energy depend on the length only; the potential acts to all orders; the initial packet `φ` is
arbitrary, but has no weight in the two selections `p + B` and `p' + B`. Then the contrast is at
least `1 - (A + ε)²/N` with `ε = (t/ħ)4π∫|k||φ|(∫W²|r|²)^{1/2}`.

```lean
theorem PhyslibColdAtoms.Scattering.halo_visibility_ge.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {W ω : S → ℝ}
  {hW : Measurable W} {hω : Measurable ω} {C : ℝ} {hC : ∀ (r : S), |W r| ≤ C}
  {φ : ↥(PhyslibColdAtoms.Scattering.Packet S)} {ħ : ℝ}
  {c : ℝ → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h :
    PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω)
      (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c)
  (hħ : 0 < ħ) (hωr : ∀ (k k' : S), ‖k‖ = ‖k'‖ → ω k = ω k')
  (hWr : ∀ (r r' : S), ‖r‖ = ‖r'‖ → W r = W r')
  (h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume)
  (hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume)
  (hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume) {t : ℝ}
  (ht : 0 ≤ t) {p p' : S} (hp : ‖p‖ = ‖p'‖) {B : Set S} (hB : MeasurableSet B)
  (hσB : ∀ x ∈ B, (PhyslibColdAtoms.Scattering.mirror p p') x ∈ B)
  (h2 : ∀ᵐ (x : S), x ∈ B → ↑↑φ (p + x) = 0) (h2' : ∀ᵐ (x : S), x ∈ B → ↑↑φ (p' + x) = 0)
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (PhyslibColdAtoms.Scattering.branch (c t) p)
        (PhyslibColdAtoms.Scattering.branch (c t) p')) :
  1 -
      (√(∫ (x : S) in B,
                ‖↑↑(c t) (p + x) - ↑↑(c t) (p + (PhyslibColdAtoms.Scattering.mirror p p') x)‖ ^ 2) +
            t / ħ * ((4 * Real.pi * ∫ (k : S), ‖k‖ * ‖↑↑φ k‖) * √(∫ (r : S), W r ^ 2 * ‖r‖ ^ 2))) ^
          2 /
        PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
          (PhyslibColdAtoms.Scattering.branch (c t) p)
          (PhyslibColdAtoms.Scattering.branch (c t) p') ≤
    PhyslibColdAtoms.Scattering.visibility (MeasureTheory.volume.restrict B)
      (PhyslibColdAtoms.Scattering.branch (c t) p) (PhyslibColdAtoms.Scattering.branch (c t) p')
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hW : Measurable W`
- `hω : Measurable ω`
- `hC : ∀ (r : S), |W r| ≤ C`
- `h : PhyslibColdAtoms.Scattering.IsWave ħ (PhyslibColdAtoms.Scattering.freeMotion ω hω) (PhyslibColdAtoms.Scattering.potentialOp W hW C hC) φ c`
- `hħ : 0 < ħ`
- `hωr : ∀ (k k' : S), ‖k‖ = ‖k'‖ → ω k = ω k'`
- `hWr : ∀ (r r' : S), ‖r‖ = ‖r'‖ → W r = W r'`
- `h1 : MeasureTheory.Integrable (↑↑φ) MeasureTheory.volume`
- `hk : MeasureTheory.Integrable (fun k => ‖k‖ * ‖↑↑φ k‖) MeasureTheory.volume`
- `hr : MeasureTheory.Integrable (fun r => W r ^ 2 * ‖r‖ ^ 2) MeasureTheory.volume`
- `ht : 0 ≤ t`
- `hp : ‖p‖ = ‖p'‖`
- `hB : MeasurableSet B`
- `hσB : ∀ x ∈ B, (PhyslibColdAtoms.Scattering.mirror p p') x ∈ B`
- `h2 : ∀ᵐ (x : S), x ∈ B → ↑↑φ (p + x) = 0`
- `h2' : ∀ᵐ (x : S), x ∈ B → ↑↑φ (p' + x) = 0`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B) (PhyslibColdAtoms.Scattering.branch (c t) p) (PhyslibColdAtoms.Scattering.branch (c t) p')`

## B. How much the wave changes across a selection

### `PhyslibColdAtoms.Scattering.norm_sq_offset_sub`

The energies of `p + x` and of its mirror image differ by the Doppler shift `2⟨p - p', x⟩`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_sq_offset_sub.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] {p p' : S} (hp : ‖p‖ = ‖p'‖) (x : S) :
  ‖p + x‖ ^ 2 - ‖p + (PhyslibColdAtoms.Scattering.mirror p p') x‖ ^ 2 = 2 * inner ℝ (p - p') x
```

Hypotheses:

- `hp : ‖p‖ = ‖p'‖`

### `PhyslibColdAtoms.Scattering.radial_mismatch_le`

If the wave on the selection is a function `g` of the energy with the slope at most `L`, and the
selection reaches at most `η` along the Bragg momentum, the change across it is at most
`(2Lη)²` times its volume.

```lean
theorem PhyslibColdAtoms.Scattering.radial_mismatch_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  {D : ↥(PhyslibColdAtoms.Scattering.Packet S)} {g : ℝ → ℂ} {L η : ℝ} (hL : 0 ≤ L)
  (hg : ∀ (a b : ℝ), ‖g a - g b‖ ≤ L * |a - b|) {p p' : S} (hp : ‖p‖ = ‖p'‖) {B : Set S}
  (hBv : MeasureTheory.volume B ≠ ⊤) (hD : ∀ x ∈ B, ↑↑D (p + x) = g (‖p + x‖ ^ 2))
  (hσB : ∀ x ∈ B, (PhyslibColdAtoms.Scattering.mirror p p') x ∈ B)
  (hη : ∀ x ∈ B, |inner ℝ (p - p') x| ≤ η) :
  ∫ (x : S) in B, ‖↑↑D (p + x) - ↑↑D (p + (PhyslibColdAtoms.Scattering.mirror p p') x)‖ ^ 2 ≤
    (2 * L * η) ^ 2 * MeasureTheory.volume.real B
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : 0 ≤ L`
- `hg : ∀ (a b : ℝ), ‖g a - g b‖ ≤ L * |a - b|`
- `hp : ‖p‖ = ‖p'‖`
- `hBv : MeasureTheory.volume B ≠ ⊤`
- `hD : ∀ x ∈ B, ↑↑D (p + x) = g (‖p + x‖ ^ 2)`
- `hσB : ∀ x ∈ B, (PhyslibColdAtoms.Scattering.mirror p p') x ∈ B`
- `hη : ∀ x ∈ B, |inner ℝ (p - p') x| ≤ η`

## C. A closed formula: Gaussian selections on a Gaussian halo

### `PhyslibColdAtoms.Scattering.integral_gauss_inner`

One integration of a Gaussian in two variables.

```lean
theorem PhyslibColdAtoms.Scattering.integral_gauss_inner (P Q : ℝ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
  MeasureTheory.Integrable (fun y => Real.exp (-(P * x ^ 2 + 2 * Q * x * y + R * y ^ 2)))
      MeasureTheory.volume ∧
    ∫ (y : ℝ), Real.exp (-(P * x ^ 2 + 2 * Q * x * y + R * y ^ 2)) =
      √(Real.pi / R) * Real.exp (-((P * R - Q ^ 2) / R) * x ^ 2)
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibColdAtoms.Scattering.integral_gauss_two`

`∫∫ e^{-(Px² + 2Qxy + Ry²)} = π/√(PR - Q²)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_gauss_two {P Q R : ℝ} (hR : 0 < R) (hD : 0 < P * R - Q ^ 2) :
  MeasureTheory.Integrable (fun z => Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2)))
      MeasureTheory.volume ∧
    ∫ (z : ℝ × ℝ), Real.exp (-(P * z.1 ^ 2 + 2 * Q * z.1 * z.2 + R * z.2 ^ 2)) =
      Real.pi / √(P * R - Q ^ 2)
```

Hypotheses:

- `hR : 0 < R`
- `hD : 0 < P * R - Q ^ 2`

### `PhyslibColdAtoms.Scattering.gaussShell`

The amplitude at the offset `(x, y)` from the centre of a selection. The offset lies in the plane
of the two directions, which are `(cos ϑ/2, ± sin ϑ/2)`. The selection has the Gaussian width `w`
and the halo the Gaussian thickness `s`; the sign `j` tells the two directions apart.

```lean
def PhyslibColdAtoms.Scattering.gaussShell (w s ϑ j : ℝ) (z : ℝ × ℝ) : ℂ
```

Definition:

```lean
noncomputable def gaussShell (w s ϑ : ℝ) (j : ℝ) (z : ℝ × ℝ) : ℂ :=
  Real.exp (-((z.1 ^ 2 + z.2 ^ 2) / (4 * w ^ 2) +
    (Real.cos (ϑ / 2) * z.1 + j * Real.sin (ϑ / 2) * z.2) ^ 2 / (4 * s ^ 2)))
```

### `PhyslibColdAtoms.Scattering.normSq_gaussShell`

```lean
theorem PhyslibColdAtoms.Scattering.normSq_gaussShell (w s ϑ : ℝ) {j : ℝ} (hj : j ^ 2 = 1) (z : ℝ × ℝ) :
  ‖PhyslibColdAtoms.Scattering.gaussShell w s ϑ j z‖ ^ 2 =
    Real.exp
      (-((1 / (2 * w ^ 2) + Real.cos (ϑ / 2) ^ 2 / (2 * s ^ 2)) * z.1 ^ 2 +
            2 * (j * Real.cos (ϑ / 2) * Real.sin (ϑ / 2) / (2 * s ^ 2)) * z.1 * z.2 +
          (1 / (2 * w ^ 2) + Real.sin (ϑ / 2) ^ 2 / (2 * s ^ 2)) * z.2 ^ 2))
```

Hypotheses:

- `hj : j ^ 2 = 1`

### `PhyslibColdAtoms.Scattering.gauss_det`

```lean
theorem PhyslibColdAtoms.Scattering.gauss_det {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) {j : ℝ}
  (hj : j ^ 2 = 1) :
  (1 / (2 * w ^ 2) + Real.cos (ϑ / 2) ^ 2 / (2 * s ^ 2)) *
        (1 / (2 * w ^ 2) + Real.sin (ϑ / 2) ^ 2 / (2 * s ^ 2)) -
      (j * Real.cos (ϑ / 2) * Real.sin (ϑ / 2) / (2 * s ^ 2)) ^ 2 =
    (1 + w ^ 2 / s ^ 2) / (2 * w ^ 2) ^ 2
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`
- `hj : j ^ 2 = 1`

### `PhyslibColdAtoms.Scattering.memLp_gaussShell`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_gaussShell {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) {j : ℝ}
  (hj : j ^ 2 = 1) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.gaussShell w s ϑ j) 2 MeasureTheory.volume
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`
- `hj : j ^ 2 = 1`

### `PhyslibColdAtoms.Scattering.integral_normSq_gaussShell`

```lean
theorem PhyslibColdAtoms.Scattering.integral_normSq_gaussShell {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ)
  {j : ℝ} (hj : j ^ 2 = 1) :
  ∫ (z : ℝ × ℝ), ‖PhyslibColdAtoms.Scattering.gaussShell w s ϑ j z‖ ^ 2 =
    Real.pi * (2 * w ^ 2) / √(1 + w ^ 2 / s ^ 2)
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`
- `hj : j ^ 2 = 1`

### `PhyslibColdAtoms.Scattering.branchWeight_gaussShell`

```lean
theorem PhyslibColdAtoms.Scattering.branchWeight_gaussShell {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) :
  PhyslibColdAtoms.Scattering.branchWeight MeasureTheory.volume
      (PhyslibColdAtoms.Scattering.gaussShell w s ϑ 1)
      (PhyslibColdAtoms.Scattering.gaussShell w s ϑ (-1)) =
    2 * (Real.pi * (2 * w ^ 2) / √(1 + w ^ 2 / s ^ 2))
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`

### `PhyslibColdAtoms.Scattering.gaussShell_visibility`

**The contrast for Gaussian selections on a halo of finite thickness**, for two directions at the
angle `ϑ`: `𝒱 = 1/√(1 + ρ² sin²ϑ/(4(1 + ρ)))` with `ρ = w²/s²`.

```lean
theorem PhyslibColdAtoms.Scattering.gaussShell_visibility {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) :
  PhyslibColdAtoms.Scattering.visibility MeasureTheory.volume
      (PhyslibColdAtoms.Scattering.gaussShell w s ϑ 1)
      (PhyslibColdAtoms.Scattering.gaussShell w s ϑ (-1)) =
    1 / √(1 + (w ^ 2 / s ^ 2) ^ 2 * Real.sin ϑ ^ 2 / (4 * (1 + w ^ 2 / s ^ 2)))
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`

### `PhyslibColdAtoms.Scattering.gaussShell_opposite`

**Opposite directions on the halo keep the full contrast**, however thick the halo is.

```lean
theorem PhyslibColdAtoms.Scattering.gaussShell_opposite {w s : ℝ} (hw : 0 < w) (hs : 0 < s) :
  PhyslibColdAtoms.Scattering.visibility MeasureTheory.volume
      (PhyslibColdAtoms.Scattering.gaussShell w s Real.pi 1)
      (PhyslibColdAtoms.Scattering.gaussShell w s Real.pi (-1)) =
    1
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`

### `PhyslibColdAtoms.Scattering.gaussShell_violation_iff`

**When the momentum spread still allows a violation**: iff `ρ² sin²ϑ < 4(1 + ρ)`.

```lean
theorem PhyslibColdAtoms.Scattering.gaussShell_violation_iff {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (ϑ : ℝ) :
  (∃ a₀ a₁ b₀ b₁,
      2 <
        |PhyslibQuantumMechanics.Bell.bellS
            (fun φA φB =>
              PhyslibColdAtoms.Scattering.packetCorr MeasureTheory.volume
                (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
                (fun x => PhyslibQuantumMechanics.Bragg.splitter φB)
                (PhyslibColdAtoms.Scattering.gaussShell w s ϑ 1)
                (PhyslibColdAtoms.Scattering.gaussShell w s ϑ (-1)))
            a₀ a₁ b₀ b₁|) ↔
    (w ^ 2 / s ^ 2) ^ 2 * Real.sin ϑ ^ 2 < 4 * (1 + w ^ 2 / s ^ 2)
```

Hypotheses:

- `hw : 0 < w`
- `hs : 0 < s`
