# A finite wave number and detector efficiencies for the hard sphere

Module `PhyslibColdAtoms.Scattering.HardSphereBell`, source [`PhyslibColdAtoms/Scattering/HardSphereBell.lean`](../../../PhyslibColdAtoms/Scattering/HardSphereBell.lean).

## Overview

Two distinguishable atoms scatter off a hard core of radius `R`. For `0 < kR ≤ 1/2` the s-wave
has magnitude at least `23R/24`. Together all higher waves contribute at most `9R/32` in each
direction. Thus both selected branches have positive weight and neither amplitude is more than
twice the other in magnitude. This gives contrast at least `4/5` even at the upper end of the range.

## Key results

* `hardSphere_visibility` gives the contrast for the full partial-wave series.
* `hardSphere_chsh_with_loss` gives `S > 2` for any two directions at 95% efficiency with the
  laser phases matched to the amplitudes.
* `hardSphere_transverse` fixes `R = 1`, `k = 1/2`, a beam along the third axis and disjoint
  caps of chord radius `1/4` around the other two axes. Reflection pairs the directions in the
  two caps and preserves solid angle. At 85% efficiency the settings `(0, π/2)` and
  `(3π/4, 5π/4)` give `S > 2` after integration over the cap.
* `hardSphere_transverse_free` keeps these settings at every free flight time.
  `hardSphere_transverse_flight` allows a relative phase error of up to a quarter radian
  at each direction in the cap.

## Hypotheses

The model prepares one pair in two selected branches before the settings are chosen. The wave
number is sharp. For the caps each ideal local splitter mixes corresponding modes related by a
reflection, with the same phase throughout. A single fixed momentum kick need not implement this
operation. Detection is independent with the same efficiency for both outcomes and settings.
A missing atom scores `+1`, so all trials of this prepared pair are kept. The flight starts
with the prepared outgoing amplitudes. This gives no preparation rate per incoming pair or
bound on how long the scattering takes to settle.

### `PhyslibColdAtoms.Scattering.visibility_four_fifths`

Two sharp branches have visibility at least `4/5` if both amplitudes are within a third of a
common nonzero amplitude in every direction.

```lean
theorem PhyslibColdAtoms.Scattering.visibility_four_fifths {F : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {f₀ : ℂ} {ε : ℝ} (hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε)
  (h₀ : 0 < ‖f₀‖) (hε : 3 * ε ≤ ‖f₀‖) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  4 / 5 ≤
    PhyslibColdAtoms.Scattering.visibility (MeasureTheory.Measure.dirac ()) (fun x => F n) fun x =>
      F n'
```

Hypotheses:

- `hF : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), ‖F n - f₀‖ ≤ ε`
- `h₀ : 0 < ‖f₀‖`
- `hε : 3 * ε ≤ ‖f₀‖`

### `PhyslibColdAtoms.Scattering.hardSphere_amplitude_lower`

For `kR ≤ 1/2` the s-wave of the hard sphere has magnitude at least `23R/24`.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_amplitude_lower {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
  (h : k * R ≤ 1 / 2) : 23 / 24 * R ≤ ‖(PhyslibColdAtoms.Scattering.hardSphere R ⋯).amplitude k‖
```

Hypotheses:

- `hR : 0 < R`
- `hk : 0 < k`
- `h : k * R ≤ 1 / 2`

### `PhyslibColdAtoms.Scattering.hardSphere_close`

The error from **all** waves above the s-wave is less than a third of its magnitude.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_close {R k : ℝ} (hR : 0 < R) (hk : 0 < k) (h : k * R ≤ 1 / 2)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖(PhyslibColdAtoms.Scattering.hardSphere R ⋯).fullAmplitude k e n -
        (PhyslibColdAtoms.Scattering.hardSphere R ⋯).amplitude k‖ ≤
    9 / 32 * R
```

Hypotheses:

- `hR : 0 < R`
- `hk : 0 < k`
- `h : k * R ≤ 1 / 2`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.hardSphere_visibility`

Positive selected weight and contrast for **every** pair of directions. The measurement
uses distinct modes. No conditions on uncomputed partial waves remain.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_visibility {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
  (h : k * R ≤ 1 / 2) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  have F := (PhyslibColdAtoms.Scattering.hardSphere R ⋯).fullAmplitude k e;
  (0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.Measure.dirac ()) (fun x => F n)
        fun x => F n') ∧
    4 / 5 ≤
      PhyslibColdAtoms.Scattering.visibility (MeasureTheory.Measure.dirac ()) (fun x => F n)
        fun x => F n'
```

Hypotheses:

- `hR : 0 < R`
- `hk : 0 < k`
- `h : k * R ≤ 1 / 2`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.packetTrialS`

CHSH for two selected branches with unresolved labels integrated over `ν`. Each detector
has efficiency `η` and returns `+1` for a missed atom.

```lean
def PhyslibColdAtoms.Scattering.packetTrialS.{u_1} {X : Type u_1} [MeasurableSpace X]
  (ν : MeasureTheory.Measure X) (u w : X → ℂ) (η α : ℝ) : ℝ
```

Definition:

```lean
noncomputable def packetTrialS {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (u w : X → ℂ) (η α : ℝ) : ℝ :=
  bellS (fun a b => trialCorr η η 1
    (packetTable ν (fun _ => splitter a) (fun _ => splitter b) u w))
    α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

### `PhyslibColdAtoms.Scattering.packetTrialS_phase`

A phase mismatch reduces the contribution of the detected pairs by its cosine.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_phase.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (hP : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (η α : ℝ) :
  PhyslibColdAtoms.Scattering.packetTrialS ν u w η α =
    η ^ 2 * PhyslibColdAtoms.Scattering.visibility ν u w *
        (2 * √2 * Real.cos (α - PhyslibColdAtoms.Scattering.branchPhase ν u w)) +
      2 * (1 - η) ^ 2
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `hP : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.packetTrialS_eq`

The detected pairs contribute `2√2 η² 𝒱` and the pairs missed on both sides contribute
`2(1 - η)²` when the first phase matches the phase of the overlap.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_eq.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u w : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hw : MeasureTheory.MemLp w 2 ν) (hP : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w)
  (η : ℝ) :
  PhyslibColdAtoms.Scattering.packetTrialS ν u w η (PhyslibColdAtoms.Scattering.branchPhase ν u w) =
    η ^ 2 * PhyslibColdAtoms.Scattering.visibility ν u w * (2 * √2) + 2 * (1 - η) ^ 2
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hw : MeasureTheory.MemLp w 2 ν`
- `hP : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u w`

### `PhyslibColdAtoms.Scattering.packetTrialS_dephased`

At 85% efficiency no retuning is needed when the branches differ only by phases
of at most a quarter radian. The in-phase part of the overlap retains at least `31/32`.

```lean
theorem PhyslibColdAtoms.Scattering.packetTrialS_dephased.{u_1} {X : Type u_1} [MeasurableSpace X]
  {ν : MeasureTheory.Measure X} {u : X → ℂ} (hu : MeasureTheory.MemLp u 2 ν)
  (hP : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u u) {θ : X → ℝ} (mθ : Measurable θ)
  (hθ : ∀ᵐ (x : X) ∂ν, |θ x| ≤ 1 / 4) :
  2 <
    PhyslibColdAtoms.Scattering.packetTrialS ν u
      (fun x => PhyslibQuantumMechanics.Bragg.ph (θ x) * u x) (17 / 20) 0
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 ν`
- `hP : 0 < PhyslibColdAtoms.Scattering.branchWeight ν u u`
- `mθ : Measurable θ`
- `hθ : ∀ᵐ (x : X) ∂ν, |θ x| ≤ 1 / 4`

### `PhyslibColdAtoms.Scattering.hardSphere_chsh_with_loss`

**A finite wave-number band** with all partial waves. At 95% detection efficiency and
matched phases, two distinct selected modes give `S > 2`.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_chsh_with_loss {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
  (h : k * R ≤ 1 / 2) {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1)
  (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  have F := (PhyslibColdAtoms.Scattering.hardSphere R ⋯).fullAmplitude k e;
  2 <
    PhyslibColdAtoms.Scattering.packetTrialS (MeasureTheory.Measure.dirac ()) (fun x => F n)
      (fun x => F n') (19 / 20)
      (PhyslibColdAtoms.Scattering.branchPhase (MeasureTheory.Measure.dirac ()) (fun x => F n)
        fun x => F n')
```

Hypotheses:

- `hR : 0 < R`
- `hk : 0 < k`
- `h : k * R ≤ 1 / 2`
- `he : ‖e‖ = 1`

### `PhyslibColdAtoms.Scattering.haloAxis`

One of the three coordinate axes as a direction on the halo.

```lean
def PhyslibColdAtoms.Scattering.haloAxis (i : Fin 3) : ↑PhyslibColdAtoms.Scattering.Direction
```

Definition:

```lean
noncomputable def haloAxis (i : Fin 3) : Direction :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ i, by
    rw [Metric.mem_sphere, dist_zero_right, OrthonormalBasis.norm_eq_one]⟩
```

### `PhyslibColdAtoms.Scattering.swapTransverse`

Reflection in the plane `x = y`.

```lean
def PhyslibColdAtoms.Scattering.swapTransverse :
  PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def swapTransverse : Space3 ≃ₗᵢ[ℝ] Space3 :=
  (ℝ ∙ ((haloAxis 0 : Space3) - (haloAxis 1 : Space3)))ᗮ.reflection
```

### `PhyslibColdAtoms.Scattering.transverse_caps`

The reflection exchanges the two caps without changing the measure of any selection.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_caps :
  have A := Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 0) (1 / 4);
  have B := Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 1) (1 / 4);
  Disjoint A B ∧
    PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse ⁻¹' B = A ∧
      MeasureTheory.MeasurePreserving
        (PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse)
        (PhyslibColdAtoms.Scattering.solidAngle.restrict A)
        (PhyslibColdAtoms.Scattering.solidAngle.restrict B)
```

### `PhyslibColdAtoms.Scattering.fullAmplitude_transverse`

Reflection fixes the beam and leaves every partial wave unchanged.

```lean
theorem PhyslibColdAtoms.Scattering.fullAmplitude_transverse (S : PhyslibColdAtoms.Scattering.ShortRange)
  (k : ℝ) :
  S.fullAmplitude k ↑(PhyslibColdAtoms.Scattering.haloAxis 2) ∘
      PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse =
    S.fullAmplitude k ↑(PhyslibColdAtoms.Scattering.haloAxis 2)
```

### `PhyslibColdAtoms.Scattering.hardSphere_transverse_flight`

**Flight with a frequency mismatch.** The prepared pair accumulates phases at rates `ω`
and `ω + δω n` in the modes paired by reflection. A quarter radian of relative drift across
each pair of modes is tolerable at 85% efficiency without changing the settings.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_transverse_flight (t ω : ℝ)
  {δω : ↑PhyslibColdAtoms.Scattering.Direction → ℝ} (hm : Measurable δω)
  (hd : ∀ n ∈ Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 0) (1 / 4), |t| * |δω n| ≤ 1 / 4) :
  have F :=
    (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯).fullAmplitude (1 / 2)
      ↑(PhyslibColdAtoms.Scattering.haloAxis 2);
  have ν :=
    PhyslibColdAtoms.Scattering.solidAngle.restrict
      (Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 0) (1 / 4));
  have u := fun n => PhyslibQuantumMechanics.Bragg.ph (-(t * ω)) * F n;
  have w := fun n =>
    PhyslibQuantumMechanics.Bragg.ph (-(t * (ω + δω n))) *
      F (PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse n);
  0 < PhyslibColdAtoms.Scattering.branchWeight ν u w ∧
    2 < PhyslibColdAtoms.Scattering.packetTrialS ν u w (17 / 20) 0
```

Hypotheses:

- `hm : Measurable δω`
- `hd : ∀ n ∈ Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 0) (1 / 4), |t| * |δω n| ≤ 1 / 4`

### `PhyslibColdAtoms.Scattering.hardSphere_transverse_free`

**Any free flight time.** With kinetic angular frequency `c ‖k‖²`, the reflected
wave vectors have the same energy. Time starts when the outgoing pair has been prepared.
This gives no bound on the time taken for scattering to settle.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_transverse_free (t c : ℝ) :
  have F :=
    (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯).fullAmplitude (1 / 2)
      ↑(PhyslibColdAtoms.Scattering.haloAxis 2);
  have ν :=
    PhyslibColdAtoms.Scattering.solidAngle.restrict
      (Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 0) (1 / 4));
  have G := fun n => PhyslibQuantumMechanics.Bragg.ph (-(t * (c * ‖(1 / 2) • ↑n‖ ^ 2))) * F n;
  0 <
      PhyslibColdAtoms.Scattering.branchWeight ν G
        (G ∘ PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse) ∧
    2 <
      PhyslibColdAtoms.Scattering.packetTrialS ν G
        (G ∘ PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse) (17 / 20)
        0
```

### `PhyslibColdAtoms.Scattering.hardSphere_transverse`

**Finite angular aperture and fixed settings.** For a unit hard sphere at `k = 1/2`, prepare
the pair in the two caps of `transverse_caps`. Under ideal reflected-mode mixing, unresolved
angle within the cap costs no contrast. Both positive weight and `S > 2` at 85% efficiency are
conclusions.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_transverse :
  have F :=
    (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯).fullAmplitude (1 / 2)
      ↑(PhyslibColdAtoms.Scattering.haloAxis 2);
  have ν :=
    PhyslibColdAtoms.Scattering.solidAngle.restrict
      (Metric.ball (PhyslibColdAtoms.Scattering.haloAxis 0) (1 / 4));
  0 <
      PhyslibColdAtoms.Scattering.branchWeight ν F
        (F ∘ PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse) ∧
    2 <
      PhyslibColdAtoms.Scattering.packetTrialS ν F
        (F ∘ PhyslibColdAtoms.Scattering.turn PhyslibColdAtoms.Scattering.swapTransverse) (17 / 20)
        0
```
