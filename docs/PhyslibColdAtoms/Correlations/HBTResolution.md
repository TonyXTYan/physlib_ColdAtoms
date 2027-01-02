# Counting pairs with finite position resolution

Module `PhyslibColdAtoms.Correlations.HBTResolution`, source [`PhyslibColdAtoms/Correlations/HBTResolution.lean`](../../../PhyslibColdAtoms/Correlations/HBTResolution.lean).

## Overview

The measured correlation is the number of coincidences divided by the product of
the two single counts. Each detector samples the cloud with a weight equal to the
density times its position response. This weighting matters when the density varies
appreciably over a detector width.

For an ideal line shape `1 + ε exp(−r²/L²)`, take `ε = 1` for bunching and
`ε = −1` for antibunching. With a uniform density and equal Gaussian errors of
rms width σ, the measured width is `√(L² + 4σ²)`. The contrast falls by the
factor `L / √(L² + 4σ²)`. A cloud of finite Gaussian width also changes which
positions are most likely to have produced each count.

## Key results

* `measured_flat` gives the measured peak or dip on a uniform background.
* `contrast_lt_one` and `tendsto_measured_flat` give the strict contrast loss and ideal limit.
* `measured_flat_area` shows that the signed area above the baseline is unchanged.
* `measured_cloud` accounts for the spatial density in both singles and coincidences.
* `measured_released` derives both Gaussian widths from a released harmonic trap
  with Boltzmann weights.

## Hypotheses

Independent Gaussian position errors in one dimension, positive widths and positive
count scales. In the general formula the ideal pair correlation is an input.
The application to a trap takes the exchange law `1 + ε |g⁽¹⁾|²` and evaluates
the density and coherence using Boltzmann occupations at positive temperature.
Detector saturation, dead time and background counts are excluded.

### `PhyslibColdAtoms.Correlations.measuredG2`

Integrate the local pair rate and divide by the two singles. The weights include
the spatial density and detector response. The ratio describes counts for positive
integrated weights.

```lean
def PhyslibColdAtoms.Correlations.measuredG2 (f g : ℝ → ℝ) (C : ℝ → ℝ → ℝ) : ℝ
```

Definition:

```lean
def measuredG2 (f g : ℝ → ℝ) (C : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x, f x * ∫ y, g y * C x y) / ((∫ x, f x) * ∫ y, g y)
```

### `PhyslibColdAtoms.Correlations.measuredG2_scale`

Independent constant efficiencies cancel from the normalised pair rate.

```lean
theorem PhyslibColdAtoms.Correlations.measuredG2_scale {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (f g : ℝ → ℝ)
  (C : ℝ → ℝ → ℝ) :
  PhyslibColdAtoms.Correlations.measuredG2 (fun x => u * f x) (fun x => v * g x) C =
    PhyslibColdAtoms.Correlations.measuredG2 f g C
```

Hypotheses:

- `hu : 0 < u`
- `hv : 0 < v`

### `PhyslibColdAtoms.Correlations.gaussianG2`

Gaussian exchange term in the ideal normalised correlation.

```lean
def PhyslibColdAtoms.Correlations.gaussianG2 (ε L x y : ℝ) : ℝ
```

Definition:

```lean
def gaussianG2 (ε L x y : ℝ) : ℝ := 1 + ε * exp (-((x - y) ^ 2 / L ^ 2))
```

### `PhyslibColdAtoms.Correlations.contrast`

The factor by which the measured excess or deficit is reduced at zero separation.
The argument σ denotes the rms resolution of each detector.

```lean
def PhyslibColdAtoms.Correlations.contrast (L σ : ℝ) : ℝ
```

Definition:

```lean
def contrast (L σ : ℝ) : ℝ := L / √(L ^ 2 + 4 * σ ^ 2)
```

### `PhyslibColdAtoms.Correlations.contrast_lt_one`

A finite positive resolution preserves some of the contrast and loses some.

```lean
theorem PhyslibColdAtoms.Correlations.contrast_lt_one {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
  0 < PhyslibColdAtoms.Correlations.contrast L σ ∧ PhyslibColdAtoms.Correlations.contrast L σ < 1
```

Hypotheses:

- `hL : 0 < L`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.measured_flat`

**Uniform density.** The positive scales u and v include the density and
the two efficiencies.

```lean
theorem PhyslibColdAtoms.Correlations.measured_flat {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) {u v : ℝ}
  (hu : 0 < u) (hv : 0 < v) (ε a b : ℝ) :
  PhyslibColdAtoms.Correlations.measuredG2
      (fun x => u * PhyslibColdAtoms.Correlations.gaussianResponse σ a x)
      (fun y => v * PhyslibColdAtoms.Correlations.gaussianResponse σ b y)
      (PhyslibColdAtoms.Correlations.gaussianG2 ε L) =
    1 +
      ε *
        (PhyslibColdAtoms.Correlations.contrast L σ *
          Real.exp (-((a - b) ^ 2 / (L ^ 2 + 4 * σ ^ 2))))
```

Hypotheses:

- `hL : 0 < L`
- `hσ : 0 < σ`
- `hu : 0 < u`
- `hv : 0 < v`

### `PhyslibColdAtoms.Correlations.measured_flat_area`

Integrating the excess above one over detector separation gives the same
signed area at every resolution. For antibunching this area is negative.

```lean
theorem PhyslibColdAtoms.Correlations.measured_flat_area {L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) {u v : ℝ}
  (hu : 0 < u) (hv : 0 < v) (ε b : ℝ) :
  ∫ (a : ℝ),
      PhyslibColdAtoms.Correlations.measuredG2
          (fun x => u * PhyslibColdAtoms.Correlations.gaussianResponse σ a x)
          (fun y => v * PhyslibColdAtoms.Correlations.gaussianResponse σ b y)
          (PhyslibColdAtoms.Correlations.gaussianG2 ε L) -
        1 =
    ε * (√Real.pi * L)
```

Hypotheses:

- `hL : 0 < L`
- `hσ : 0 < σ`
- `hu : 0 < u`
- `hv : 0 < v`

### `PhyslibColdAtoms.Correlations.tendsto_measured_flat`

A point detector is the limit from strictly positive resolutions.

```lean
theorem PhyslibColdAtoms.Correlations.tendsto_measured_flat {L : ℝ} (hL : 0 < L) {u v : ℝ} (hu : 0 < u)
  (hv : 0 < v) (ε a b : ℝ) :
  Filter.Tendsto
    (fun σ =>
      PhyslibColdAtoms.Correlations.measuredG2
        (fun x => u * PhyslibColdAtoms.Correlations.gaussianResponse σ a x)
        (fun y => v * PhyslibColdAtoms.Correlations.gaussianResponse σ b y)
        (PhyslibColdAtoms.Correlations.gaussianG2 ε L))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (PhyslibColdAtoms.Correlations.gaussianG2 ε L a b))
```

Hypotheses:

- `hL : 0 < L`
- `hu : 0 < u`
- `hv : 0 < v`

## A cloud with a Gaussian density

### `PhyslibColdAtoms.Correlations.positionFactor`

The mean position of an atom seen at a is a times this factor for a centred
Gaussian cloud of rms size s and detector resolution σ.

```lean
def PhyslibColdAtoms.Correlations.positionFactor (s σ : ℝ) : ℝ
```

Definition:

```lean
def positionFactor (s σ : ℝ) : ℝ := s ^ 2 / (s ^ 2 + σ ^ 2)
```

### `PhyslibColdAtoms.Correlations.conditionalWidth`

Width of the position distribution conditional on one count.

```lean
def PhyslibColdAtoms.Correlations.conditionalWidth (s σ : ℝ) : ℝ
```

Definition:

```lean
def conditionalWidth (s σ : ℝ) : ℝ := √(positionFactor s σ * σ ^ 2)
```

### `PhyslibColdAtoms.Correlations.positionFactor_mem`

The conditional mean lies closer to the cloud centre for every nonzero readout.

```lean
theorem PhyslibColdAtoms.Correlations.positionFactor_mem {σ s : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
  PhyslibColdAtoms.Correlations.positionFactor s σ ∈ Set.Ioo 0 1
```

Hypotheses:

- `hs : 0 < s`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.conditionalWidth_pos`

The distribution of true positions has positive width.

```lean
theorem PhyslibColdAtoms.Correlations.conditionalWidth_pos {σ s : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
  0 < PhyslibColdAtoms.Correlations.conditionalWidth s σ
```

Hypotheses:

- `hs : 0 < s`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.cloudWeight`

Contribution from true position x to a count registered at a. The density is
normalised to one at the centre of the cloud.

```lean
def PhyslibColdAtoms.Correlations.cloudWeight (s σ a x : ℝ) : ℝ
```

Definition:

```lean
def cloudWeight (s σ a x : ℝ) : ℝ :=
  exp (-(x ^ 2 / (2 * s ^ 2))) * gaussianResponse σ a x
```

### `PhyslibColdAtoms.Correlations.cloudCount`

Count profile after averaging over the position error.

```lean
def PhyslibColdAtoms.Correlations.cloudCount (s σ a : ℝ) : ℝ
```

Definition:

```lean
def cloudCount (s σ a : ℝ) : ℝ :=
  conditionalWidth s σ / σ * exp (-(a ^ 2 / (2 * (s ^ 2 + σ ^ 2))))
```

### `PhyslibColdAtoms.Correlations.cloudCount_pos`

A Gaussian cloud gives a positive count rate at every detector position.

```lean
theorem PhyslibColdAtoms.Correlations.cloudCount_pos {σ s : ℝ} (hs : 0 < s) (hσ : 0 < σ) (a : ℝ) :
  0 < PhyslibColdAtoms.Correlations.cloudCount s σ a
```

Hypotheses:

- `hs : 0 < s`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.cloudWeight_eq`

Conditioning on a readout at a narrows the position distribution and moves
its centre towards the centre of the cloud.

```lean
theorem PhyslibColdAtoms.Correlations.cloudWeight_eq {σ s : ℝ} (hs : 0 < s) (hσ : 0 < σ) (a x : ℝ) :
  PhyslibColdAtoms.Correlations.cloudWeight s σ a x =
    PhyslibColdAtoms.Correlations.cloudCount s σ a *
      PhyslibColdAtoms.Correlations.gaussianResponse
        (PhyslibColdAtoms.Correlations.conditionalWidth s σ)
        (PhyslibColdAtoms.Correlations.positionFactor s σ * a) x
```

Hypotheses:

- `hs : 0 < s`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.integral_cloudWeight`

The singles in the denominator are positive, even in the wings.

```lean
theorem PhyslibColdAtoms.Correlations.integral_cloudWeight {σ s : ℝ} (hs : 0 < s) (hσ : 0 < σ) (a : ℝ) :
  ∫ (x : ℝ), PhyslibColdAtoms.Correlations.cloudWeight s σ a x =
    PhyslibColdAtoms.Correlations.cloudCount s σ a
```

Hypotheses:

- `hs : 0 < s`
- `hσ : 0 < σ`

### `PhyslibColdAtoms.Correlations.measured_cloud`

**Finite cloud.** Use the conditional width in the contrast, and the separation
of the two conditional means in the Gaussian. Both density factors are included
in the numerator and in the normalisation.

```lean
theorem PhyslibColdAtoms.Correlations.measured_cloud {L σ s : ℝ} (hL : 0 < L) (hs : 0 < s) (hσ : 0 < σ)
  (ε a b : ℝ) :
  have q := PhyslibColdAtoms.Correlations.positionFactor s σ;
  have w := PhyslibColdAtoms.Correlations.conditionalWidth s σ;
  PhyslibColdAtoms.Correlations.measuredG2 (PhyslibColdAtoms.Correlations.cloudWeight s σ a)
      (PhyslibColdAtoms.Correlations.cloudWeight s σ b)
      (PhyslibColdAtoms.Correlations.gaussianG2 ε L) =
    1 +
      ε *
        (PhyslibColdAtoms.Correlations.contrast L w *
          Real.exp (-((q * (a - b)) ^ 2 / (L ^ 2 + 4 * w ^ 2))))
```

Hypotheses:

- `hL : 0 < L`
- `hs : 0 < s`
- `hσ : 0 < σ`

## A released harmonic trap on a line

### `PhyslibColdAtoms.Correlations.releasedSize`

Root mean square size of the cloud at detection for Boltzmann occupations.

```lean
def PhyslibColdAtoms.Correlations.releasedSize (T : PhyslibColdAtoms.HarmonicTrap 1) (kT t : ℝ) : ℝ
```

Definition:

```lean
def releasedSize (T : HarmonicTrap 1) (kT t : ℝ) : ℝ :=
  growth (T.ω 0) t * sourceSize T kT 0
```

### `PhyslibColdAtoms.Correlations.releasedWeight`

Mean count density at a true position x for an atom registered at a.
The sum is over every oscillator level.

```lean
def PhyslibColdAtoms.Correlations.releasedWeight (T : PhyslibColdAtoms.HarmonicTrap 1)
  (kT z t σ a x : ℝ) : ℝ
```

Definition:

```lean
def releasedWeight (T : HarmonicTrap 1) (kT z t σ a x : ℝ) : ℝ :=
  modeDensInf (levelFactor T kT z) (fun n r => released T n r t) (fun _ => x) *
    gaussianResponse σ a x
```

### `PhyslibColdAtoms.Correlations.measured_released`

Apply the exchange law to the coherence of the released gas. Both the
density weighting and the coherence length are determined by the trap, the
temperature and the time of flight. The overall occupation scale z cancels.

```lean
theorem PhyslibColdAtoms.Correlations.measured_released {σ : ℝ} {T : PhyslibColdAtoms.HarmonicTrap 1}
  {kT z : ℝ} (t : ℝ) (hT : 0 < kT) (hz : 0 < z) (hσ : 0 < σ) (ε a b : ℝ) :
  have L := PhyslibColdAtoms.Correlations.hbtLength T kT t 0;
  have s := PhyslibColdAtoms.Correlations.releasedSize T kT t;
  have q := PhyslibColdAtoms.Correlations.positionFactor s σ;
  have w := PhyslibColdAtoms.Correlations.conditionalWidth s σ;
  (PhyslibColdAtoms.Correlations.measuredG2
      (PhyslibColdAtoms.Correlations.releasedWeight T kT z t σ a)
      (PhyslibColdAtoms.Correlations.releasedWeight T kT z t σ b) fun x y =>
      1 +
        ε *
          ‖PhyslibQuantumMechanics.ManyParticles.modeG1Inf
                (PhyslibColdAtoms.Correlations.levelFactor T kT z)
                (fun n r => PhyslibColdAtoms.TimeOfFlight.released T n r t) (fun x_1 => x) fun x =>
                y‖ ^
            2) =
    1 +
      ε *
        (PhyslibColdAtoms.Correlations.contrast L w *
          Real.exp (-((q * (a - b)) ^ 2 / (L ^ 2 + 4 * w ^ 2))))
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`
- `hσ : 0 < σ`
