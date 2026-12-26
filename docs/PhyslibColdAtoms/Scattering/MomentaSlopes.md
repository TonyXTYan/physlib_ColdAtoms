# The final momenta of a smooth beam are smooth

Module `PhyslibColdAtoms.Scattering.MomentaSlopes`, source [`PhyslibColdAtoms/Scattering/MomentaSlopes.lean`](../../../PhyslibColdAtoms/Scattering/MomentaSlopes.lean).

## Overview

The momenta after a collision are those of the beam plus the scattered atoms, a sum over all partial waves of the amplitude `f_l`
times what the beam holds of the angular momentum `l`. If the beam has two bounded slopes along each ray from the origin, every
term has them. The bounds of `HighAmplitude` make the sum converge with its slopes. So the final momenta are as smooth as the beam,
which `SettlingRate` asks for: how fast a collision settles then follows from the beam alone.

## Key results

* `LongTail.exists_amplitude_slopes` : the bounds of `f_l`, `f_l'` and `f_l''` for all `l` at once.
* `LongTail.exists_outMomenta_rayBounds` : **two bounded slopes of the beam give two bounded slopes of the final momenta**.
* `LongTail.exists_settling_rate_of_beam` : **how fast a collision settles, from the beam alone**.
* `LongTail.exists_settling_rate_of_beam_add` : the same for a beam that comes close to such a packet.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on. The beam has wave numbers from `k₁ > 0` to `k₂` and two
bounded slopes along each ray. No slope across the rays is needed. The constants are shown to exist. They aren't worked out as numbers.

## A. What the beam holds of an angular momentum

### `PhyslibColdAtoms.Scattering.integral_abs_legendre_le`

The mean size of `P_l` over the directions falls like `1/√(2l+1)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_abs_legendre_le (l : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
      |PhyslibColdAtoms.Scattering.legendre l
          (inner ℝ ↑e ↑n)| ∂PhyslibColdAtoms.Scattering.solidAngle ≤
    4 * Real.pi / √(2 * ↑l + 1)
```

### `PhyslibColdAtoms.Scattering.beamPart`

What the beam holds of the angular momentum `l`, in the direction `n` and at the wave number `k`.

```lean
def PhyslibColdAtoms.Scattering.beamPart (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (l : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def beamPart (φ : Space3 → ℂ) (l : ℕ) (n : Direction) (k : ℝ) : ℂ :=
  ∫ e : Direction, φ (k • (e : Space3)) * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ) ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.beamPart_slopes`

**Its two slopes in the wave number.**

```lean
theorem PhyslibColdAtoms.Scattering.beamPart_slopes {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M : ℝ}
  (hc : Continuous φ) (hφ : PhyslibColdAtoms.Scattering.RayBounds M φ) (l : ℕ)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) (k : ℝ) :
  PhyslibColdAtoms.Scattering.SlopesLe (PhyslibColdAtoms.Scattering.beamPart φ l n) k
    (M * (4 * Real.pi / √(2 * ↑l + 1))) 1
```

Hypotheses:

- `hc : Continuous φ`
- `hφ : PhyslibColdAtoms.Scattering.RayBounds M φ`

### `PhyslibColdAtoms.Scattering.SlopesLe.comp_neg`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.comp_neg.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : ℝ → F} {k b L : ℝ} (hf : PhyslibColdAtoms.Scattering.SlopesLe f (-k) b L) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun r => f (-r)) k b L
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f (-k) b L`

### `PhyslibColdAtoms.Scattering.rayBounds_of_pos`

A packet that is smooth along the rays outside the origin has two bounded slopes on all of each ray.

```lean
theorem PhyslibColdAtoms.Scattering.rayBounds_of_pos {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {k₁ k₂ M : ℝ} (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hs :
    ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction) (k : ℝ),
      0 < k → PhyslibColdAtoms.Scattering.SlopesLe (fun r => θ (r • ↑n)) k M 1) :
  PhyslibColdAtoms.Scattering.RayBounds M θ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hs : ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction) (k : ℝ), 0 < k → PhyslibColdAtoms.Scattering.SlopesLe (fun r => θ (r • ↑n)) k M 1`

## B. All partial amplitudes

### `PhyslibColdAtoms.Scattering.continuousAt_slopes`

The slopes of a function with two continuous slopes are continuous.

```lean
theorem PhyslibColdAtoms.Scattering.continuousAt_slopes.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : ℝ → F} {k : ℝ} (hf : ContDiffAt ℝ 2 f k) :
  ContinuousAt (deriv f) k ∧ ContinuousAt (deriv (deriv f)) k
```

Hypotheses:

- `hf : ContDiffAt ℝ 2 f k`

### `PhyslibColdAtoms.Scattering.LongTail.exists_amplitude_slopes`

**All partial amplitudes and their two slopes** are at most `C/(l+1)²`, for a range of wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_amplitude_slopes
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ (l : ℕ),
        ∀ k ∈ Set.Icc k₁ k₂,
          PhyslibColdAtoms.Scattering.SlopesLe (L.partialAmplitude l) k (C / (↑l + 1) ^ 2) 1
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk : k₁ ≤ k₂`

## C. The final momenta

### `PhyslibColdAtoms.Scattering.LongTail.summable_partWeights`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.summable_partWeights :
  Summable fun l => √(2 * ↑l + 1) / (↑l + 1) ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.outTerm`

One term of the scattered momenta.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outTerm (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (n : ↑PhyslibColdAtoms.Scattering.Direction) (l : ℕ)
  (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def outTerm (L : LongTail) (φ : Space3 → ℂ) (n : Direction) (l : ℕ) (k : ℝ) : ℂ :=
  L.partialAmplitude l k * (((2 * l + 1 : ℝ) : ℂ) * beamPart φ l n k)
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_eq_tsum`

The scattered momenta as the sum of their partial waves.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredMomenta_eq_tsum
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hc : Continuous φ) {F : ℝ} (hF : ∀ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ≤ F)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) {k : ℝ} (hk : 0 < k) :
  L.scatteredMomenta φ (k • ↑n) = Complex.I * ↑k / (2 * ↑Real.pi) * ∑' (l : ℕ), L.outTerm φ n l k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : Continuous φ`
- `hF : ∀ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ K‖ ≤ F`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.exists_outMomenta_rayBounds`

**The final momenta are as smooth as the beam**: two bounded slopes along each ray of the beam give two bounded slopes of the final
momenta, with a factor that depends only on the potential and the range of the wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_outMomenta_rayBounds
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M : ℝ},
        PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ →
          PhyslibColdAtoms.Scattering.RayBounds M φ →
            PhyslibColdAtoms.Scattering.RayBounds (C * M) (L.outMomenta φ)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

## D. How fast the collision of a beam settles

### `PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate_of_beam`

**How fast a collision settles, from the beam alone.** `M` bounds the amplitude of the incoming beam and its two slopes along each ray. At
the time `t` the momenta are within `C M/t` of the final ones.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate_of_beam
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {c : ℝ} (hc : 0 < c) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ}
        (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ),
        PhyslibColdAtoms.Scattering.RayBounds M φ →
          0 < t →
            ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t
                    (MeasureTheory.MemLp.toLp φ ⋯) -
                  MeasureTheory.MemLp.toLp (L.outMomenta φ) ⋯‖ ≤
              C * M / t
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate_of_beam_add`

The same for every beam `f`, with how far it is from such a packet.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_settling_rate_of_beam_add
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {c : ℝ} (hc : 0 < c) (k₁ k₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ}
        (f : PhyslibColdAtoms.Scattering.SquareIntegrable)
        (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ),
        PhyslibColdAtoms.Scattering.RayBounds M φ →
          0 < t →
            ‖PhyslibColdAtoms.Scattering.LongTail.settled hR hD hc t f -
                  (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f‖ ≤
              C * M / t + 2 * ‖f - MeasureTheory.MemLp.toLp φ ⋯‖
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
