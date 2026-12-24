# The scattering wave of two atoms in space

Module `PhyslibColdAtoms.Scattering.WaveInSpace`, source [`PhyslibColdAtoms/Scattering/WaveInSpace.lean`](../../../PhyslibColdAtoms/Scattering/WaveInSpace.lean).

## Overview

`HigherWaves` and `TailAllWaves` add up the partial amplitudes `f_l`. Here the partial waves
themselves are added up in space,

`ψ(x) = Σ_l (2l+1) i^l u_l(r)/((A_l - iB_l) kr) P_l(cos ϑ)`,

with `A_l ŝ_l + B_l ĉ_l` the form of `u_l` far away. For any bounded potential, hard core included,
with `|U| ≤ D/r⁶` from some distance on, and at any energy, the series converges and `ψ` solves
`Δψ = (U - k²)ψ`. No condition on the low waves is needed. `WaveFarAway` shows that `ψ` is the plane
wave plus an outgoing one.

## Key results

* `LongTail.waveInSpace` : the wave.
* `LongTail.waveInSpace_core` : it is zero at the surface of a hard core.
* `LongTail.laplacian_waveInSpace` : it solves the equation of the relative motion.

## Hypotheses

The equation is shown at every point outside the core where the potential is continuous, except at
the centre `x = 0` when there is no core.

## A. From the radial functions to `u/r`

### `PhyslibColdAtoms.Scattering.TailWave.exists_boundedLip`

`u/r` and its slope are bounded with a Lipschitz constant, in terms of a bound on `u` and `u'`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.exists_boundedLip {U : ℝ → ℝ} {k a b W : ℝ} (ha : 0 < a)
  (hab : a ≤ b) (hW : ∀ (r : ℝ), |U r - k ^ 2| ≤ W) :
  ∃ C,
    0 ≤ C ∧
      ∀ (l : ℕ) (u p : ℝ → ℝ) (Q : ℝ),
        PhyslibColdAtoms.Scattering.TailWave U l k a u p →
          0 ≤ Q →
            (∀ r ∈ Set.Icc a b, |u r| ≤ Q ∧ |p r| ≤ Q) →
              PhyslibColdAtoms.Scattering.BoundedLip (Set.Ioo a b) (fun r => u r / r)
                  (C * (↑l + 1) ^ 2 * Q) ∧
                PhyslibColdAtoms.Scattering.BoundedLip (Set.Ioo a b)
                  (fun r => p r / r - u r / r ^ 2) (C * (↑l + 1) ^ 2 * Q)
```

Hypotheses:

- `ha : 0 < a`
- `hab : a ≤ b`
- `hW : ∀ (r : ℝ), |U r - k ^ 2| ≤ W`

## B. The wave

### `PhyslibColdAtoms.Scattering.LongTail.farFactor`

The factor `A_l - iB_l` far away, by which the wave is divided so that its incoming part is that
of the plane wave.

```lean
def PhyslibColdAtoms.Scattering.LongTail.farFactor (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def farFactor (l : ℕ) (k : ℝ) : ℂ := L.farSin l k - Complex.I * L.farCos l k
```

### `PhyslibColdAtoms.Scattering.LongTail.norm_farFactor`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_farFactor (L : PhyslibColdAtoms.Scattering.LongTail)
  (l : ℕ) (k : ℝ) : ‖L.farFactor l k‖ = L.farNorm l k
```

### `PhyslibColdAtoms.Scattering.LongTail.spaceTerm`

One term of the wave in space, `(2l+1) i^l u_l(r)/((A_l - iB_l) kr) P_l(cos ϑ)`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.spaceTerm (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e : PhyslibColdAtoms.Scattering.Space3) (l : ℕ) (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def spaceTerm (k : ℝ) (e : Space3) (l : ℕ) (x : Space3) : ℂ :=
  (2 * l + 1) * Complex.I ^ l / L.farFactor l k *
    (L.radial l k ‖x‖ / (k * ‖x‖) * legendre l (cosAngle e x) : ℝ)
```

### `PhyslibColdAtoms.Scattering.LongTail.waveInSpace`

**The wave of the relative motion** at wave number `k` for a beam along `e`: the series of all
partial waves in space.

```lean
def PhyslibColdAtoms.Scattering.LongTail.waveInSpace (L : PhyslibColdAtoms.Scattering.LongTail) (k : ℝ)
  (e x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def waveInSpace (k : ℝ) (e x : Space3) : ℂ := ∑' l, L.spaceTerm k e l x
```

### `PhyslibColdAtoms.Scattering.LongTail.waveInSpace_core`

At the surface of a hard core the wave is zero.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.waveInSpace_core (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3) (hc : L.core ≠ 0)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : ‖x‖ = L.core) : L.waveInSpace k e x = 0
```

Hypotheses:

- `hc : L.core ≠ 0`
- `hx : ‖x‖ = L.core`

### `PhyslibColdAtoms.Scattering.LongTail.exists_tail_const`

One constant for the tail from the core on.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_tail_const {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) :
  ∃ D', ∀ (r : ℝ), L.core < r → |L.U r| ≤ D' / r ^ 6
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.farNorm_pos`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.farNorm_pos {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  0 < L.farNorm l k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.farFactor_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.farFactor_ne_zero {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  L.farFactor l k ≠ 0
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.exists_sizes`

**Sizes for every wave near a given distance**, with a convergent sum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_sizes {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {a b : ℝ}
  (ha : L.core < a) (hab : a ≤ b) :
  ∃ Q,
    (∀ (l : ℕ), 0 ≤ Q l) ∧
      (∀ (l : ℕ),
          ∀ r ∈ Set.Icc a b,
            |L.radial l k r| ≤ Q l * L.farNorm l k ∧ |L.radialSlope l k r| ≤ Q l * L.farNorm l k) ∧
        Summable fun l => (↑l + 1) ^ 7 * Q l
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `ha : L.core < a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.laplacian_waveInSpace`

**The sum of all partial waves solves the equation of the relative motion**, `Δψ = (U - k²)ψ`,
at every point outside the core, apart from the centre, where the potential is continuous. There is
no condition on the energy or on the depth of the potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.laplacian_waveInSpace
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) {x : PhyslibColdAtoms.Scattering.Space3}
  (hx : x ≠ 0) (hcx : L.core < ‖x‖) (hc : ContinuousAt L.U ‖x‖) :
  PhyslibColdAtoms.Scattering.TwiceDiffAt (L.waveInSpace k e) x ∧
    Laplacian.laplacian (L.waveInSpace k e) x = ↑(L.coeff k ‖x‖) * L.waveInSpace k e x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `he : ‖e‖ = 1`
- `hx : x ≠ 0`
- `hcx : L.core < ‖x‖`
- `hc : ContinuousAt L.U ‖x‖`
