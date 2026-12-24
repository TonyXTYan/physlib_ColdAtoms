# There is only one scattering wave

Module `PhyslibColdAtoms.Scattering.WaveUnique`, source [`PhyslibColdAtoms/Scattering/WaveUnique.lean`](../../../PhyslibColdAtoms/Scattering/WaveUnique.lean).

## Overview

A scattering wave solves `Δψ = (U - k²)ψ` beyond the core, `rψ` vanishes at the core, and far away it is
`e^{ik·x} + f(n)e^{ikr}/r` in every direction at once. Two such waves are the same. Their difference has
no plane wave left. Its projection on any `P_l` about any axis solves the radial equation and vanishes
at the core, so it is a multiple of the regular wave, which is a standing wave far away. The
difference only goes out, so the multiple is zero, and the projections leave nothing out.

## Key results

* `LongTail.IsScatteringWave` : what a scattering wave is.
* `LongTail.eq_zero_of_only_outgoing` : a wave that only goes out is zero.
* `LongTail.IsScatteringWave.unique` : there is at most one scattering wave.

## Hypotheses

The equation is asked for on average (`SolvesOnAverage`), which allows a potential that jumps. For no
core, `rψ → 0` at the centre rules out waves that start like `1/r`.

### `PhyslibColdAtoms.Scattering.LongTail.IsScatteringWave`

**A scattering wave** of the relative motion at wave number `k` for a beam along `e`, with the
amplitude `f(n)`. Beyond the core it is continuous and solves `Δψ = (U - k²)ψ` on average, `rψ`
vanishes at the core, and far away it is `e^{ik·x} + f(n)e^{ikr}/r` in every direction at once.

```lean
structure PhyslibColdAtoms.Scattering.LongTail.IsScatteringWave (L : PhyslibColdAtoms.Scattering.LongTail)
  (k : ℝ) (e : PhyslibColdAtoms.Scattering.Space3) (ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (f : ↑PhyslibColdAtoms.Scattering.Direction → ℂ) : Prop
```

Definition:

```lean
structure LongTail.IsScatteringWave (L : LongTail) (k : ℝ) (e : Space3) (ψ : Space3 → ℂ)
    (f : Direction → ℂ) : Prop where
  continuousOn : ContinuousOn ψ {x | L.core < ‖x‖}
  core : Tendsto (fun x => ‖x‖ * ‖ψ x‖) (comap norm (𝓝[>] L.core)) (𝓝 0)
  equation : SolvesOnAverage (L.coeff k) L.core ψ
  far : TendstoUniformly (fun (r : ℝ) (n : Direction) => r * Complex.exp (-(Complex.I * (k * r : ℝ))) *
    (ψ (r • (n : Space3)) - Complex.exp (Complex.I * (k * r * inner ℝ e (n : Space3) : ℝ)))) f atTop
```

### `PhyslibColdAtoms.Scattering.LongTail.radialSolution`

The regular partial wave as a solution of the radial equation.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.radialSolution {L : PhyslibColdAtoms.Scattering.LongTail}
  (l : ℕ) (k : ℝ) :
  PhyslibColdAtoms.Scattering.RadialSolution (fun r => ↑l * (↑l + 1) / r ^ 2 + L.coeff k r) L.core
    (L.radial l k) (L.radialSlope l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.radial_begins`

How the regular partial wave starts at the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.radial_begins {L : PhyslibColdAtoms.Scattering.LongTail}
  (l : ℕ) (k : ℝ) :
  Filter.Tendsto (L.radial l k) (nhdsWithin L.core (Set.Ioi L.core)) (nhds 0) ∧
    (∃ P, Filter.Tendsto (L.radialSlope l k) (nhdsWithin L.core (Set.Ioi L.core)) (nhds P)) ∧
      ∀ᶠ (r : ℝ) in nhdsWithin L.core (Set.Ioi L.core), 0 < L.radial l k r
```

### `PhyslibColdAtoms.Scattering.LongTail.continuous_shell`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_shell.{u_1}
  {L : PhyslibColdAtoms.Scattering.LongTail} {E : Type u_1} [NormedAddCommGroup E]
  {φ : PhyslibColdAtoms.Scattering.Space3 → E} (hc : ContinuousOn φ {x | L.core < ‖x‖}) {r : ℝ}
  (hr : L.core < r) : Continuous fun n => φ (r • ↑n)
```

Hypotheses:

- `hc : ContinuousOn φ {x | L.core < ‖x‖}`
- `hr : L.core < r`

### `PhyslibColdAtoms.Scattering.LongTail.eq_zero_of_only_outgoing`

**A wave without a beam is zero**: if `φ` solves the equation, `rφ` vanishes at the core and
`φ` only goes out far away, there is nothing.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eq_zero_of_only_outgoing
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  (hc : ContinuousOn φ {x | L.core < ‖x‖})
  (h0 :
    Filter.Tendsto (fun x => ‖x‖ * ‖φ x‖) (Filter.comap norm (nhdsWithin L.core (Set.Ioi L.core)))
      (nhds 0))
  (hs : PhyslibColdAtoms.Scattering.SolvesOnAverage (L.coeff k) L.core φ)
  (hf :
    TendstoUniformly (fun r n => ↑r * Complex.exp (-(Complex.I * ↑(k * r))) * φ (r • ↑n)) g
      Filter.atTop)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : L.core < ‖x‖) : φ x = 0
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hc : ContinuousOn φ {x | L.core < ‖x‖}`
- `h0 : Filter.Tendsto (fun x => ‖x‖ * ‖φ x‖) (Filter.comap norm (nhdsWithin L.core (Set.Ioi L.core))) (nhds 0)`
- `hs : PhyslibColdAtoms.Scattering.SolvesOnAverage (L.coeff k) L.core φ`
- `hf : TendstoUniformly (fun r n => ↑r * Complex.exp (-(Complex.I * ↑(k * r))) * φ (r • ↑n)) g Filter.atTop`
- `hx : L.core < ‖x‖`

### `PhyslibColdAtoms.Scattering.LongTail.IsScatteringWave.unique`

**There is at most one scattering wave**: two of them agree beyond the core, and so do their
amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsScatteringWave.unique
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k)
  {e : PhyslibColdAtoms.Scattering.Space3} {ψ₁ ψ₂ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {f₁ f₂ : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (h₁ : L.IsScatteringWave k e ψ₁ f₁)
  (h₂ : L.IsScatteringWave k e ψ₂ f₂) :
  (∀ (x : PhyslibColdAtoms.Scattering.Space3), L.core < ‖x‖ → ψ₁ x = ψ₂ x) ∧ f₁ = f₂
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `h₁ : L.IsScatteringWave k e ψ₁ f₁`
- `h₂ : L.IsScatteringWave k e ψ₂ f₂`
