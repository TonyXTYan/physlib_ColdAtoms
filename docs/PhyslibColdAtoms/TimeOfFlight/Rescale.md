# Clouds that only change their scale

Module `PhyslibColdAtoms.TimeOfFlight.Rescale`, source [`PhyslibColdAtoms/TimeOfFlight/Rescale.lean`](../../../PhyslibColdAtoms/TimeOfFlight/Rescale.lean).

Two facts that the expansion of a cloud from a harmonic trap uses.

* `integral_rescale` : `∫ F(x₁/c₁, …) dx = c₁ ⋯ c_d ∫ F`; `integral_scaled`, `integral_sq_scaled` : a
  density of the form `n(x/c)/(c₁ ⋯ c_d)` holds as many atoms as `n`, and its mean square along axis
  `i` is `cᵢ²` times that of `n`.
* `growth ω t = √(1 + ω²t²)`, the factor by which a cloud without interactions grows along an axis
  with trap frequency `ω`, and its derivatives. `tendsto_growth_ratio` : the lengths `growth ωᵢ t / ωᵢ`
  along any two axes become equal.

## A. Rescaling the axes

### `PhyslibColdAtoms.TimeOfFlight.integral_rescale`

Rescaling each axis by its own factor.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_rescale {d : ℕ} {c : Fin d → ℝ} (hc : ∀ (i : Fin d), 0 < c i)
  (F : (Fin d → ℝ) → ℝ) :
  (∫ (x : Fin d → ℝ), F fun i => x i / c i) = (∏ i, c i) * ∫ (x : Fin d → ℝ), F x
```

Hypotheses:

- `hc : ∀ (i : Fin d), 0 < c i`

### `PhyslibColdAtoms.TimeOfFlight.integral_scaled`

A cloud that only changes its scale keeps its atoms.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_scaled {d : ℕ} {c : Fin d → ℝ} (hc : ∀ (i : Fin d), 0 < c i)
  (n : (Fin d → ℝ) → ℝ) :
  (∫ (x : Fin d → ℝ), (∏ i, c i)⁻¹ * n fun i => x i / c i) = ∫ (x : Fin d → ℝ), n x
```

Hypotheses:

- `hc : ∀ (i : Fin d), 0 < c i`

### `PhyslibColdAtoms.TimeOfFlight.integral_sq_scaled`

Its mean square along axis `i` grows by `cᵢ²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_sq_scaled {d : ℕ} {c : Fin d → ℝ}
  (hc : ∀ (i : Fin d), 0 < c i) (n : (Fin d → ℝ) → ℝ) (i : Fin d) :
  ∫ (x : Fin d → ℝ), x i ^ 2 * ((∏ i, c i)⁻¹ * n fun i => x i / c i) =
    c i ^ 2 * ∫ (x : Fin d → ℝ), x i ^ 2 * n x
```

Hypotheses:

- `hc : ∀ (i : Fin d), 0 < c i`

## B. Growth without interactions

### `PhyslibColdAtoms.TimeOfFlight.growth`

The factor `√(1 + ω²t²)`.

```lean
def PhyslibColdAtoms.TimeOfFlight.growth (ω t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def growth (ω t : ℝ) : ℝ := √(1 + ω ^ 2 * t ^ 2)
```

### `PhyslibColdAtoms.TimeOfFlight.growth_sq`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.growth_sq (ω t : ℝ) :
  PhyslibColdAtoms.TimeOfFlight.growth ω t ^ 2 = 1 + ω ^ 2 * t ^ 2
```

### `PhyslibColdAtoms.TimeOfFlight.growth_pos`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.growth_pos (ω t : ℝ) : 0 < PhyslibColdAtoms.TimeOfFlight.growth ω t
```

### `PhyslibColdAtoms.TimeOfFlight.growth_zero`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.growth_zero (ω : ℝ) : PhyslibColdAtoms.TimeOfFlight.growth ω 0 = 1
```

### `PhyslibColdAtoms.TimeOfFlight.hasDerivAt_growth`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.hasDerivAt_growth (ω t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.TimeOfFlight.growth ω)
    (ω ^ 2 * t / PhyslibColdAtoms.TimeOfFlight.growth ω t) t
```

### `PhyslibColdAtoms.TimeOfFlight.hasDerivAt_growth_speed`

`growth` obeys `b̈ = ω²/b³`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.hasDerivAt_growth_speed (ω t : ℝ) :
  HasDerivAt (fun t => ω ^ 2 * t / PhyslibColdAtoms.TimeOfFlight.growth ω t)
    (ω ^ 2 / PhyslibColdAtoms.TimeOfFlight.growth ω t ^ 3) t
```

### `PhyslibColdAtoms.TimeOfFlight.hasDerivAt_arctan`

`arctan(ωt)/ω` has the slope `1/b²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.hasDerivAt_arctan {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
  HasDerivAt (fun t => Real.arctan (ω * t) / ω) (1 / PhyslibColdAtoms.TimeOfFlight.growth ω t ^ 2) t
```

Hypotheses:

- `hω : ω ≠ 0`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_growth_ratio`

**Round in the end.** The lengths `growth ωᵢ t / ωᵢ` along two axes have a ratio that tends to
one, whatever the shape of the trap was.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_growth_ratio {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.TimeOfFlight.growth ω₁ t / ω₁ /
        (PhyslibColdAtoms.TimeOfFlight.growth ω₂ t / ω₂))
    Filter.atTop (nhds 1)
```

Hypotheses:

- `h₁ : 0 < ω₁`
- `h₂ : 0 < ω₂`
