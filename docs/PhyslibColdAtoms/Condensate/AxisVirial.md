# The balance of forces in a trapped condensate, axis by axis

Module `PhyslibColdAtoms.Condensate.AxisVirial`, source [`PhyslibColdAtoms/Condensate/AxisVirial.lean`](../../../PhyslibColdAtoms/Condensate/AxisVirial.lean).

A state `φ` of lowest Gross-Pitaevskii energy at fixed number of atoms in a harmonic trap obeys, along
each axis `i`,

* `axis_virial` : `2 Tᵢ + I = m ωᵢ² ∫ xᵢ² |φ|²`, with `Tᵢ` the kinetic energy along the axis and `I` the
  interaction energy. Stretching the cloud along one axis cannot lower its energy.
* `axis_rest` : `∫ xᵢ jᵢ = 0`: no current runs outward. Setting the cloud into motion with a velocity
  proportional to `xᵢ` cannot lower its energy either.

Neither uses the Gross-Pitaevskii equation or a second derivative of `φ`; both compare `φ` with other
states. That a state of lowest energy exists is assumed, as in `Condensate/GrossPitaevskii`.

## A. Rescaled functions are integrable

### `PhyslibColdAtoms.ThomasFermi.integrable_rescale`

```lean
theorem PhyslibColdAtoms.ThomasFermi.integrable_rescale {c : Fin 3 → ℝ} (hc : ∀ (i : Fin 3), 0 < c i)
  {F : (Fin 3 → ℝ) → ℝ} (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  MeasureTheory.Integrable (fun x => F fun i => x i / c i) MeasureTheory.volume
```

Hypotheses:

- `hc : ∀ (i : Fin 3), 0 < c i`
- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

## B. The energy, axis by axis

### `PhyslibColdAtoms.ThomasFermi.IsWave.integrable_partialD`

```lean
theorem PhyslibColdAtoms.ThomasFermi.IsWave.integrable_partialD {T : PhyslibColdAtoms.HarmonicTrap 3}
  {N : ℝ} {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) :
  MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.ManyAtoms.partialD i φ x‖ ^ 2)
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.IsWave.integrable_sq`

```lean
theorem PhyslibColdAtoms.ThomasFermi.IsWave.integrable_sq {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) :
  MeasureTheory.Integrable (fun x => x i ^ 2 * ‖φ x‖ ^ 2) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.IsWave.integrable_outflow`

```lean
theorem PhyslibColdAtoms.ThomasFermi.IsWave.integrable_outflow {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) :
  MeasureTheory.Integrable
    (fun x => x i * inner ℝ (Complex.I * φ x) (PhyslibColdAtoms.ManyAtoms.partialD i φ x))
    MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.IsWave.gpEnergy_axes`

`𝓔 = ∑ Tᵢ + ∑ ½mωᵢ² ∫ xᵢ²|φ|² + I`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.IsWave.gpEnergy_axes {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (g : ℝ) :
  PhyslibColdAtoms.ManyAtoms.gpEnergy T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ =
    ∑ i, PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m φ i +
        ∑ i, T.m / 2 * T.ω i ^ 2 * PhyslibColdAtoms.GrossPitaevskii.meanSquare φ i +
      PhyslibColdAtoms.GrossPitaevskii.interaction g φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

## C. Stretching along one axis

### `PhyslibColdAtoms.ThomasFermi.oneAxis`

`l` along axis `i` and one along the others.

```lean
def PhyslibColdAtoms.ThomasFermi.oneAxis (i : Fin 3) (l : ℝ) (k : Fin 3) : ℝ
```

Definition:

```lean
noncomputable def oneAxis (i : Fin 3) (l : ℝ) (k : Fin 3) : ℝ := if k = i then l else 1
```

### `PhyslibColdAtoms.ThomasFermi.oneAxis_pos`

```lean
theorem PhyslibColdAtoms.ThomasFermi.oneAxis_pos (i : Fin 3) {l : ℝ} (hl : 0 < l) (k : Fin 3) :
  0 < PhyslibColdAtoms.ThomasFermi.oneAxis i l k
```

Hypotheses:

- `hl : 0 < l`

### `PhyslibColdAtoms.ThomasFermi.prod_oneAxis`

```lean
theorem PhyslibColdAtoms.ThomasFermi.prod_oneAxis (i : Fin 3) (l : ℝ) :
  ∏ k, PhyslibColdAtoms.ThomasFermi.oneAxis i l k = l
```

### `PhyslibColdAtoms.ThomasFermi.stretched`

The cloud stretched by `l` along axis `i`, with the same number of atoms.

```lean
def PhyslibColdAtoms.ThomasFermi.stretched (φ : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (l : ℝ) (x : Fin 3 → ℝ) : ℂ
```

Definition:

```lean
noncomputable def stretched (φ : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (l : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  √l⁻¹ • φ fun k => x k / oneAxis i l k
```

### `PhyslibColdAtoms.ThomasFermi.partialD_stretched`

```lean
theorem PhyslibColdAtoms.ThomasFermi.partialD_stretched {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) {l : ℝ}
  (a : Fin 3) (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ThomasFermi.stretched φ i l) x =
    √l⁻¹ •
      (PhyslibColdAtoms.ThomasFermi.oneAxis i l a)⁻¹ •
        PhyslibColdAtoms.ManyAtoms.partialD a φ fun k =>
          x k / PhyslibColdAtoms.ThomasFermi.oneAxis i l k
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.stretched_facts`

The stretched cloud is a wave of as many atoms, and its energies are known.

```lean
theorem PhyslibColdAtoms.ThomasFermi.stretched_facts {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) {l : ℝ}
  (hl : 0 < l) (g : ℝ) :
  PhyslibColdAtoms.ThomasFermi.IsWave T N (PhyslibColdAtoms.ThomasFermi.stretched φ i l) ∧
    (∀ (a : Fin 3),
        PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m
            (PhyslibColdAtoms.ThomasFermi.stretched φ i l) a =
          (PhyslibColdAtoms.ThomasFermi.oneAxis i l a)⁻¹ ^ 2 *
            PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m φ a) ∧
      (∀ (a : Fin 3),
          PhyslibColdAtoms.GrossPitaevskii.meanSquare (PhyslibColdAtoms.ThomasFermi.stretched φ i l)
              a =
            PhyslibColdAtoms.ThomasFermi.oneAxis i l a ^ 2 *
              PhyslibColdAtoms.GrossPitaevskii.meanSquare φ a) ∧
        PhyslibColdAtoms.GrossPitaevskii.interaction g
            (PhyslibColdAtoms.ThomasFermi.stretched φ i l) =
          l⁻¹ * PhyslibColdAtoms.GrossPitaevskii.interaction g φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`
- `hl : 0 < l`

### `PhyslibColdAtoms.ThomasFermi.axis_virial`

**Balance of forces along each axis**, `2Tᵢ + I = mωᵢ² ∫ xᵢ²|φ|²`, for a state of lowest energy.

```lean
theorem PhyslibColdAtoms.ThomasFermi.axis_virial {T : PhyslibColdAtoms.HarmonicTrap 3} {g N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ)
  (hmin :
    PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ)
  (i : Fin 3) :
  2 * PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m φ i +
      PhyslibColdAtoms.GrossPitaevskii.interaction g φ =
    T.m * T.ω i ^ 2 * PhyslibColdAtoms.GrossPitaevskii.meanSquare φ i
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`
- `hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ`

## D. Setting the cloud into motion

### `PhyslibColdAtoms.ThomasFermi.kicked`

The cloud with the velocity `(2ħ/m) s xᵢ` along axis `i`.

```lean
def PhyslibColdAtoms.ThomasFermi.kicked (φ : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (s : ℝ) (x : Fin 3 → ℝ) : ℂ
```

Definition:

```lean
noncomputable def kicked (φ : (Fin 3 → ℝ) → ℂ) (i : Fin 3) (s : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (((s * x i ^ 2 : ℝ) : ℂ) * I) * φ x
```

### `PhyslibColdAtoms.ThomasFermi.norm_kicked`

```lean
theorem PhyslibColdAtoms.ThomasFermi.norm_kicked {φ : (Fin 3 → ℝ) → ℂ} (i : Fin 3) (s : ℝ) (x : Fin 3 → ℝ) :
  ‖PhyslibColdAtoms.ThomasFermi.kicked φ i s x‖ = ‖φ x‖
```

### `PhyslibColdAtoms.ThomasFermi.partialD_kicked`

```lean
theorem PhyslibColdAtoms.ThomasFermi.partialD_kicked {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) (s : ℝ)
  (a : Fin 3) (x : Fin 3 → ℝ) :
  PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ThomasFermi.kicked φ i s) x =
    Complex.exp (↑(s * x i ^ 2) * Complex.I) *
      (PhyslibColdAtoms.ManyAtoms.partialD a φ x +
        ((if i = a then 1 else 0) * (2 * s * x i)) • (Complex.I * φ x))
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.kicked_facts`

The kick changes the kinetic energy along axis `i` and nothing else.

```lean
theorem PhyslibColdAtoms.ThomasFermi.kicked_facts {T : PhyslibColdAtoms.HarmonicTrap 3} {N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ) (i : Fin 3) (s g : ℝ) :
  PhyslibColdAtoms.ThomasFermi.IsWave T N (PhyslibColdAtoms.ThomasFermi.kicked φ i s) ∧
    (∀ (a : Fin 3),
        a ≠ i →
          PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m
              (PhyslibColdAtoms.ThomasFermi.kicked φ i s) a =
            PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m φ a) ∧
      PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m (PhyslibColdAtoms.ThomasFermi.kicked φ i s)
            i =
          PhyslibColdAtoms.GrossPitaevskii.axisKinetic T.m φ i +
              2 * ↑Constants.ℏ * s * PhyslibColdAtoms.GrossPitaevskii.outflow T.m φ i +
            s ^ 2 * (2 * ↑Constants.ℏ ^ 2 / T.m * PhyslibColdAtoms.GrossPitaevskii.meanSquare φ i) ∧
        (∀ (a : Fin 3),
            PhyslibColdAtoms.GrossPitaevskii.meanSquare (PhyslibColdAtoms.ThomasFermi.kicked φ i s)
                a =
              PhyslibColdAtoms.GrossPitaevskii.meanSquare φ a) ∧
          PhyslibColdAtoms.GrossPitaevskii.interaction g
              (PhyslibColdAtoms.ThomasFermi.kicked φ i s) =
            PhyslibColdAtoms.GrossPitaevskii.interaction g φ
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`

### `PhyslibColdAtoms.ThomasFermi.axis_rest`

**No current runs outward** in a state of lowest energy: `∫ xᵢ jᵢ = 0`.

```lean
theorem PhyslibColdAtoms.ThomasFermi.axis_rest {T : PhyslibColdAtoms.HarmonicTrap 3} {g N : ℝ}
  {φ : (Fin 3 → ℝ) → ℂ} (h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ)
  (hmin :
    PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ)
  (i : Fin 3) : PhyslibColdAtoms.GrossPitaevskii.outflow T.m φ i = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.ThomasFermi.IsWave T N φ`
- `hmin : PhyslibColdAtoms.GrossPitaevskii.IsMinimiser T.m g (PhyslibColdAtoms.ThomasFermi.potential T) φ`
