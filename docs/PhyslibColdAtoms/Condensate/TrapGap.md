# Weakly interacting atoms in a harmonic trap are in one state

Module `PhyslibColdAtoms.Condensate.TrapGap`, source [`PhyslibColdAtoms/Condensate/TrapGap.lean`](../../../PhyslibColdAtoms/Condensate/TrapGap.lean).

## Overview

`Condensation` derives from a gap in the levels of one atom that nearly all of many weakly interacting
atoms are in one state. Here the gap is proved for an anisotropic harmonic trap in any dimension, as an
inequality for every wave `f` of finite energy, and not only for the stationary ones:

  `⟨f|H|f⟩ ≥ E₀ ∫|f|² + q (∫|f|² - |⟨ψ₀, f⟩|²)`   if `q ≤ ħωᵢ` for every axis `i`.

The proof uses the lowering operators `aᵢ = (xᵢ/ξᵢ + ξᵢ∂ᵢ)/√2`: integration by parts gives
`⟨f|H|f⟩ = E₀∫|f|² + ∑ᵢ ħωᵢ ∫|aᵢf|²`, and `aᵢ` moves the amplitude of `f` on the level `n + eᵢ` to the
level `n` with a factor `√(nᵢ + 1)`.

## Key results

* `hasSum_coef` : `∫|f|² = ∑ₙ |⟨ψₙ, f⟩|²` over the product waves `ψₙ` (Parseval).
* `oneBody_eq` : the energy in terms of the lowering operators.
* `gap` : the inequality above.
* `exists_condensate` : **for a harmonic trap and a repulsion of positive type with `w(0) < ħωᵢ`** for
  every axis, there is for each `ε > 0` one state that holds a share of at least `1 - ε` of the atoms,
  for every large number of atoms with nearly the lowest energy. Nothing else is assumed.

## A. Parseval

### `PhyslibColdAtoms.HarmonicTrap.conj_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.conj_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (x : Fin d → ℝ) : (starRingEnd ℂ) (T.wave n x) = T.wave n x
```

### `PhyslibColdAtoms.HarmonicTrap.coef`

The amplitude of `f` on the product wave `n`.

```lean
def PhyslibColdAtoms.HarmonicTrap.coef {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ)
  (f : (Fin d → ℝ) → ℂ) : ℂ
```

Definition:

```lean
noncomputable def coef (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℂ) : ℂ := ∫ x, T.wave n x * f x
```

### `PhyslibColdAtoms.HarmonicTrap.overlap_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.overlap_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℂ) :
  PhyslibColdAtoms.ManyAtoms.overlap (T.wave n) f = T.coef n f
```

### `PhyslibColdAtoms.HarmonicTrap.waveVec`

The product waves as vectors.

```lean
def PhyslibColdAtoms.HarmonicTrap.waveVec {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) : ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)
```

Definition:

```lean
noncomputable def waveVec (n : Fin d → ℕ) : Lp ℂ 2 (volume : Measure (Fin d → ℝ)) :=
  (T.memLp_wave n).toLp
```

### `PhyslibColdAtoms.HarmonicTrap.inner_waveVec`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.inner_waveVec {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) {F : (Fin d → ℝ) → ℂ} (hF : MeasureTheory.MemLp F 2 MeasureTheory.volume) :
  inner ℂ (T.waveVec n) (MeasureTheory.MemLp.toLp F hF) = T.coef n F
```

Hypotheses:

- `hF : MeasureTheory.MemLp F 2 MeasureTheory.volume`

### `PhyslibColdAtoms.HarmonicTrap.orthonormal_waveVec`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.orthonormal_waveVec {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) :
  Orthonormal ℂ T.waveVec
```

### `PhyslibColdAtoms.HarmonicTrap.span_waveVec_orthogonal`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.span_waveVec_orthogonal {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) : (Submodule.span ℂ (Set.range T.waveVec))ᗮ = ⊥
```

### `PhyslibColdAtoms.HarmonicTrap.hasSum_coef`

**Parseval**: the product waves carry all of a square-integrable `f`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.hasSum_coef {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  {f : (Fin d → ℝ) → ℂ} (hf : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  HasSum (fun n => ‖T.coef n f‖ ^ 2) (∫ (x : Fin d → ℝ), ‖f x‖ ^ 2)
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 MeasureTheory.volume`

## B. The product waves along one axis

### `PhyslibColdAtoms.HarmonicTrap.wave_update`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.wave_update {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (i : Fin d) (k : ℕ) (x : Fin d → ℝ) :
  T.wave (Function.update n i k) x =
    (∏ j ∈ Finset.univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
      (T.axis i).eigenfunction k (x i)
```

### `PhyslibColdAtoms.HarmonicTrap.wave_eq`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.wave_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ)
  (i : Fin d) (x : Fin d → ℝ) :
  T.wave n x =
    (∏ j ∈ Finset.univ.erase i, (T.axis j).eigenfunction (n j) (x j)) *
      (T.axis i).eigenfunction (n i) (x i)
```

### `PhyslibColdAtoms.HarmonicTrap.x_mul_wave`

`xᵢψₙ` from the neighbouring levels.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.x_mul_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) :
  ↑(x i) * T.wave n x =
    ↑(T.axis i).ξ *
      (↑√((↑(n i) + 1) / 2) * T.wave (Function.update n i (n i + 1)) x +
        ↑√(↑(n i) / 2) * T.wave (Function.update n i (n i - 1)) x)
```

### `PhyslibColdAtoms.HarmonicTrap.partialD_wave`

`∂ᵢψₙ` from the neighbouring levels.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.partialD_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (i : Fin d) (x : Fin d → ℝ) :
  PhyslibColdAtoms.ManyAtoms.partialD i (T.wave n) x =
    ↑(1 / (T.axis i).ξ) *
      (↑√(↑(n i) / 2) * T.wave (Function.update n i (n i - 1)) x -
        ↑√((↑(n i) + 1) / 2) * T.wave (Function.update n i (n i + 1)) x)
```

### `PhyslibColdAtoms.HarmonicTrap.memLp_x_mul_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_x_mul_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (i : Fin d) :
  MeasureTheory.MemLp (fun x => ↑(x i) * T.wave n x) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.HarmonicTrap.memLp_partialD_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_partialD_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (i : Fin d) :
  MeasureTheory.MemLp (PhyslibColdAtoms.ManyAtoms.partialD i (T.wave n)) 2 MeasureTheory.volume
```

## C. Waves of finite energy

### `PhyslibColdAtoms.HarmonicTrap.harmonicPotential`

The potential `½ m ∑ᵢ ωᵢ² xᵢ²` of the trap.

```lean
def PhyslibColdAtoms.HarmonicTrap.harmonicPotential {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (x : Fin d → ℝ) : ℝ
```

Definition:

```lean
noncomputable def harmonicPotential (x : Fin d → ℝ) : ℝ := ∑ i, 1 / 2 * T.m * T.ω i ^ 2 * x i ^ 2
```

### `PhyslibColdAtoms.HarmonicTrap.harmonicPotential_nonneg`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.harmonicPotential_nonneg {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (x : Fin d → ℝ) : 0 ≤ T.harmonicPotential x
```

### `PhyslibColdAtoms.HarmonicTrap.isWave_wave`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.isWave_wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential (T.wave n)
```

### `PhyslibColdAtoms.HarmonicTrap.memLp_partialD`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_partialD {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) (i : Fin d) :
  MeasureTheory.MemLp (PhyslibColdAtoms.ManyAtoms.partialD i f) 2 MeasureTheory.volume
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

### `PhyslibColdAtoms.HarmonicTrap.memLp_x_mul`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_x_mul {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) (i : Fin d) :
  MeasureTheory.MemLp (fun x => ↑(x i) * f x) 2 MeasureTheory.volume
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

## D. Lowering operators

### `PhyslibColdAtoms.HarmonicTrap.lowerAt`

`aᵢf = (xᵢ/ξᵢ f + ξᵢ ∂ᵢf)/√2`.

```lean
def PhyslibColdAtoms.HarmonicTrap.lowerAt {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (i : Fin d)
  (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def lowerAt (i : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (((√2)⁻¹ : ℝ) : ℂ) * (((1 / (T.axis i).ξ : ℝ) : ℂ) * ((x i : ℂ) * f x) +
    ((T.axis i).ξ : ℂ) * partialD i f x)
```

### `PhyslibColdAtoms.HarmonicTrap.memLp_lowerAt`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.memLp_lowerAt {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) (i : Fin d) :
  MeasureTheory.MemLp (T.lowerAt i f) 2 MeasureTheory.volume
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

### `PhyslibColdAtoms.HarmonicTrap.coef_lowerAt`

`aᵢ` moves the amplitude on the level `n + eᵢ` to the level `n`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.coef_lowerAt {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f)
  (n : Fin d → ℕ) (i : Fin d) :
  T.coef n (T.lowerAt i f) = ↑√(↑(n i) + 1) * T.coef (Function.update n i (n i + 1)) f
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

### `PhyslibColdAtoms.HarmonicTrap.integral_virial`

`∫ xᵢ ∂ᵢ|f|² = -∫|f|²`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.integral_virial {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) (i : Fin d) :
  2 *
      ∫ (x : Fin d → ℝ),
        ((starRingEnd ℂ) (↑(x i) * f x) * PhyslibColdAtoms.ManyAtoms.partialD i f x).re =
    -∫ (x : Fin d → ℝ), ‖f x‖ ^ 2
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

### `PhyslibColdAtoms.HarmonicTrap.integral_lowerAt`

The energy along one axis, above `½ħωᵢ`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.integral_lowerAt {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) (i : Fin d) :
  T.quantum i * ∫ (x : Fin d → ℝ), ‖T.lowerAt i f x‖ ^ 2 =
    ((↑Constants.ℏ ^ 2 / (2 * T.m) *
          ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
            ‖PhyslibColdAtoms.ManyAtoms.partialD i f x‖ ^ 2) +
        1 / 2 * T.m * T.ω i ^ 2 * ∫ (x : Fin d → ℝ), ‖↑(x i) * f x‖ ^ 2) -
      T.quantum i / 2 * ∫ (x : Fin d → ℝ), ‖f x‖ ^ 2
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

### `PhyslibColdAtoms.HarmonicTrap.oneBody_eq`

**The energy in terms of the lowering operators.**

```lean
theorem PhyslibColdAtoms.HarmonicTrap.oneBody_eq {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) :
  PhyslibColdAtoms.ManyAtoms.oneBody T.m T.harmonicPotential f =
    (T.groundEnergy * ∫ (x : Fin d → ℝ), ‖f x‖ ^ 2) +
      ∑ i, T.quantum i * ∫ (x : Fin d → ℝ), ‖T.lowerAt i f x‖ ^ 2
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`

### `PhyslibColdAtoms.HarmonicTrap.gap`

**The gap of a harmonic trap**, for every wave of finite energy: what is not in the lowest level
costs at least `q`, for any `q ≤ ħωᵢ`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.gap {d : ℕ} {T : PhyslibColdAtoms.HarmonicTrap d}
  {f : (Fin d → ℝ) → ℂ} (hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f) {q : ℝ}
  (hq : 0 ≤ q) (hqω : ∀ (i : Fin d), q ≤ T.quantum i) :
  (T.groundEnergy * ∫ (x : Fin d → ℝ), ‖f x‖ ^ 2) +
      q * ((∫ (x : Fin d → ℝ), ‖f x‖ ^ 2) - ‖T.coef 0 f‖ ^ 2) ≤
    PhyslibColdAtoms.ManyAtoms.oneBody T.m T.harmonicPotential f
```

Hypotheses:

- `hf : PhyslibColdAtoms.ManyAtoms.IsWave T.harmonicPotential f`
- `hq : 0 ≤ q`
- `hqω : ∀ (i : Fin d), q ≤ T.quantum i`

### `PhyslibColdAtoms.HarmonicTrap.oneBody_wave_zero`

The lowest level has the energy `½ ∑ ħωᵢ`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.oneBody_wave_zero {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) :
  PhyslibColdAtoms.ManyAtoms.oneBody T.m T.harmonicPotential (T.wave 0) = T.groundEnergy
```

## E. Many atoms in the trap

### `PhyslibColdAtoms.HarmonicTrap.exists_condensate`

**Bose-Einstein condensation of weakly interacting atoms in a harmonic trap.** Bosons with the
interaction `w/(N - 1)`, with `w ≥ 0` of positive type and `w(0) < ħωᵢ` for every axis `i`. For every
`ε > 0` there is a state `φ` of one atom, the same for all `N`, that holds a share of at least `1 - ε` of
the atoms, in every state of `N ≥ N₀` atoms whose energy per atom is within `τ` of the lowest.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.exists_condensate {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  {w : (Fin d → ℝ) → ℝ} (hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w) (hwm : Measurable w)
  (hw0 : ∀ (x : Fin d → ℝ), 0 ≤ w x) (hd : 0 < d) (hq : ∀ (i : Fin d), w 0 < T.quantum i) {ε : ℝ}
  (hε : 0 < ε) :
  ∃ φ,
    PhyslibColdAtoms.ManyAtoms.IsOneState T.harmonicPotential w φ ∧
      ∃ τ > 0,
        ∃ N₀,
          ∀ n ≥ N₀,
            ∀ (Φ : (Fin (n + 1) → Fin d → ℝ) → ℂ),
              PhyslibColdAtoms.ManyAtoms.IsState T.harmonicPotential (fun x => w x / (↑(n + 1) - 1))
                  Φ →
                PhyslibColdAtoms.ManyAtoms.manyEnergy T.m T.harmonicPotential
                        (fun x => w x / (↑(n + 1) - 1)) Φ /
                      ↑(n + 1) ≤
                    (PhyslibColdAtoms.ManyAtoms.groundEnergy (n + 1) T.m T.harmonicPotential
                          fun x => w x / (↑(n + 1) - 1)) /
                        ↑(n + 1) +
                      τ →
                  1 - ε ≤ PhyslibColdAtoms.ManyAtoms.share φ Φ
```

Hypotheses:

- `hw : PhyslibColdAtoms.ManyAtoms.IsPositiveType w`
- `hwm : Measurable w`
- `hw0 : ∀ (x : Fin d → ℝ), 0 ≤ w x`
- `hd : 0 < d`
- `hq : ∀ (i : Fin d), w 0 < T.quantum i`
- `hε : 0 < ε`
