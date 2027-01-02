# The energy of a trapped gas from above

Module `PhyslibColdAtoms.DiluteGas.TrapUpper`, source [`PhyslibColdAtoms/DiluteGas/TrapUpper.lean`](../../../PhyslibColdAtoms/DiluteGas/TrapUpper.lean).

## Overview

The other half of `TrapLower`: for every `ε > 0` there is a wave of the gas with at most the energy
`(N/L²)(ν - c∫φ⁴ + ε)`, once `N` is large enough. It is the wave of `TrapTrial`, with the condensate `φ(x/L)`
and a smooth cut-off far out, so that it has compact support. It does not change when atoms are exchanged.

## Key results

* `cutoff` : the cut-off, with `tendsto_cutoff` and `tendsto_cutoff_grad`.
* `trap_upper_step` : the wave in a trap of the size `L`, with an explicit bound.
* `trap_upper` : **the bound above.**

## References

* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).

## A. The cut-off

### `PhyslibColdAtoms.DiluteGas.bump`

A smooth function that is one in the unit ball and zero far out.

```lean
def PhyslibColdAtoms.DiluteGas.bump : ContDiffBump 0
```

Definition:

```lean
noncomputable def bump : ContDiffBump (0 : Pos 3) := ⟨1, 2, one_pos, one_lt_two⟩
```

### `PhyslibColdAtoms.DiluteGas.cutoff`

The cut-off at the distance `R`.

```lean
def PhyslibColdAtoms.DiluteGas.cutoff (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def cutoff (R : ℝ) (x : Pos 3) : ℝ := bump (R⁻¹ • x)
```

### `PhyslibColdAtoms.DiluteGas.contDiff_cutoff`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_cutoff (R : ℝ) :
  ContDiff ℝ 1 (PhyslibColdAtoms.DiluteGas.cutoff R)
```

### `PhyslibColdAtoms.DiluteGas.cutoff_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutoff_nonneg (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.cutoff R x
```

### `PhyslibColdAtoms.DiluteGas.cutoff_le_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutoff_le_one (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.cutoff R x ≤ 1
```

### `PhyslibColdAtoms.DiluteGas.compactSupport_cutoff`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_cutoff {R : ℝ} (hR : 0 < R) :
  HasCompactSupport (PhyslibColdAtoms.DiluteGas.cutoff R)
```

Hypotheses:

- `hR : 0 < R`

### `PhyslibColdAtoms.DiluteGas.cutoff_eq_one`

```lean
theorem PhyslibColdAtoms.DiluteGas.cutoff_eq_one {R : ℝ} {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hR : 0 < R)
  (hx : ‖x‖ ≤ R) : PhyslibColdAtoms.DiluteGas.cutoff R x = 1
```

Hypotheses:

- `hR : 0 < R`
- `hx : ‖x‖ ≤ R`

### `PhyslibColdAtoms.DiluteGas.tendsto_cutoff`

Far out the cut-off does not matter.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_cutoff {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
  Filter.Tendsto
    (fun R =>
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), f x * PhyslibColdAtoms.DiluteGas.cutoff R x ^ 2)
    Filter.atTop (nhds (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), f x))
```

Hypotheses:

- `hf : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.exists_gradSq_cutoff_le`

The gradient of the cut-off.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_gradSq_cutoff_le :
  ∃ C,
    0 ≤ C ∧
      ∀ (R : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(PhyslibColdAtoms.DiluteGas.cutoff R y)) x ≤
          R⁻¹ ^ 2 * C
```

### `PhyslibColdAtoms.DiluteGas.tendsto_cutoff_grad`

The price of the cut-off.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_cutoff_grad {f : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : MeasureTheory.Integrable f MeasureTheory.volume)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ f x) :
  Filter.Tendsto
    (fun R =>
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        f x *
          PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(PhyslibColdAtoms.DiluteGas.cutoff R y)) x)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hf : MeasureTheory.Integrable f MeasureTheory.volume`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ f x`

## B. The wave in the trap of size `L`

### `PhyslibColdAtoms.DiluteGas.trapBound`

The bound for the energy per atom, in units of `ħ²/2mL²`, with `u = 1/L²`. Here `A = ∫φ²θ²`,
`Q = ∫φ⁴θ²`, `G = ∫φ²|∇θ|²` for the cut-off `θ`, and `j` is the room for one atom.

```lean
def PhyslibColdAtoms.DiluteGas.trapBound (S : PhyslibColdAtoms.Scattering.ShortRange)
  (lam c ν B «δ» η ω A Q G u : ℝ) : ℝ
```

Definition:

```lean
noncomputable def trapBound (S : ShortRange) (lam c ν B δ η ω A Q G u : ℝ) : ℝ :=
  let j := A / B ^ 2 - pairVolume S η * u / lam
  let P := 4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength)
  ν + ((1 + δ⁻¹) * (G / B ^ 2 / j) + (1 + δ) * (P * ω / (lam * j) + (slopeMass S η / (lam * j)) ^ 2 * u)) -
    (2 * (c * B ^ 2) - (1 + δ) * (P / (lam * j))) * (1 - (A / B ^ 2 - Q / B ^ 4) / j)
```

### `PhyslibColdAtoms.DiluteGas.trap_upper_step`

```lean
theorem PhyslibColdAtoms.DiluteGas.trap_upper_step {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {w φ θ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {c ν : ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ) {B «δ» η ω ρ : ℝ} (hB : 0 < B)
  (hφB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ≤ B) (hδ : 0 < «δ») (hη : 0 < η)
  (hη4 : 4 * η < 1) (hω : 0 ≤ ω)
  (hmod : ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖x - y‖ ≤ ρ → |φ x ^ 2 - φ y ^ 2| ≤ B ^ 2 * ω)
  (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
  (hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x)
  (hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1) {N : ℕ} (hN : 0 < N)
  (hρ : (lam * ↑N)⁻¹ * PhyslibColdAtoms.DiluteGas.trialRange S η ≤ ρ)
  (hj :
    0 <
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * θ x ^ 2) / B ^ 2 -
        PhyslibColdAtoms.DiluteGas.pairVolume S η * (lam * ↑N)⁻¹ ^ 2 / lam)
  (hb :
    (1 + «δ») *
        (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) /
          (lam *
            ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * θ x ^ 2) / B ^ 2 -
              PhyslibColdAtoms.DiluteGas.pairVolume S η * (lam * ↑N)⁻¹ ^ 2 / lam))) ≤
      2 * (c * B ^ 2)) :
  ∃ Ψ,
    PhyslibColdAtoms.DiluteGas.IsWave S Ψ ∧
      HasCompactSupport Ψ ∧
        (∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
            Ψ (X ∘ ⇑σ) = Ψ X) ∧
          0 < ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 ∧
            (lam * ↑N) ^ 2 *
                ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
                  ∑ i,
                    (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
                      (lam * ↑N)⁻¹ ^ 2 * w ((lam * ↑N)⁻¹ • X i) * ‖Ψ X‖ ^ 2) ≤
              ↑N *
                  PhyslibColdAtoms.DiluteGas.trapBound S lam c ν B «δ» η ω
                    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * θ x ^ 2)
                    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4 * θ x ^ 2)
                    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
                      φ x ^ 2 * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(θ y)) x)
                    ((lam * ↑N)⁻¹ ^ 2) *
                ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w c ν φ`
- `hB : 0 < B`
- `hφB : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ≤ B`
- `hδ : 0 < «δ»`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hω : 0 ≤ ω`
- `hmod : ∀ (x y : PhyslibColdAtoms.ManyAtoms.Pos 3), ‖x - y‖ ≤ ρ → |φ x ^ 2 - φ y ^ 2| ≤ B ^ 2 * ω`
- `hθ : ContDiff ℝ 1 θ`
- `hθc : HasCompactSupport θ`
- `hθ0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ θ x`
- `hθ1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), θ x ≤ 1`
- `hN : 0 < N`
- `hρ : (lam * ↑N)⁻¹ * PhyslibColdAtoms.DiluteGas.trialRange S η ≤ ρ`
- `hj : 0 < (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * θ x ^ 2) / B ^ 2 - PhyslibColdAtoms.DiluteGas.pairVolume S η * (lam * ↑N)⁻¹ ^ 2 / lam`
- `hb : (1 + «δ») * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / (lam * ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 2 * θ x ^ 2) / B ^ 2 - PhyslibColdAtoms.DiluteGas.pairVolume S η * (lam * ↑N)⁻¹ ^ 2 / lam))) ≤ 2 * (c * B ^ 2)`

## C. The limit

### `PhyslibColdAtoms.DiluteGas.trap_upper`

**The energy of a trapped gas from above.** The trap has the size `L = λN`. There is a wave of the gas with
at most the energy `N (ν - c∫φ⁴ + ε)`, in units of `ħ²/2mL²`, once there are enough atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.trap_upper {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {lam : ℝ} (hlam : 0 < lam)
  {w φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {ν : ℝ}
  (h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ)
  {ε : ℝ} (hε : 0 < ε) :
  ∃ N₀,
    ∀ N ≥ N₀,
      ∃ Ψ,
        PhyslibColdAtoms.DiluteGas.IsWave S Ψ ∧
          HasCompactSupport Ψ ∧
            (∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
                Ψ (X ∘ ⇑σ) = Ψ X) ∧
              0 < ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2 ∧
                (lam * ↑N) ^ 2 *
                    ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3),
                      ∑ i,
                        (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X +
                          (lam * ↑N)⁻¹ ^ 2 * w ((lam * ↑N)⁻¹ • X i) * ‖Ψ X‖ ^ 2) ≤
                  ↑N *
                      ((ν -
                          4 * Real.pi * S.scatteringLength / lam *
                            ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), φ x ^ 4) +
                        ε) *
                    ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), ‖Ψ X‖ ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hlam : 0 < lam`
- `h : PhyslibColdAtoms.DiluteGas.IsCondensate w (4 * Real.pi * S.scatteringLength / lam) ν φ`
- `hε : 0 < ε`
