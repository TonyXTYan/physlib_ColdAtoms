# Photons with the frequency `ω = c k`

Module `PhyslibColdAtoms.Scattering.PhotonDispersion`, source [`PhyslibColdAtoms/Scattering/PhotonDispersion.lean`](../../../PhyslibColdAtoms/Scattering/PhotonDispersion.lean).

## Overview

In `FieldFlightTime` the frequency of the light, the momentum of its photons and the detuning are numbers of their own. For real photons they aren't: a photon with the momentum `k` has the frequency `c‖k‖/ħ`. This file joins them, for both beams of each atom and for all modes of the quantum field. The momentum `k₀` of a photon at the resonance of the
atom is given. The speed of light `c` is a number that may be large, and the resonance then has the frequency `ck₀/ħ`.

The two beams have different frequencies, so their photons have momenta of different lengths, and the difference of the two momenta is the kick `p' - p` of the pulse. Two such momenta exist when `‖p' - p‖ < 2k₀`.

## Key results

* `exists_two_norms` : two spheres in space meet.
* `FlyingAtom.Dispersion` : **all photons have the frequency `c‖k‖/ħ`.** `FlyingAtom.exists_dispersion` : for fast enough light there are such beams and such modes, with modes in any directions.
* `exists_flight_time_dispersion` : **for any `ε > 0` there are such pulses and a number `C`. For every flight of at least the time `(C (1 + 1/ε'))²` there is a speed, and for all light that is faster `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `FieldFlightTime`. The speed of light that is enough has no value here, and it depends on the flight time. It is large against the other speeds only, so this is a limit of slow atoms and not a statement on the light of one atom. The rate of the emission and the distance of the modes from the resonance are at most `q`, whatever `c` is. Each beam is a
wave with one photon momentum and a profile of its strength across space. Its profile isn't derived from Maxwell's equations.

## A. Two photon momenta

### `PhyslibColdAtoms.Scattering.exists_unit_orthogonal`

Every vector in space has a unit vector at a right angle to it.

```lean
theorem PhyslibColdAtoms.Scattering.exists_unit_orthogonal (d : PhyslibColdAtoms.Scattering.Space3) :
  ∃ n, ‖n‖ = 1 ∧ inner ℝ d n = 0
```

### `PhyslibColdAtoms.Scattering.exists_two_norms`

**Two spheres meet** when the distance of their centres is between the difference and the sum of their radii.

```lean
theorem PhyslibColdAtoms.Scattering.exists_two_norms {d : PhyslibColdAtoms.Scattering.Space3} {r₁ r₂ : ℝ}
  (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (hd : 0 < ‖d‖) (h : |r₁ - r₂| ≤ ‖d‖) (h' : ‖d‖ ≤ r₁ + r₂) :
  ∃ k, ‖k‖ = r₁ ∧ ‖k - d‖ = r₂
```

Hypotheses:

- `h₁ : 0 ≤ r₁`
- `h₂ : 0 ≤ r₂`
- `hd : 0 < ‖d‖`
- `h : |r₁ - r₂| ≤ ‖d‖`
- `h' : ‖d‖ ≤ r₁ + r₂`

## B. The dispersion relation

### `PhyslibColdAtoms.Scattering.FlyingAtom.Dispersion`

**All photons have the frequency `ω = v‖k‖`**, with `v = c/ħ` for the speed of light `c` and the momentum `k` of a photon. The resonance of the atom has the frequency `vk₀`. The first beam is `D` above it, with the photon momentum `photon`. The second beam has the photon momentum `photon - (p' - p)`, and its frequency is lower by that of the
Bragg resonance. The mode `k` is above the resonance by its `offset`.

```lean
structure PhyslibColdAtoms.Scattering.FlyingAtom.Dispersion {K : Type}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (M : PhyslibColdAtoms.Scattering.FieldModes K)
  (photon : PhyslibColdAtoms.Scattering.Space3) (v k₀ D : ℝ) : Prop
```

Definition:

```lean
structure FlyingAtom.Dispersion {K : Type} (A : FlyingAtom) (M : FieldModes K) (photon : Space3) (v k₀ D : ℝ) : Prop where
  first : v * k₀ + D = v * ‖photon‖
  second : v * k₀ + D - A.freq = v * ‖photon - (A.p' - A.p)‖
  modes : ∀ k, v * k₀ + M.offset k = v * ‖M.momentum k‖
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.exists_dispersion`

**For fast enough light such photons exist**, if the photon at the resonance has more than half of the momentum `‖p' - p‖` that both beams together give to the atom. The modes may have any couplings `g`, any directions `n` and any frequencies up to `b` from the resonance.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.exists_dispersion
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) {k₀ : ℝ} (D b : ℝ) (hd : A.p ≠ A.p')
  (hk : ‖A.p' - A.p‖ < 2 * k₀) :
  ∃ v₀ > 0,
    ∀ v ≥ v₀,
      (∃ photon, v * k₀ + D = v * ‖photon‖ ∧ v * k₀ + D - A.freq = v * ‖photon - (A.p' - A.p)‖) ∧
        ∀ {K : Type} (g : K → ℂ) (offset : K → ℝ) (n : K → PhyslibColdAtoms.Scattering.Space3),
          (∀ (k : K), |offset k| ≤ b) →
            (∀ (k : K), ‖n k‖ = 1) →
              ∃ M,
                M.g = g ∧
                  M.offset = offset ∧
                    (∀ (k : K), ∃ r, 0 ≤ r ∧ M.momentum k = r • n k) ∧
                      ∀ (k : K), v * k₀ + M.offset k = v * ‖M.momentum k‖
```

Hypotheses:

- `hd : A.p ≠ A.p'`
- `hk : ‖A.p' - A.p‖ < 2 * k₀`

### `PhyslibColdAtoms.Scattering.FlyingAtom.Dispersion.within`

The bounds on such light.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.Dispersion.within {K : Type} [Fintype K]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : PhyslibColdAtoms.Scattering.Space3} {v k₀ D b : ℝ} (h : A.Dispersion M photon v k₀ D)
  (k0 : 0 ≤ k₀) (v0 : 0 < v) (hD : |D| ≤ v) (hb : b ≤ v) (b0 : 0 ≤ b)
  (ho : ∀ (k : K), |M.offset k| ≤ b) (hr : M.rate ≤ b) :
  ‖photon‖ ≤ k₀ + 1 ∧ M.Within photon (k₀ + 1 + b)
```

Hypotheses:

- `h : A.Dispersion M photon v k₀ D`
- `k0 : 0 ≤ k₀`
- `v0 : 0 < v`
- `hD : |D| ≤ v`
- `hb : b ≤ v`
- `b0 : 0 ≤ b`
- `ho : ∀ (k : K), |M.offset k| ≤ b`
- `hr : M.rate ≤ b`

### `PhyslibColdAtoms.Scattering.exists_fast`

Fast enough light has frequencies above any `Ω`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_fast (Ω D₁ D₂ q : ℝ) {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
  ∃ v₀ > 0,
    |D₁| ≤ v₀ ∧
      |D₂| ≤ v₀ ∧
        q ≤ v₀ ∧ (∀ (v : ℝ), v₀ ≤ v → Ω ≤ v * k₁ + D₁) ∧ ∀ (v : ℝ), v₀ ≤ v → Ω ≤ v * k₂ + D₂
```

Hypotheses:

- `h₁ : 0 < k₁`
- `h₂ : 0 < k₂`

## C. The flight time

### `PhyslibColdAtoms.Scattering.exists_flight_time_dispersion`

**`S` after a finite flight for two atoms in the quantum field, when all photons have the frequency `ω = c k`.** The first part is that of `exists_light_beams`. `k₁` and `k₂` are the momenta of a photon at the resonance of the two atoms, and `D₁` and `D₂` the detunings of their first beams. `C` depends neither on the speed of light `c` nor on the
modes. For all light that is faster than some `c₀`, `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model, for all beams and modes with the dispersion relation, a rate of emission up to `q` and frequencies up to `q` from the resonance. `FlyingAtom.exists_dispersion` shows that such beams and modes exist.

```lean
theorem PhyslibColdAtoms.Scattering.exists_flight_time_dispersion {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E,
              E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                E.mismatch ^ 2 ≤ ε ∧
                  ∀ {r₀ : ℝ},
                    0 < r₀ →
                      ∀ {η : ℝ},
                        2 * (w + η) ≤ ‖p' - p‖ →
                          ∀ {k₁ k₂ q : ℝ},
                            0 < k₁ →
                              0 < k₂ →
                                0 ≤ q →
                                  ∀ (red₁ red₂ : Bool),
                                    ∃ B,
                                      (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                        ∀ {T₁ T₂ σ ρ₀ ρ' : ℝ},
                                          0 ≤ ρ₀ →
                                            B.lasers.mirror₁.duration ≤ σ →
                                              B.lasers.mirror₂.duration ≤ σ →
                                                ρ₀ ≤ B.lasers.mirror₁.duration + T₁ →
                                                  ρ₀ ≤ B.lasers.mirror₂.duration + T₂ →
                                                    B.lasers.mirror₁.duration + T₁ +
                                                          B.lasers.split₁.duration ≤
                                                        ρ' →
                                                      B.lasers.mirror₂.duration + T₂ +
                                                            B.lasers.split₂.duration ≤
                                                          ρ' →
                                                        ∃ D₁ D₂ w₁ V₁ Y w₂ V₂,
                                                          (D₁ < 0 ↔ red₁ = true) ∧
                                                            (D₂ < 0 ↔ red₂ = true) ∧
                                                              ∀
                                                                {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ :
                                                                  Type}
                                                                [inst : Fintype ρ₁]
                                                                [inst_1 : Fintype ρ₂]
                                                                [inst_2 : Fintype X₁]
                                                                [inst_3 : Fintype X₂]
                                                                [inst_4 : Fintype Γ₁]
                                                                [inst_5 : Fintype Γ₂]
                                                                [inst_6 : Fintype K₁]
                                                                [inst_7 : Fintype K₂]
                                                                [inst_8 : Fintype J₁]
                                                                [inst_9 : Fintype J₂], ⋯
```

Hypotheses:

- `hε : 0 < ε`
