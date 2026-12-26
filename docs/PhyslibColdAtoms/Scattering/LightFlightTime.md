# The flight time for atoms with the whole electric dipole coupling

Module `PhyslibColdAtoms.Scattering.LightFlightTime`, source [`PhyslibColdAtoms/Scattering/LightFlightTime.lean`](../../../PhyslibColdAtoms/Scattering/LightFlightTime.lean).

## Overview

`DipoleAtom` takes the atoms with their whole electric dipole coupling up to `S`, in the limit of long flights. This file gives the flight a time. The error falls like `1/√t`, and what is left is how far the light is from ideal pulses.

## Key results

* `AtomLasers.Waves.exists_cover`, `exists_covers` : lasers that are sums of plane waves have finite numbers.
* `LightAtom.InField.waves` : **the whole electric dipole coupling is such a sum**, to the beams and to the modes of the field.
* `BraggBeams.IsGaussian.waves`, `BraggBeams.IsGaussian.exists_flightNumbers` : pulses in Gaussian beams meet all that is asked of the beams.
* `LongTail.exists_light_flight_time` : **there is a number `C`, and every flight of at least the time `(C (1 + 1/ε))²` has an `S` within `ε + 32 Z (2 + Z) ‖f‖²/P` of that of the model.**
* `exists_dipole_beams_flight_time` : **for any `Z > 0` such light exists.**

## Hypotheses

Those of `DipoleAtom` for the light and of `BeamFlight` for the pair. There is one pair per trial, and no force between the two atoms after the collision. The number `C` exists, but no value is given for it.

## A. The numbers of the lasers of an atom

### `PhyslibColdAtoms.Scattering.AtomLasers.Waves`

**The lasers of an atom are sums of plane waves**, and all its states have the kinetic energy of the atom.

```lean
structure PhyslibColdAtoms.Scattering.AtomLasers.Waves {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ : Type}
  [Fintype ρ] {B : ℝ} (k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B) : Prop
```

Definition:

```lean
structure AtomLasers.Waves {A : FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ} (k : AtomLasers A ρ Unit B) : Prop where
  kinetic : ∀ i, FlyingAtom.Kinetic₁ A.c (k.energy i)
  mirror : Planar fun _ : Unit => k.mirror ()
  split : Planar (k.split ())
```

### `PhyslibColdAtoms.Scattering.exists_kick`

The energies of finitely many states with the same kinetic energy differ by slopes that are bounded.

```lean
theorem PhyslibColdAtoms.Scattering.exists_kick.{u_1} {c : ℝ} (hc : 0 < c) {ι : Type u_1} [Finite ι]
  {E : ι → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : ∀ (i : ι), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ c (E i)) :
  ∃ q,
    0 ≤ q ∧
      ∀ (i j : ι) (κ κ' : PhyslibColdAtoms.Scattering.Space3),
        |E i κ - E j κ - (E i κ' - E j κ')| ≤ 2 * c * q * ‖κ - κ'‖
```

Hypotheses:

- `hc : 0 < c`
- `[Finite ι]`
- `h : ∀ (i : ι), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ c (E i)`

### `PhyslibColdAtoms.Scattering.sum_strength_le`

The sums of a row and of a column of strengths.

```lean
theorem PhyslibColdAtoms.Scattering.sum_strength_le.{u_1, u_2} {ι : Type u_1} [Fintype ι] {S : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {M : ℝ}
  (h : ∀ (i j : ι) (s : ℝ), ‖L.strength i j s‖ ≤ M) :
  (∀ (i : ι) (s : ℝ), ∑ j, ‖L.strength i j s‖ ≤ ↑(Fintype.card ι) * M) ∧
    ∀ (j : ι) (s : ℝ), ∑ i, ‖L.strength i j s‖ ≤ ↑(Fintype.card ι) * M
```

Hypotheses:

- `h : ∀ (i j : ι) (s : ℝ), ‖L.strength i j s‖ ≤ M`

### `PhyslibColdAtoms.Scattering.AtomLasers.Waves.exists_cover`

**Such lasers have finite numbers.** All numbers that are large enough cover them.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.Waves.exists_cover
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ}
  {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B} (h : k.Waves) :
  ∃ a m n q,
    ∀ (K : PhyslibColdAtoms.Scattering.FlightNumbers),
      a ≤ K.a → m ≤ K.m → n ≤ K.n → q ≤ K.q → A.c ≤ K.r → K.Cover k ()
```

Hypotheses:

- `h : k.Waves`

### `PhyslibColdAtoms.Scattering.FlightNumbers.Bound.larger`

Larger numbers bound an atom as well.

```lean
theorem PhyslibColdAtoms.Scattering.FlightNumbers.Bound.larger
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  (b : K.Bound A) {a m n q : ℝ} (ha : K.a ≤ a) (hm : K.m ≤ m) (hn : K.n ≤ n) (hq : K.q ≤ q) :
  { a := a, m := m, n := n, r := K.r, q := q, w := K.w, σ := K.σ, ρ₀ := K.ρ₀, ρ₁ := K.ρ₁, τ := K.τ,
        N := K.N, V := K.V }.Bound
    A
```

Hypotheses:

- `b : K.Bound A`
- `ha : K.a ≤ a`
- `hm : K.m ≤ m`
- `hn : K.n ≤ n`
- `hq : K.q ≤ q`

### `PhyslibColdAtoms.Scattering.exists_covers`

**Numbers for both atoms of a pair and all their lasers**, with the same times.

```lean
theorem PhyslibColdAtoms.Scattering.exists_covers {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂} (h₁ : k₁.Waves) (h₂ : k₂.Waves)
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered) (b₁ : K.Bound A₁)
  (b₂ : K.Bound A₂) :
  ∃ K',
    (K'.σ = K.σ ∧ K'.ρ₀ = K.ρ₀ ∧ K'.ρ₁ = K.ρ₁ ∧ K'.τ = K.τ) ∧
      K'.Ordered ∧ K'.Bound A₁ ∧ K'.Bound A₂ ∧ K'.Cover k₁ () ∧ K'.Cover k₂ ()
```

Hypotheses:

- `h₁ : k₁.Waves`
- `h₂ : k₂.Waves`
- `o : K.Ordered`
- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`

## B. The lasers of the light

### `PhyslibColdAtoms.Scattering.AtomLasers.Waves.always`

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.Waves.always {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ : Type} [Fintype ρ] {B : ℝ} {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B}
  (h : k.Waves) {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ} {σ ρ₀ ρ' : ℝ} {hB : 1 ≤ B}
  {hM : (k.mirror ()).Apart C} {hS : ∀ (φ : ℝ), (k.split () φ).Apart C} :
  (k.always C σ ρ₀ ρ' hB hM hS).Waves
```

Hypotheses:

- `h : k.Waves`
- `hB : 1 ≤ B`
- `hM : (k.mirror ()).Apart C`
- `hS : ∀ (φ : ℝ), (k.split () φ).Apart C`

### `PhyslibColdAtoms.Scattering.LightAtom.PlaneFields`

**The beams of an atom are sums of plane waves in their fields**, the roots of their profiles.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (m n : ℝ) : Prop
```

Definition:

```lean
structure PlaneFields (A : FlyingAtom) (m n : ℝ) : Prop where
  mirror : WaveSum (fun v => ((√(A.mirrorProfile v) : ℝ) : ℂ)) m n
  split : WaveSum (fun v => ((√(A.splitProfile v) : ℝ) : ℂ)) m n
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.waves`

**The lasers of the whole atom, with the part of the light that turns against it, are sums of plane waves.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.waves {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} [Fintype ρ] [Fintype ε] {r : ρ → ℤ} {q : ε → Option ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r q} {D₁ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w w' V β Y gM gS a G m n : ℝ} {x : ℓ.Counter}
  (hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n) (f : x.Fast D₁ a G)
  (h : PhyslibColdAtoms.Scattering.Planar fun x => ℓ.around)
  (h' : PhyslibColdAtoms.Scattering.Planar ℓ.around') (c : ℓ.Beams D₁ B w w' V β Y gM gS) :
  (x.lasers c).Waves
```

Hypotheses:

- `hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n`
- `f : x.Fast D₁ a G`
- `h : PhyslibColdAtoms.Scattering.Planar fun x => ℓ.around`
- `h' : PhyslibColdAtoms.Scattering.Planar ℓ.around'`
- `c : ℓ.Beams D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.exists_ideal`

**How far the light of one atom is off**, with further couplings such as those of the virtual photons: `z` for the mirror pulse and `w` for the splitting pulse.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.exists_ideal
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ ε : Type} [Fintype ρ] [Fintype ε] [DecidableEq ρ]
  [DecidableEq ε] {r : ρ → ℤ} {q : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r q}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS a G : ℝ} {x : ℓ.Counter}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) (f : x.Fast D₁ a G) {σ ρ₀ ρ' : ℝ}
  (h₁ : A.mirror.duration ≤ σ) (h₂ : ρ₀ ≤ A.mirror.duration + A.delay)
  (h₃ : A.mirror.duration + A.delay + A.split.duration ≤ ρ') {C : Fin 2 ⊕ ρ ⊕ ε → Fin 2 ⊕ ρ ⊕ ε → ℂ}
  (i : ((x.lasers ⋯).mirror ()).Apart C) (i' : ∀ (φ : ℝ), ((x.lasers ⋯).split () φ).Apart C)
  {b v G' : ℝ} (S : (x.lasers ⋯).Shaken C D₁ b v G') :
  ∃ z u,
    0 ≤ z ∧
      0 ≤ u ∧
        2 * z + 4 * u =
            PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff ℓ w w' V β Y a G b v G' σ
              (ρ' - ρ₀) ∧
          ((x.lasers ⋯).always C σ ρ₀ ρ' ⋯ i i').Ideal D₁ σ ρ₀ ρ' z u
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `f : x.Fast D₁ a G`
- `h₁ : A.mirror.duration ≤ σ`
- `h₂ : ρ₀ ≤ A.mirror.duration + A.delay`
- `h₃ : A.mirror.duration + A.delay + A.split.duration ≤ ρ'`
- `i : ((x.lasers ⋯).mirror ()).Apart C`
- `i' : ∀ (φ : ℝ), ((x.lasers ⋯).split () φ).Apart C`
- `S : (x.lasers ⋯).Shaken C D₁ b v G'`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.planar`

All that couples the excited states and the further levels is a sum of plane waves.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.planar {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ : Type} {r : ρ → ℤ} {m n : ℝ} {X Γ K J : Type} [Fintype K] [DecidableEq K] {N : ℕ} {x : X → ℤ}
  {γ : Γ → ℤ} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : PhyslibColdAtoms.Scattering.Space3}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  (e : ℓ.InField M γ photon) (hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (ω : ℝ) :
  (PhyslibColdAtoms.Scattering.Planar fun x_1 =>
      (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around) ∧
    PhyslibColdAtoms.Scattering.Planar
      (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around'
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.waves`

**The whole electric dipole coupling is a sum of plane waves**: to the beams, and to the modes of the field.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.waves {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ : Type} [Fintype ρ] {r : ρ → ℤ} {D₁ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w w' V β Y gM gS a G m n : ℝ} {X Γ K J : Type} [Fintype X] [Fintype Γ] [Fintype K] [Fintype J]
  [DecidableEq K] {N : ℕ} {x : X → ℤ} {γ : Γ → ℤ} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : PhyslibColdAtoms.Scattering.Space3}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  (e : ℓ.InField M γ photon) (hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n)
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {ω : ℝ} {out : ∀ (f : J), (level f).block ≠ 0}
  (f : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).Fast D₁ a G)
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  (σ ρ₀ ρ' : ℝ) : (PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ out c σ ρ₀ ρ').Waves
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `f : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).Fast D₁ a G`
- `c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS`

## C. Gaussian beams

### `PhyslibColdAtoms.Scattering.sqrt_gaussian`

The field of a Gaussian beam is a Gaussian as well, wider by `√2`.

```lean
theorem PhyslibColdAtoms.Scattering.sqrt_gaussian (κ₀ : PhyslibColdAtoms.Scattering.Space3) (b : ℝ)
  (κ : PhyslibColdAtoms.Scattering.Space3) :
  √((PhyslibColdAtoms.Scattering.BeamProfile.gaussian κ₀ b).strength κ) =
    (PhyslibColdAtoms.Scattering.BeamProfile.gaussian κ₀ (√2 * b)).strength κ
```

### `PhyslibColdAtoms.Scattering.BraggBeams.IsGaussian.waves`

**A Gaussian beam is a sum of plane waves**, in its strength and in its field.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.IsGaussian.waves {B : PhyslibColdAtoms.Scattering.BraggBeams}
  {M : PhyslibColdAtoms.Scattering.TwoMasses} {P₀ p p' : PhyslibColdAtoms.Scattering.Space3}
  (h : B.IsGaussian M P₀ p p') (T₁ T₂ : ℝ) :
  ∃ m n,
    (PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m n ∧
        PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m n) ∧
      (PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑((B.flying₁ M P₀ p p' T₁).mirrorProfile v)) m
            n ∧
          PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑((B.flying₁ M P₀ p p' T₁).splitProfile v))
            m n) ∧
        PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑((B.flying₂ M P₀ p p' T₂).mirrorProfile v)) m
            n ∧
          PhyslibColdAtoms.Scattering.WaveSum (fun v => ↑((B.flying₂ M P₀ p p' T₂).splitProfile v))
            m n
```

Hypotheses:

- `h : B.IsGaussian M P₀ p p'`

### `PhyslibColdAtoms.Scattering.BraggBeams.IsGaussian.exists_flightNumbers`

**Pulses in Gaussian beams have finite numbers**, for any times `σ`, `ρ₀` and `ρ'` around them.

```lean
theorem PhyslibColdAtoms.Scattering.BraggBeams.IsGaussian.exists_flightNumbers
  {B : PhyslibColdAtoms.Scattering.BraggBeams} {M : PhyslibColdAtoms.Scattering.TwoMasses}
  {P₀ p p' : PhyslibColdAtoms.Scattering.Space3} (h : B.IsGaussian M P₀ p p') (hp : p ≠ p')
  {T₁ T₂ σ ρ₀ ρ' : ℝ} (r0 : 0 ≤ ρ₀) (g₁ : B.lasers.mirror₁.duration ≤ σ)
  (g₂ : B.lasers.mirror₂.duration ≤ σ) (j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁)
  (j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂)
  (g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ')
  (g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ') :
  ∃ K,
    (K.σ = σ ∧ K.ρ₀ = ρ₀ ∧ K.ρ₁ = ρ' ∧ K.τ = max σ ρ') ∧
      K.Ordered ∧ K.Bound (B.flying₁ M P₀ p p' T₁) ∧ K.Bound (B.flying₂ M P₀ p p' T₂)
```

Hypotheses:

- `h : B.IsGaussian M P₀ p p'`
- `hp : p ≠ p'`
- `r0 : 0 ≤ ρ₀`
- `g₁ : B.lasers.mirror₁.duration ≤ σ`
- `g₂ : B.lasers.mirror₂.duration ≤ σ`
- `j₁ : ρ₀ ≤ B.lasers.mirror₁.duration + T₁`
- `j₂ : ρ₀ ≤ B.lasers.mirror₂.duration + T₂`
- `g₃ : B.lasers.mirror₁.duration + T₁ + B.lasers.split₁.duration ≤ ρ'`
- `g₄ : B.lasers.mirror₂.duration + T₂ + B.lasers.split₂.duration ≤ ρ'`

## D. After a collision

### `PhyslibColdAtoms.Scattering.LongTail.exists_waves_flight_time`

**The flight time for lasers that are sums of plane waves.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_waves_flight_time
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G) {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {κ₁ κ₂ A : ℝ}
  (hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F)
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ) (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂))
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
  {S :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β)
  (aE :
    ∀ (i : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β)
  (aS : PhyslibColdAtoms.Scattering.EdgeArea S β)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯)
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₁ M P₀ p p' T₁) ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers (B.flying₂ M P₀ p p' T₂) ρ₂ Unit B₂} (h₁ : k₁.Waves)
  (h₂ : k₂.Waves) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ Z : ℝ}
  (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂) (hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z)
  (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁) (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  (window :
    ∀ (i : Fin 2 × Fin 2),
      ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε t : ℝ},
        0 < ε →
          K.τ ≤ t →
            (C * (1 + 1 / ε)) ^ 2 ≤ t →
              ∀ {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ},
                PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                    (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ →
                  ∀
                    {ψ :
                      Fin 2 × Fin 2 →
                        ↥(PhyslibColdAtoms.Scattering.Packet
                            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                              PhyslibColdAtoms.Scattering.Space3))},
                    (∀ (i : Fin 2 × Fin 2),
                        ↑↑(ψ i) =ᵐ[MeasureTheory.volume] fun κ =>
                          PhyslibQuantumMechanics.Bragg.ph
                              (t *
                                (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                                  ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                            PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ) →
                      ∀
                        {a b :
                          ℝ →
                            ℝ →
                              ℝ →
                                (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                                  ↥(PhyslibColdAtoms.Scattering.Packet
                                      (PhyslibColdAtoms.Scattering.Both
                                        PhyslibColdAtoms.Scattering.Space3
                                        PhyslibColdAtoms.Scattering.Space3))},
                        (∀ (φ₁ φ₂ : ℝ),
                            k₁.Flight k₂ () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) →
                          (∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend ψ) →
                            ∀ (a₀ a₁ b₀ b₁ : ℝ),
                              |PhyslibColdAtoms.Scattering.countCHSH
                                      (fun φ₁ φ₂ i j =>
                                        PhyslibColdAtoms.Scattering.countIn S
                                          (b φ₁ φ₂ K.ρ₁ (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                                      a₀ a₁ b₀ b₁ -
                                    PhyslibColdAtoms.Scattering.countCHSH
                                      (fun φ₁ φ₂ i j =>
                                        ∫ (κ :
                                          PhyslibColdAtoms.Scattering.Both
                                            PhyslibColdAtoms.Scattering.Space3
                                            PhyslibColdAtoms.Scattering.Space3) in
                                          S,
                                          PhyslibColdAtoms.Scattering.modelCount
                                            (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂
                                            (fun n => ↑↑(f n)) 0 i j κ)
                                      a₀ a₁ b₀ b₁| ≤
                                ε +
                                  32 * (Z * (2 + Z) * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2) /
                                    PhyslibColdAtoms.Scattering.pairsIn S f
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F`
- `o : K.Ordered`
- `b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)`
- `b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `mS : MeasurableSet S`
- `hβ : 0 ≤ β`
- `aE : ∀ (i : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β`
- `aS : PhyslibColdAtoms.Scattering.EdgeArea S β`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f`
- `h₁ : k₁.Waves`
- `h₂ : k₂.Waves`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `hZ : 2 * (z₁ + z₂) + 4 * (w₁ + w₂) ≤ Z`
- `i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁`
- `i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂`
- `window : ∀ (i : Fin 2 × Fin 2), ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`

### `PhyslibColdAtoms.Scattering.LongTail.exists_light_flight_time`

**The flight time for atoms with the whole electric dipole coupling** to the beams of light and to the modes of the quantum field. `Z` is how far the light of both atoms is off, `P = pairsIn S f` is the number of selected pairs per trial, and `f` is the final wave of the collision near the paths.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_light_flight_time
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂]
  [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁]
  [DecidableEq K₂] {N₁ N₂ : ℕ}
  [DecidableEq (ρ₁ ⊕ PhyslibColdAtoms.Scattering.Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁)]
  [DecidableEq (ρ₂ ⊕ PhyslibColdAtoms.Scattering.Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂)] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ}
  {M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁} {M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂}
  {photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3} {κ₁ κ₂ A : ℝ}
  (hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F)
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered)
  (B : PhyslibColdAtoms.Scattering.BraggBeams) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (T₁ T₂ : ℝ) (b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)) (b₂ : K.Bound (B.flying₂ M P₀ p p' T₂))
  {E :
    Fin 2 × Fin 2 → Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i))
  {S :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mS : MeasurableSet S) {β : ℝ} (hβ : 0 ≤ β)
  (aE :
    ∀ (i : Fin 2 × Fin 2),
      PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β)
  (aS : PhyslibColdAtoms.Scattering.EdgeArea S β)
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    f = fun i =>
      MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯)
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f)
  {ℓ₁ :
    PhyslibColdAtoms.Scattering.LightAtom (B.flying₁ M P₀ p p' T₁) r₁
      (PhyslibColdAtoms.Scattering.dressedRung x₁)}
  {ℓ₂ :
    PhyslibColdAtoms.Scattering.LightAtom (B.flying₂ M P₀ p p' T₂) r₂
      (PhyslibColdAtoms.Scattering.dressedRung x₂)}
  (e₁ : ℓ₁.InField M₁ γ₁ photon₁) (e₂ : ℓ₂.InField M₂ γ₂ photon₂) {m₁ n₁ m₂ n₂ : ℝ}
  (l₁ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁)
  (l₂ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂)
  {level₁ : J₁ → PhyslibColdAtoms.Scattering.Level K₁ N₁}
  {level₂ : J₂ → PhyslibColdAtoms.Scattering.Level K₂ N₂} {ω₁ ω₂ : ℝ}
  {out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0} {out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0}
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ d₁ v₁ G₁' w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ d₂ v₂ G₂' : ℝ}
  (c₁ :
    (PhyslibColdAtoms.Scattering.LightAtom.whole level₁ ℓ₁ M₁ ω₁).Careful D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁
      gS₁)
  (c₂ :
    (PhyslibColdAtoms.Scattering.LightAtom.whole level₂ ℓ₂ M₂ ω₂).Careful D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂
      gS₂)
  (f₁ : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₁ level₁ ℓ₁ M₁ ω₁ out₁).Fast D₁ a₁ G₁)
  (f₂ : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₂ level₂ ℓ₂ M₂ ω₂ out₂).Fast D₂ a₂ G₂)
  (S₁ :
    ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₁ level₁ ℓ₁ M₁ ω₁ out₁).lasers ⋯).Shaken
      (M₁.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r₁ x₁ γ₁ level₁)) D₁ d₁ v₁ G₁')
  (S₂ :
    ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₂ level₂ ℓ₂ M₂ ω₂ out₂).lasers ⋯).Shaken
      (M₂.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r₂ x₂ γ₂ level₂)) D₂ d₂ v₂ G₂')
  {Z : ℝ}
  (hZ :
    PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff
          (PhyslibColdAtoms.Scattering.LightAtom.whole level₁ ℓ₁ M₁ ω₁) w₁ w₁' V₁ β₁ Y₁ a₁ G₁ d₁ v₁
          G₁' K.σ (K.ρ₁ - K.ρ₀) +
        PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff
          (PhyslibColdAtoms.Scattering.LightAtom.whole level₂ ℓ₂ M₂ ω₂) w₂ w₂' V₂ β₂ Y₂ a₂ G₂ d₂ v₂
          G₂' K.σ (K.ρ₁ - K.ρ₀) ≤
      Z)
  (window :
    ∀ (i : Fin 2 × Fin 2),
      ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε t : ℝ},
        0 < ε →
          K.τ ≤ t →
            (C * (1 + 1 / ε)) ^ 2 ≤ t →
              ∀ {Φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ},
                PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                    (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) Φ →
                  ∀
                    {ψ :
                      Fin 2 × Fin 2 →
                        ↥(PhyslibColdAtoms.Scattering.Packet
                            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                              PhyslibColdAtoms.Scattering.Space3))},
                    (∀ (i : Fin 2 × Fin 2),
                        ↑↑(ψ i) =ᵐ[MeasureTheory.volume] fun κ =>
                          PhyslibQuantumMechanics.Bragg.ph
                              (t *
                                (![0, (B.flying₁ M P₀ p p' T₁).freq] i.1 +
                                  ![0, (B.flying₂ M P₀ p p' T₂).freq] i.2)) *
                            PhyslibColdAtoms.Scattering.nearSelected p p' (E i) Φ i κ) →
                      ∀
                        {a b :
                          ℝ →
                            ℝ →
                              ℝ →
                                (Fin 2 ⊕
                                      ρ₁ ⊕ PhyslibColdAtoms.Scattering.Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁) ×
                                    (Fin 2 ⊕
                                      ρ₂ ⊕ PhyslibColdAtoms.Scattering.Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂) →
                                  ↥(PhyslibColdAtoms.Scattering.Packet
                                      (PhyslibColdAtoms.Scattering.Both
                                        PhyslibColdAtoms.Scattering.Space3
                                        PhyslibColdAtoms.Scattering.Space3))},
                        (∀ (φ₁ φ₂ : ℝ),
                            (PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ₁ out₁ ⋯ K.σ K.ρ₀
                                  K.ρ₁).Flight
                              (PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ₂ out₂ ⋯ K.σ K.ρ₀
                                K.ρ₁)
                              () () t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ (a φ₁ φ₂) (b φ₁ φ₂)) →
                          (∀ (φ₁ φ₂ : ℝ), a φ₁ φ₂ 0 = PhyslibColdAtoms.Scattering.extend ψ) →
                            ∀ (a₀ a₁ b₀ b₁ : ℝ),
                              |PhyslibColdAtoms.Scattering.countCHSH
                                      (fun φ₁ φ₂ i j =>
                                        PhyslibColdAtoms.Scattering.countIn S
                                          (b φ₁ φ₂ K.ρ₁ (PhyslibColdAtoms.Scattering.rung₂ (i, j))))
                                      a₀ a₁ b₀ b₁ -
                                    PhyslibColdAtoms.Scattering.countCHSH
                                      (fun φ₁ φ₂ i j =>
                                        ∫ (κ :
                                          PhyslibColdAtoms.Scattering.Both
                                            PhyslibColdAtoms.Scattering.Space3
                                            PhyslibColdAtoms.Scattering.Space3) in
                                          S,
                                          PhyslibColdAtoms.Scattering.modelCount
                                            (B.flying₁ M P₀ p p' T₁) (B.flying₂ M P₀ p p' T₂) φ₁ φ₂
                                            (fun n => ↑↑(f n)) 0 i j κ)
                                      a₀ a₁ b₀ b₁| ≤
                                ε +
                                  32 * (Z * (2 + Z) * PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2) /
                                    PhyslibColdAtoms.Scattering.pairsIn S f
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume`
- `hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G`
- `hF : PhyslibColdAtoms.Scattering.SmoothBeam κ₁ κ₂ A F`
- `o : K.Ordered`
- `b₁ : K.Bound (B.flying₁ M P₀ p p' T₁)`
- `b₂ : K.Bound (B.flying₂ M P₀ p p' T₂)`
- `mE : ∀ (i : Fin 2 × Fin 2), MeasurableSet (E i)`
- `mS : MeasurableSet S`
- `hβ : 0 ≤ β`
- `aE : ∀ (i : Fin 2 × Fin 2), PhyslibColdAtoms.Scattering.EdgeArea (PhyslibColdAtoms.Scattering.bothIn (E i)) β`
- `aS : PhyslibColdAtoms.Scattering.EdgeArea S β`
- `hf : f = fun i => MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.nearSelected p p' (E i) G i) ⋯`
- `hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f`
- `e₁ : ℓ₁.InField M₁ γ₁ photon₁`
- `e₂ : ℓ₂.InField M₂ γ₂ photon₂`
- `l₁ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁`
- `l₂ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂`
- `out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0`
- `out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0`
- `c₁ : (PhyslibColdAtoms.Scattering.LightAtom.whole level₁ ℓ₁ M₁ ω₁).Careful D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `c₂ : (PhyslibColdAtoms.Scattering.LightAtom.whole level₂ ℓ₂ M₂ ω₂).Careful D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂`
- `f₁ : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₁ level₁ ℓ₁ M₁ ω₁ out₁).Fast D₁ a₁ G₁`
- `f₂ : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₂ level₂ ℓ₂ M₂ ω₂ out₂).Fast D₂ a₂ G₂`
- `S₁ : ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₁ level₁ ℓ₁ M₁ ω₁ out₁).lasers ⋯).Shaken (M₁.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r₁ x₁ γ₁ level₁)) D₁ d₁ v₁ G₁'`
- `S₂ : ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ₂ level₂ ℓ₂ M₂ ω₂ out₂).lasers ⋯).Shaken (M₂.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r₂ x₂ γ₂ level₂)) D₂ d₂ v₂ G₂'`
- `hZ : PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff (PhyslibColdAtoms.Scattering.LightAtom.whole level₁ ℓ₁ M₁ ω₁) w₁ w₁' V₁ β₁ Y₁ a₁ G₁ d₁ v₁ G₁' K.σ (K.ρ₁ - K.ρ₀) + PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff (PhyslibColdAtoms.Scattering.LightAtom.whole level₂ ℓ₂ M₂ ω₂) w₂ w₂' V₂ β₂ Y₂ a₂ G₂ d₂ v₂ G₂' K.σ (K.ρ₁ - K.ρ₀) ≤ Z`
- `window : ∀ (i : Fin 2 × Fin 2), ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`

## E. Such light exists

### `PhyslibColdAtoms.Scattering.exists_dipole_beams_flight_time`

**Light that is good enough for flights of a finite time exists**, for any `ε > 0`. The first part is that of `exists_dipole_beams`: pulses in Gaussian beams, and atoms with the whole electric dipole coupling to these beams and to the modes `M₁` and `M₂`. From some frequency `ω₀` on the lasers of both atoms are off by at most `ε`.
Then for any smooth beam of pairs and any selections in the window with an edge of finite area there is a number `C`, and every flight of a time `t ≥ (C (1 + 1/ε'))²` has an `S` within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model for the final momenta. `P` is the number of selected pairs per trial, and `‖f‖²` that of all pairs near the paths.

```lean
theorem PhyslibColdAtoms.Scattering.exists_dipole_beams_flight_time {ε : ℝ} (hε : 0 < ε) :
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
                          ∀ (photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3)
                            (red₁ red₂ : Bool) {K₁ K₂ : Type} [inst : Fintype K₁]
                            [inst_1 : Fintype K₂] [inst_2 : DecidableEq K₁]
                            [inst_3 : DecidableEq K₂]
                            (M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁)
                            (M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂),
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
                                                ∀ {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type}
                                                  [inst_4 : Fintype ρ₁] [inst_5 : Fintype ρ₂]
                                                  [inst_6 : Fintype X₁] [inst_7 : Fintype X₂]
                                                  [inst_8 : Fintype Γ₁] [inst_9 : Fintype Γ₂]
                                                  [inst_10 : Fintype J₁] [inst_11 : Fintype J₂]
                                                  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ}
                                                  {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ}
                                                  (N₁ N₂ : ℕ), ⋯
```

Hypotheses:

- `hε : 0 < ε`
