# The flight time for atoms in the quantum field at all times

Module `PhyslibColdAtoms.Scattering.FieldFlightTime`, source [`PhyslibColdAtoms/Scattering/FieldFlightTime.lean`](../../../PhyslibColdAtoms/Scattering/FieldFlightTime.lean).

## Overview

This file puts the results on the pulses and on the way between them together. The two atoms of a pair couple to the electric field of the beams during the pulses, and to the modes of the quantum field all the time from the start of the first pulse to the end of the last one. No rotating-wave approximation is made at any time.

## Key results

* `LightAtom.exists_cover_all` : one set of numbers bounds the lasers of an atom for all light within some `q`, whatever its frequency. So the flight time doesn't depend on the frequency.
* `LongTail.exists_field_flight` : the flight time for a pair in light that is good enough, for all light within `q` at once.
* `exists_field_flight_time` : **such light exists, for any `ε > 0`. There is a number `C`, for every flight of at least the time `(C (1 + 1/ε'))²` there is a frequency, and for light of a higher frequency `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model.**

## Hypotheses

Those of `LightFlightTime` for the pulses and the pair, and of `FieldWay` for the flight between them. The frequency that is needed depends on the flight time, since the bound counts the whole shift of the energy by the field, also the part that is the same for both paths of an atom.

## A. The same numbers for all frequencies of the light

### `PhyslibColdAtoms.Scattering.Planar.congr`

Equal families of lasers are sums of plane waves together.

```lean
theorem PhyslibColdAtoms.Scattering.Planar.congr.{u_1, u_2, u_3} {ι : Type u_1} {Φ : Type u_2}
  {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [MeasurableSpace S]
  {L L' : Φ → PhyslibColdAtoms.Scattering.Lasers ι S} (e : ∀ (φ : Φ), L' φ = L φ)
  (h : PhyslibColdAtoms.Scattering.Planar L) : PhyslibColdAtoms.Scattering.Planar L'
```

Hypotheses:

- `e : ∀ (φ : Φ), L' φ = L φ`
- `h : PhyslibColdAtoms.Scattering.Planar L`

### `PhyslibColdAtoms.Scattering.exists_cover_all`

**One set of numbers for many lasers of an atom**, when they are sums of plane waves with common bounds and the slopes of their energies have a common bound.

```lean
theorem PhyslibColdAtoms.Scattering.exists_cover_all.{u_1} {Ψ : Type u_1}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ : Type} [Fintype ρ] {B : ℝ}
  {k : Ψ → PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B}
  (kin :
    ∀ (w : Ψ) (i : Fin 2 ⊕ ρ), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ A.c ((k w).energy i))
  {q : ℝ} (q0 : 0 ≤ q)
  (kick :
    ∀ (w : Ψ) (i j : Fin 2 ⊕ ρ) (κ κ' : PhyslibColdAtoms.Scattering.Space3),
      |(k w).energy i κ - (k w).energy j κ - ((k w).energy i κ' - (k w).energy j κ')| ≤
        2 * A.c * q * ‖κ - κ'‖)
  (mirror : PhyslibColdAtoms.Scattering.Planar fun w => (k w).mirror ())
  (split : PhyslibColdAtoms.Scattering.Planar fun p => (k p.1).split () p.2) :
  ∃ a m n,
    ∀ (w : Ψ) (K : PhyslibColdAtoms.Scattering.FlightNumbers),
      a ≤ K.a → m ≤ K.m → n ≤ K.n → q ≤ K.q → A.c ≤ K.r → K.Cover (k w) ()
```

Hypotheses:

- `kin : ∀ (w : Ψ) (i : Fin 2 ⊕ ρ), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ A.c ((k w).energy i)`
- `q0 : 0 ≤ q`
- `kick : ∀ (w : Ψ) (i j : Fin 2 ⊕ ρ) (κ κ' : PhyslibColdAtoms.Scattering.Space3), |(k w).energy i κ - (k w).energy j κ - ((k w).energy i κ' - (k w).energy j κ')| ≤ 2 * A.c * q * ‖κ - κ'‖`
- `mirror : PhyslibColdAtoms.Scattering.Planar fun w => (k w).mirror ()`
- `split : PhyslibColdAtoms.Scattering.Planar fun p => (k p.1).split () p.2`

### `PhyslibColdAtoms.Scattering.LightAtom.exists_kick_all`

The slopes of the energies don't depend on the frequency of the light, and one bound holds for all light within `q` with the detuning `D`.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_kick_all (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K]
  {N : ℕ} (r : ρ → ℤ) (x : X → ℤ) (γ : Γ → ℤ) (D q : ℝ)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) :
  ∃ u,
    0 ≤ u ∧
      ∀ {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
        {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)},
        ℓ.InField M γ photon →
          ℓ.mirror.D = D →
            M.Within photon q →
              ∀ (ω : ℝ) (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
                (κ κ' : PhyslibColdAtoms.Scattering.Space3),
                |PhyslibColdAtoms.Scattering.allEnergies (A.rungEnergy r)
                          (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around.energy i
                          κ -
                        PhyslibColdAtoms.Scattering.allEnergies (A.rungEnergy r)
                          (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around.energy j
                          κ -
                      (PhyslibColdAtoms.Scattering.allEnergies (A.rungEnergy r)
                          (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around.energy i
                          κ' -
                        PhyslibColdAtoms.Scattering.allEnergies (A.rungEnergy r)
                          (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around.energy j
                          κ')| ≤
                  2 * A.c * u * ‖κ - κ'‖
```

### `PhyslibColdAtoms.Scattering.LightAtom.planar_all`

What couples the excited states and the further levels, for all light within `q` at once.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.planar_all {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ X Γ K J : Type} [Fintype K] [DecidableEq K] {N : ℕ} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {F F' : PhyslibColdAtoms.Scattering.LightFields} {q m n : ℝ}
  (hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) {Ψ : Type}
  {M : Ψ → PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : Ψ → PhyslibColdAtoms.Scattering.Space3}
  {ℓ : Ψ → PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  (e : ∀ (w : Ψ), (ℓ w).InField (M w) γ (photon w)) (hF : ∀ (w : Ψ), (ℓ w).mirror = F)
  (hF' : ∀ (w : Ψ), (ℓ w).split = F') (within : ∀ (w : Ψ), (M w).Within (photon w) q) (ω : Ψ → ℝ) :
  (PhyslibColdAtoms.Scattering.Planar fun w =>
      (PhyslibColdAtoms.Scattering.LightAtom.whole level (ℓ w) (M w) (ω w)).around) ∧
    PhyslibColdAtoms.Scattering.Planar fun p =>
      (PhyslibColdAtoms.Scattering.LightAtom.whole level (ℓ p.1) (M p.1) (ω p.1)).around' p.2
```

Hypotheses:

- `hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n`
- `e : ∀ (w : Ψ), (ℓ w).InField (M w) γ (photon w)`
- `hF : ∀ (w : Ψ), (ℓ w).mirror = F`
- `hF' : ∀ (w : Ψ), (ℓ w).split = F'`
- `within : ∀ (w : Ψ), (M w).Within (photon w) q`

### `PhyslibColdAtoms.Scattering.LightAtom.exists_cover_all`

**The whole electric dipole coupling has one set of numbers for all light within `q`** that comes in the fields `F` and `F'`, whatever its frequency.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_cover_all {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K]
  {N : ℕ} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {F F' : PhyslibColdAtoms.Scattering.LightFields}
  {q m n : ℝ} (hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n)
  {level : J → PhyslibColdAtoms.Scattering.Level K N} (out : ∀ (f : J), (level f).block ≠ 0)
  {Ψ : Type} {M : Ψ → PhyslibColdAtoms.Scattering.FieldModes K}
  {photon : Ψ → PhyslibColdAtoms.Scattering.Space3}
  {ℓ : Ψ → PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  (e : ∀ (i : Ψ), (ℓ i).InField (M i) γ (photon i)) (hF : ∀ (i : Ψ), (ℓ i).mirror = F)
  (hF' : ∀ (i : Ψ), (ℓ i).split = F') (within : ∀ (i : Ψ), (M i).Within (photon i) q) {ω : Ψ → ℝ}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c :
    ∀ (i : Ψ),
      (PhyslibColdAtoms.Scattering.LightAtom.whole level (ℓ i) (M i) (ω i)).Beams D₁ B w w' V β Y gM
        gS)
  (fast :
    ∀ (i : Ψ),
      ∃ a G,
        (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level (ℓ i) (M i) (ω i) out).Fast D₁ a
          G)
  (σ ρ₀ ρ' : ℝ) :
  ∃ a m n q,
    ∀ (i : Ψ) (K_1 : PhyslibColdAtoms.Scattering.FlightNumbers),
      a ≤ K_1.a →
        m ≤ K_1.m →
          n ≤ K_1.n →
            q ≤ K_1.q →
              A.c ≤ K_1.r →
                K_1.Cover (PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ out ⋯ σ ρ₀ ρ') ()
```

Hypotheses:

- `hA : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields A m n`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `e : ∀ (i : Ψ), (ℓ i).InField (M i) γ (photon i)`
- `hF : ∀ (i : Ψ), (ℓ i).mirror = F`
- `hF' : ∀ (i : Ψ), (ℓ i).split = F'`
- `within : ∀ (i : Ψ), (M i).Within (photon i) q`
- `c : ∀ (i : Ψ), (PhyslibColdAtoms.Scattering.LightAtom.whole level (ℓ i) (M i) (ω i)).Beams D₁ B w w' V β Y gM gS`
- `fast : ∀ (i : Ψ), ∃ a G, (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level (ℓ i) (M i) (ω i) out).Fast D₁ a G`

## B. The flight time

### `PhyslibColdAtoms.Scattering.exists_larger`

Numbers for both atoms of a pair, with the same times.

```lean
theorem PhyslibColdAtoms.Scattering.exists_larger {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (o : K.Ordered) (b₁ : K.Bound A₁)
  (b₂ : K.Bound A₂) (a₁ m₁ n₁ q₁ a₂ m₂ n₂ q₂ : ℝ) :
  ∃ K',
    (K'.σ = K.σ ∧ K'.ρ₀ = K.ρ₀ ∧ K'.ρ₁ = K.ρ₁ ∧ K'.τ = K.τ) ∧
      K'.Ordered ∧
        K'.Bound A₁ ∧
          K'.Bound A₂ ∧
            (a₁ ≤ K'.a ∧ m₁ ≤ K'.m ∧ n₁ ≤ K'.n ∧ q₁ ≤ K'.q) ∧
              a₂ ≤ K'.a ∧ m₂ ≤ K'.m ∧ n₂ ≤ K'.n ∧ q₂ ≤ K'.q
```

Hypotheses:

- `o : K.Ordered`
- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`

### `PhyslibColdAtoms.Scattering.LightAtom.Good`

**What light that is good enough gives for an atom of a pair**, for one frequency: how far each pulse is off, and that the steps far from the resonance are bounded.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Good {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K]
  {N : ℕ} [DecidableEq (ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)] {r : ρ → ℤ}
  {x : X → ℤ} (γ : Γ → ℤ) (M : PhyslibColdAtoms.Scattering.FieldModes K)
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  {level : J → PhyslibColdAtoms.Scattering.Level K N} (out : ∀ (f : J), (level f).block ≠ 0) (ω : ℝ)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (σ ρ₀ ρ' : ℝ) {B w w' V β Y gM gS : ℝ}
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  (z u : ℝ) : Prop
```

Definition:

```lean
structure LightAtom.Good {A : FlyingAtom} {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K] {N : ℕ} [DecidableEq (ρ ⊕ (Dressed X Γ K N ⊕ J))] {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ) (M : FieldModes K) (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) {level : J → Level K N}
    (out : ∀ f, (level f).block ≠ 0) (ω : ℝ) (D₁ : Set Space3) (σ ρ₀ ρ' : ℝ) {B w w' V β Y gM gS : ℝ} (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (z u : ℝ) : Prop where
  z_nonneg : 0 ≤ z
  u_nonneg : 0 ≤ u
  fast : ∃ a G, (ℓ.wholeCounter γ level M ω out).Fast D₁ a G
  ideal : (LightAtom.dipoleLasers γ out c σ ρ₀ ρ').Ideal D₁ σ ρ₀ ρ' z u
```

### `PhyslibColdAtoms.Scattering.LightAtom.exists_good`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_good {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ X Γ K J : Type} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype K] [Fintype J] [DecidableEq K]
  {N : ℕ} [d' : DecidableEq (ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)] {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {out : ∀ (f : J), (level f).block ≠ 0} {ω : ℝ}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {σ ρ₀ ρ' B w w' V β Y gM gS a G b v G' : ℝ}
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Careful D₁ B w w' V β Y gM gS)
  (f : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).Fast D₁ a G)
  (S :
    ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers ⋯).Shaken
      (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level)) D₁ b v G')
  (h₁ : A.mirror.duration ≤ σ) (h₂ : ρ₀ ≤ A.mirror.duration + A.delay)
  (h₃ : A.mirror.duration + A.delay + A.split.duration ≤ ρ') :
  ∃ z u,
    2 * z + 4 * u =
        PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff
          (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω) w w' V β Y a G b v G' σ
          (ρ' - ρ₀) ∧
      PhyslibColdAtoms.Scattering.LightAtom.Good γ M ℓ out ω D₁ σ ρ₀ ρ' ⋯ z u
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`
- `c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Careful D₁ B w w' V β Y gM gS`
- `f : (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).Fast D₁ a G`
- `S : ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers ⋯).Shaken (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level)) D₁ b v G'`
- `h₁ : A.mirror.duration ≤ σ`
- `h₂ : ρ₀ ≤ A.mirror.duration + A.delay`
- `h₃ : A.mirror.duration + A.delay + A.split.duration ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LongTail.exists_field_flight`

**The flight time for two atoms that feel the quantum field at all times**, for all light within `q` that comes in the fields `F₁`, `F₁'`, `F₂` and `F₂'` and is off by at most `ε/2`. `C` depends neither on the frequency of the light nor on the momenta of its photons nor on the modes. The frequency that the flight needs depends on the time `t`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_field_flight {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) MeasureTheory.volume)
  {G : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hG : PhyslibColdAtoms.Scattering.LongTail.IsFinal hR hD M F G)
  {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ K₁ K₂ J₁ J₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype X₁] [Fintype X₂]
  [Fintype Γ₁] [Fintype Γ₂] [Fintype K₁] [Fintype K₂] [Fintype J₁] [Fintype J₂] [DecidableEq K₁]
  [DecidableEq K₂] {N₁ N₂ : ℕ}
  [DecidableEq (ρ₁ ⊕ PhyslibColdAtoms.Scattering.Dressed X₁ Γ₁ K₁ N₁ ⊕ J₁)]
  [DecidableEq (ρ₂ ⊕ PhyslibColdAtoms.Scattering.Dressed X₂ Γ₂ K₂ N₂ ⊕ J₂)] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ} {γ₂ : Γ₂ → ℤ} {κ₁ κ₂ A : ℝ}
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
  (hP : 0 < PhyslibColdAtoms.Scattering.pairsIn S f) {m₁ n₁ m₂ n₂ : ℝ}
  (l₁ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁)
  (l₂ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂)
  {level₁ : J₁ → PhyslibColdAtoms.Scattering.Level K₁ N₁}
  {level₂ : J₂ → PhyslibColdAtoms.Scattering.Level K₂ N₂} (out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0)
  (out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {R' : ℝ} (hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R') (hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R')
  (window :
    ∀ (i : Fin 2 × Fin 2),
      ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂)
  (F₁ F₁' F₂ F₂' : PhyslibColdAtoms.Scattering.LightFields)
  (q C₁ C₂ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∃ C,
    0 ≤ C ∧
      ∀ {ε' t : ℝ},
        0 < ε' →
          K.τ ≤ t →
            (C * (1 + 1 / ε')) ^ 2 ≤ t →
              ∃ ω',
                ∀ ω₁ ≥ ω',
                  ∀ ω₂ ≥ ω',
                    ∀ {M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁}
                      {M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂}
                      {photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3}
                      {ℓ₁ :
                        PhyslibColdAtoms.Scattering.LightAtom (B.flying₁ M P₀ p p' T₁) r₁
                          (PhyslibColdAtoms.Scattering.dressedRung x₁)}
                      {ℓ₂ :
                        PhyslibColdAtoms.Scattering.LightAtom (B.flying₂ M P₀ p p' T₂) r₂
                          (PhyslibColdAtoms.Scattering.dressedRung x₂)},
                      ℓ₁.InField M₁ γ₁ photon₁ →
                        ℓ₂.InField M₂ γ₂ photon₂ →
                          ℓ₁.mirror = F₁ →
                            ℓ₁.split = F₁' →
                              ℓ₂.mirror = F₂ →
                                ℓ₂.split = F₂' →
                                  M₁.Within photon₁ q →
                                    M₂.Within photon₂ q →
                                      ∀
                                        (c₁ :
                                          (PhyslibColdAtoms.Scattering.LightAtom.whole level₁ ℓ₁ M₁
                                                ω₁).Beams
                                            D₁ C₁ w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
                                        (c₂ :
                                          (PhyslibColdAtoms.Scattering.LightAtom.whole level₂ ℓ₂ M₂
                                                ω₂).Beams
                                            D₂ C₂ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂)
                                        {z₁ u₁ z₂ u₂ : ℝ},
                                        PhyslibColdAtoms.Scattering.LightAtom.Good γ₁ M₁ ℓ₁ out₁ ω₁
                                            D₁ K.σ K.ρ₀ K.ρ₁ c₁ z₁ u₁ →
                                          PhyslibColdAtoms.Scattering.LightAtom.Good γ₂ M₂ ℓ₂ out₂
                                              ω₂ D₂ K.σ K.ρ₀ K.ρ₁ c₂ z₂ u₂ →
                                            2 * (z₁ + z₂) + 4 * (u₁ + u₂) ≤ ε / 2 →
                                              ∀
                                                {Φ :
                                                  PhyslibColdAtoms.Scattering.Space3 →
                                                    PhyslibColdAtoms.Scattering.Space3 → ℂ},
                                                PhyslibColdAtoms.Scattering.IsWaveOfPair M t
                                                    (fun P =>
                                                      ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight
                                                              hR hD ⋯ t)
                                                            (F P)))
                                                    Φ →
                                                  ∀
                                                    {ψ :
                                                      Fin 2 × Fin 2 →
                                                        ↥(PhyslibColdAtoms.Scattering.Packet
                                                            (PhyslibColdAtoms.Scattering.Both
                                                              PhyslibColdAtoms.Scattering.Space3
                                                              PhyslibColdAtoms.Scattering.Space3))},
                                                    (∀ (i : Fin 2 × Fin 2),
                                                        ↑↑(ψ i) =ᵐ[MeasureTheory.volume] fun κ =>
                                                          PhyslibQuantumMechanics.Bragg.ph
                                                              (t *
                                                                (![0, (B.flying₁ M P₀ p p' T₁).freq]
                                                                    i.1 +
                                                                  ![0,
                                                                      (B.flying₂ M P₀ p p' T₂).freq]
                                                                    i.2)) *
                                                            PhyslibColdAtoms.Scattering.nearSelected
                                                              p p' (E i) Φ i κ) →
                                                      ∀
                                                        {a c b :
                                                          ℝ →
                                                            ℝ →
                                                              ℝ →
                                                                (Fin 2 ⊕
                                                                      ρ₁ ⊕
                                                                        PhyslibColdAtoms.Scattering.Dressed
                                                                            X₁ Γ₁ K₁ N₁ ⊕
                                                                          J₁) ×
                                                                    (Fin 2 ⊕
                                                                      ρ₂ ⊕
                                                                        PhyslibColdAtoms.Scattering.Dressed
                                                                            X₂ Γ₂ K₂ N₂ ⊕
                                                                          J₂) →
                                                                  ↥(PhyslibColdAtoms.Scattering.Packet
                                                                      (PhyslibColdAtoms.Scattering.Both
                                                                        PhyslibColdAtoms.Scattering.Space3
                                                                        PhyslibColdAtoms.Scattering.Space3))},
                                                        (∀ (φ₁ φ₂ : ℝ),
                                                            PhyslibColdAtoms.Scattering.WayPulses
                                                              ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                    γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).mirror
                                                                ())
                                                              (PhyslibColdAtoms.Scattering.LightAtom.onTheWay
                                                                γ₁ level₁ ℓ₁ M₁ ω₁ K.σ (t + K.ρ₀))
                                                              ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                    γ₁ out₁ c₁ K.σ K.ρ₀ K.ρ₁).split
                                                                () φ₁)
                                                              ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                    γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).mirror
                                                                ())
                                                              (PhyslibColdAtoms.Scattering.LightAtom.onTheWay
                                                                γ₂ level₂ ℓ₂ M₂ ω₂ K.σ (t + K.ρ₀))
                                                              ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers
                                                                    γ₂ out₂ c₂ K.σ K.ρ₀ K.ρ₁).split
                                                                () φ₂)
                                                              t (2 * t) K.σ K.ρ₀ K.ρ₁ (a φ₁ φ₂)
                                                              (c φ₁ φ₂) (b φ₁ φ₂)) →
                                                          (∀ (φ₁ φ₂ : ℝ),
                                                              a φ₁ φ₂ 0 =
                                                                PhyslibColdAtoms.Scattering.extend
                                                                  ψ) →
                                                            ∀ (a₀ a₁ b₀ b₁ : ℝ),
                                                              |PhyslibColdAtoms.Scattering.countCHSH
                                                                      (fun φ₁ φ₂ i j =>
                                                                        PhyslibColdAtoms.Scattering.countIn
                                                                          S
                                                                          (b φ₁ φ₂ K.ρ₁
                                                                            (PhyslibColdAtoms.Scattering.rung₂
                                                                              (i, j))))
                                                                      a₀ a₁ b₀ b₁ -
                                                                    PhyslibColdAtoms.Scattering.countCHSH
                                                                      (fun φ₁ φ₂ i j =>
                                                                        ∫ (κ :
                                                                          PhyslibColdAtoms.Scattering.Both
                                                                            PhyslibColdAtoms.Scattering.Space3
                                                                            PhyslibColdAtoms.Scattering.Space3) in
                                                                          S,
                                                                          PhyslibColdAtoms.Scattering.modelCount
                                                                            (B.flying₁ M P₀ p p' T₁)
                                                                            (B.flying₂ M P₀ p p' T₂)
                                                                            φ₁ φ₂ (fun n => ↑↑(f n))
                                                                            0 i j κ)
                                                                      a₀ a₁ b₀ b₁| ≤
                                                                ε' +
                                                                  32 *
                                                                      (ε * (2 + ε) *
                                                                        PhyslibColdAtoms.Scattering.sizeOf₂
                                                                            f ^
                                                                          2) /
                                                                    PhyslibColdAtoms.Scattering.pairsIn
                                                                      S f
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
- `l₁ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₁ M P₀ p p' T₁) m₁ n₁`
- `l₂ : PhyslibColdAtoms.Scattering.LightAtom.PlaneFields (B.flying₂ M P₀ p p' T₂) m₂ n₂`
- `out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0`
- `out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0`
- `hD₁ : ∀ κ ∈ D₁, ‖κ‖ ≤ R'`
- `hD₂ : ∀ κ ∈ D₂, ‖κ‖ ≤ R'`
- `window : ∀ (i : Fin 2 × Fin 2), ∀ κ ∈ PhyslibColdAtoms.Scattering.bothIn (E i), WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_field_flight_time`

**`S` for two atoms that feel the quantum field at all times**, from the start of the mirror pulses to the end of the splitting pulses, also on the long flight between them. For any `ε > 0` there are pulses in Gaussian beams and atoms in the field, as in `exists_dipole_beams`. For any smooth beam of pairs and any selections in the window
with an edge of finite area there is a number `C`. For every flight of a time `t ≥ (C (1 + 1/ε'))²` there is a frequency `ω₁`, and for light of a higher frequency `S` is within `ε' + 32 ε (2 + ε) ‖f‖²/P` of that of the model for the final momenta. `C` doesn't depend on the frequency. `P` is the number of selected pairs per trial, and `‖f‖²`
that of all pairs near the paths.

```lean
theorem PhyslibColdAtoms.Scattering.exists_field_flight_time {ε : ℝ} (hε : 0 < ε) :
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
