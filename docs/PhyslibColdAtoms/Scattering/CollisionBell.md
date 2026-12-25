# A Bell test on the atoms of a colliding wave packet

Module `PhyslibColdAtoms.Scattering.CollisionBell`, source [`PhyslibColdAtoms/Scattering/CollisionBell.lean`](../../../PhyslibColdAtoms/Scattering/CollisionBell.lean).

## Overview

Two atoms collide as a wave packet, with a hard core and the whole `1/r⁶` tail. Long after the collision, at the
time `t`, a mirror pulse exchanges the relative momenta `p + x` and `p' + x` with `|p| = |p'|`, and at
`2t` a `π/2` pulse on each atom mixes them. The offsets `x` lie in a selection `B` that the detectors
do not resolve. The correlation of the outcomes settles for `t → ∞` to that of the stationary amplitude `f`.
At low energy and for small selections `S` comes as close to `2√2` as one likes.

## Key results

* `LongTail.collisionBranch` : the momentum amplitude in one selection, at the time of the last pulse.
* `LongTail.tendsto_collision_bellS` : **`S` settles**, for any selection that holds some of the atoms, and any
  four laser phases.
* `LongTail.collision_chsh` : the best value is `2√2 𝒱`, with the contrast `𝒱` of `outMomenta`.
* `LongTail.collision_chsh_small` : for small selections it is that of two directions of `scatteredMomenta`.
* `LongTail.chsh_scatteredMomenta_ge` : a bound for this from `|f - f₀| ≤ δ` on the packet.
* `SixTail.collision_chsh_near_max` : **a slow colliding packet gives `S > 2√2 - δ`**.

## Hypotheses

Those of `PacketParts` for the potential and the packet. The packet has no amplitude at `p` and `p'`
themselves. The selection holds some of the atoms: its weight in `outMomenta` is not zero. The pulses are
ideal, act long after the collision, and couple only `p + x` and `p' + x`. The two atoms get opposite momenta
from them, so the total momentum drops out if the wave is a product `g(P) φ(K)` (`visibility_total`); a wave in
which the total and the relative momentum are correlated is not covered. A real test needs two different
directions, and selections so small that they do not meet. The low-energy
statement needs the conditions of `SixTail`, a scattering length that is finite and not zero, and a beam whose
amplitudes do not cancel in the sum over its directions.

### `PhyslibColdAtoms.Scattering.conj_energyPhase_mul`

```lean
theorem PhyslibColdAtoms.Scattering.conj_energyPhase_mul (c t k : ℝ) :
  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t k) *
      PhyslibColdAtoms.Scattering.energyPhase c t k =
    1
```

### `PhyslibColdAtoms.Scattering.aestronglyMeasurable_energyPhase`

```lean
theorem PhyslibColdAtoms.Scattering.aestronglyMeasurable_energyPhase (c t : ℝ)
  (p : PhyslibColdAtoms.Scattering.Space3)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.AEStronglyMeasurable (fun x => PhyslibColdAtoms.Scattering.energyPhase c t ‖p + x‖)
    ν
```

### `PhyslibColdAtoms.Scattering.echoBranch`

The momentum amplitudes `M` in the selection at `p`, after a mirror pulse that takes them to `p'` and the
same time of flight `t` again.

```lean
def PhyslibColdAtoms.Scattering.echoBranch (c t : ℝ) (M : PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def echoBranch (c t : ℝ) (M : Space3 → ℂ) (p p' x : Space3) : ℂ :=
  energyPhase c t ‖p' + x‖ * M (p + x)
```

### `PhyslibColdAtoms.Scattering.echo_facts`

With the phase of the first flight taken off, the second flight leaves the overlap and the weight as they are.

```lean
theorem PhyslibColdAtoms.Scattering.echo_facts {c t : ℝ}
  {ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  (M : PhyslibColdAtoms.Scattering.Space3 → ℂ) (p p' : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.branchOverlap ν (PhyslibColdAtoms.Scattering.echoBranch c t M p p')
        (PhyslibColdAtoms.Scattering.echoBranch c t M p' p) =
      PhyslibColdAtoms.Scattering.branchOverlap ν
        (fun x => (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t ‖p + x‖) * M (p + x))
        fun x =>
        (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t ‖p' + x‖) * M (p' + x)) ∧
    PhyslibColdAtoms.Scattering.branchWeight ν (PhyslibColdAtoms.Scattering.echoBranch c t M p p')
        (PhyslibColdAtoms.Scattering.echoBranch c t M p' p) =
      PhyslibColdAtoms.Scattering.branchWeight ν
        (fun x => (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t ‖p + x‖) * M (p + x))
        fun x => (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase c t ‖p' + x‖) * M (p' + x)
```

### `PhyslibColdAtoms.Scattering.LongTail.collisionBranch`

**The momentum amplitude in the selection at `p`** when the last pulse acts: the exact packet at the time
`t` after the collision, a mirror pulse to `p'`, and the same time again.

```lean
def PhyslibColdAtoms.Scattering.LongTail.collisionBranch (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Space3 → ℂ
```

Definition:

```lean
noncomputable def collisionBranch (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ) (p p' : Space3) : Space3 → ℂ :=
  echoBranch c t (momenta (L.wholePacket φ c t)) p p'
```

### `PhyslibColdAtoms.Scattering.LongTail.collisionCHSH`

**The CHSH value** of the pairs in the selections `p + B` and `p' + B`, at the time `t`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.collisionCHSH (L : PhyslibColdAtoms.Scattering.LongTail)
  (φ : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t : ℝ) (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def collisionCHSH (L : LongTail) (φ : Space3 → ℂ) (c t : ℝ) (p p' : Space3) (B : Set Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φA φB => packetCorr (volume.restrict B) (fun _ => splitter φA) (fun _ => splitter φB)
    (L.collisionBranch φ c t p p') (L.collisionBranch φ c t p' p)) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_collision_bellS`

**`S` settles after the collision**, for any selection with a weight that is not zero and any laser phases, to
the value of the amplitudes `outMomenta`: the beam and the scattered atoms with the stationary amplitude `f`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_collision_bellS
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {c D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) (hc : 0 < c)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (B : Set PhyslibColdAtoms.Scattering.Space3)
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
  (a₀ a₁ b₀ b₁ : ℝ) :
  Filter.Tendsto (fun t => L.collisionCHSH φ c t p p' B a₀ a₁ b₀ b₁) Filter.atTop
    (nhds
      (PhyslibQuantumMechanics.Bell.bellS
        (fun φA φB =>
          PhyslibColdAtoms.Scattering.packetCorr (MeasureTheory.volume.restrict B)
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φA)
            (fun x => PhyslibQuantumMechanics.Bragg.splitter φB) (fun x => L.outMomenta φ (p + x))
            fun x => L.outMomenta φ (p' + x))
        a₀ a₁ b₀ b₁))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)`

### `PhyslibColdAtoms.Scattering.LongTail.collision_chsh`

**The best value of `S` after the collision** is `2√2` times the contrast of `outMomenta`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.collision_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) (p p' : PhyslibColdAtoms.Scattering.Space3)
  (B : Set PhyslibColdAtoms.Scattering.Space3) {α : ℝ}
  (hα :
    α =
      PhyslibColdAtoms.Scattering.branchPhase (MeasureTheory.volume.restrict B)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x))
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B)
        (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)) :
  Filter.Tendsto
    (fun t => L.collisionCHSH φ c t p p' B α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4))
    Filter.atTop
    (nhds
      (2 * √2 *
        PhyslibColdAtoms.Scattering.visibility (MeasureTheory.volume.restrict B)
          (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hα : α = PhyslibColdAtoms.Scattering.branchPhase (MeasureTheory.volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict B) (fun x => L.outMomenta φ (p + x)) fun x => L.outMomenta φ (p' + x)`

### `PhyslibColdAtoms.Scattering.LongTail.collision_chsh_small`

**Small selections in two directions outside of the beam**: `S` comes as close as one likes to the
value of the two directions for the amplitude `scatteredMomenta`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.collision_chsh_small {L : PhyslibColdAtoms.Scattering.LongTail}
  {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {c D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ)
  (hc : 0 < c) {k : ℝ} {n n' : ↑PhyslibColdAtoms.Scattering.Direction} (hn : φ (k • ↑n) = 0)
  (hn' : φ (k • ↑n') = 0) (h0 : L.scatteredMomenta φ (k • ↑n) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
  ∃ η₀ > 0,
    ∀ η ∈ Set.Ioo 0 η₀,
      ∃ α,
        ∀ᶠ (t : ℝ) in Filter.atTop,
          PhyslibColdAtoms.Scattering.directionCHSH (fun n => L.scatteredMomenta φ (k • ↑n)) n n' -
              δ <
            L.collisionCHSH φ c t (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2)
              (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hc : 0 < c`
- `hn : φ (k • ↑n) = 0`
- `hn' : φ (k • ↑n') = 0`
- `h0 : L.scatteredMomenta φ (k • ↑n) ≠ 0`
- `hδ : 0 < δ`

### `PhyslibColdAtoms.Scattering.LongTail.chsh_scatteredMomenta_ge`

**A bound for two directions**: if the amplitude hardly changes over the packet and the directions,
`|f - f₀| ≤ ρ|f₀|`, and the beam does not cancel in the sum over its directions, `∫ |φ| ≤ A |∫ φ|`, then
`S ≥ 2√2 (1 - 2(Aρ)²/(1 - Aρ)²)`. For a beam with one phase `A = 1`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.chsh_scatteredMomenta_ge
  {L : PhyslibColdAtoms.Scattering.LongTail} {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ) {k A ρ : ℝ} {f₀ : ℂ} (hk : k ∈ Set.Icc k₁ k₂)
  (hf₀ : f₀ ≠ 0) (hρ : 0 ≤ ρ)
  (hf :
    ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ ρ * ‖f₀‖)
  (hb :
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≠
      0)
  (hA :
    ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
        ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
      A *
        ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
            φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖)
  (hs : A * ρ < 1) (n n' : ↑PhyslibColdAtoms.Scattering.Direction) :
  (∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), L.scatteredMomenta φ (k • ↑n) ≠ 0) ∧
    2 * √2 * (1 - 2 * (A * ρ) ^ 2 / (1 - A * ρ) ^ 2) ≤
      PhyslibColdAtoms.Scattering.directionCHSH (fun n => L.scatteredMomenta φ (k • ↑n)) n n'
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ`
- `hk : k ∈ Set.Icc k₁ k₂`
- `hf₀ : f₀ ≠ 0`
- `hρ : 0 ≤ ρ`
- `hf : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), ‖L.fullAmplitude k (↑e) n - f₀‖ ≤ ρ * ‖f₀‖`
- `hb : ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≠ 0`
- `hA : ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤ A * ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction), φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖`
- `hs : A * ρ < 1`

### `PhyslibColdAtoms.Scattering.SixTail.exists_isotropic`

At low energy the amplitude is nearly the same for all beams and all directions.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.exists_isotropic {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R κ : ℝ} (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
  ∃ k₀ > 0,
    ∀ k ∈ Set.Ioo 0 k₀,
      L.amplitude k ≠ 0 ∧
        ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction),
          ‖L.fullAmplitude k (↑e) n - L.amplitude k‖ ≤ ρ * ‖L.amplitude k‖
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hρ : 0 < ρ`

### `PhyslibColdAtoms.Scattering.SixTail.collision_chsh_near_max`

**A slow colliding packet violates the CHSH inequality almost as much as quantum mechanics allows**, with a
hard core, every partial wave and the whole `1/r⁶` tail. For every `δ > 0` there is a wave number `k₀` such that
for every packet and every sphere `|K| = k < k₀` in it, two directions without beam give `S > 2√2 - δ`: for
all small enough selections, laser phases that suit them, and all late enough times.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.collision_chsh_near_max
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
  ∃ k₀ > 0,
    ∀ {φ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {k₁ k₂ c : ℝ},
      PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ φ →
        0 < c →
          ∀ k ∈ Set.Ioo 0 k₀,
            ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                  φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle ≠
                0 →
              ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                    ‖φ (k • ↑e)‖ ∂PhyslibColdAtoms.Scattering.solidAngle ≤
                  A *
                    ‖∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                        φ (k • ↑e) ∂PhyslibColdAtoms.Scattering.solidAngle‖ →
                ∀ (n n' : ↑PhyslibColdAtoms.Scattering.Direction),
                  φ (k • ↑n) = 0 →
                    φ (k • ↑n') = 0 →
                      ∃ η₀ > 0,
                        ∀ η ∈ Set.Ioo 0 η₀,
                          ∃ α,
                            ∀ᶠ (t : ℝ) in Filter.atTop,
                              2 * √2 - δ <
                                L.collisionCHSH φ c t (k • ↑n) (k • ↑n') (Metric.ball 0 η) α
                                  (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < δ`
