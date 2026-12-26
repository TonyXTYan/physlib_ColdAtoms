# A force between two atoms during and between their pulses

Module `PhyslibColdAtoms.Scattering.PairForce`, source [`PhyslibColdAtoms/Scattering/PairForce.lean`](../../../PhyslibColdAtoms/Scattering/PairForce.lean).

## Overview

`SquareFlight` lets the two atoms of a pair fly through their lasers without a force between them. Here the force acts all the time: during the mirror pulses, on the way to the splitting pulses, and during these. The atoms have spread out by then, so
the force has nothing left to act on, and long flights end as they do without it.

## Key results

* `PairForce` : the force between two atoms, for each pair of states before and after. It may let the atoms swap an excitation.
* `PairForce.ofPotential` : every bounded potential that falls like `1/r²` or faster is one.
* `Lasers.withForce`, `push_withForce` : the lasers together with the force.
* `ForcedPulses` : **the flight of a pair with the force at all times.**
* `tendsto_forced_pulse` : a pulse with the force ends as without it.
* `tendsto_forced_way` : so does the way between the pulses.
* `tendsto_forced` : **so does the whole flight.**

## Hypotheses

The force is a bounded and continuous potential for each pair of states, square-integrable in the distance vector (`Reach`). All states of a pair have the kinetic energy of two free atoms, up to shifts of the momenta and constants. The result is a limit for
long flights, and no rate is given.

## A. The force

### `PhyslibColdAtoms.Scattering.PairForce`

**A force between two atoms.** `V i j x` is the energy over `ħ` that takes the pair from the states `j` to the states `i` at the places `x` of the two atoms. For `i = j` it is an ordinary potential. The force may also change the
states of both atoms, as when they swap an excitation, but not of one atom alone. It is at most `reach (x₁ - x₂)`, and this is square-integrable.

```lean
structure PhyslibColdAtoms.Scattering.PairForce.{u_3, u_4} (ι₁ : Type u_3) (ι₂ : Type u_4) :
  Type (max u_3 u_4)
```

Definition:

```lean
structure PairForce (ι₁ ι₂ : Type*) where
  V : ι₁ × ι₂ → ι₁ × ι₂ → Both Space3 Space3 → ℂ
  reach : Space3 → ℝ
  cont : ∀ i j, Continuous (V i j)
  within : ∀ i j, Reach (V i j) reach
  real : ∀ i j x, conj (V i j x) = V j i x
```

### `PhyslibColdAtoms.Scattering.PairForce.push`

The push of the force on the amplitudes without their free phases.

```lean
def PhyslibColdAtoms.Scattering.PairForce.push.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂)
  (E :
    ι₁ × ι₂ →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ)
  (s : ℝ)
  (a :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i : ι₁ × ι₂) :
  ↥(PhyslibColdAtoms.Scattering.Packet
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
```

Definition:

```lean
noncomputable def push (E : ι₁ × ι₂ → Both Space3 Space3 → ℝ) (s : ℝ) (a : ι₁ × ι₂ → Packet (Both Space3 Space3)) (i : ι₁ × ι₂) : Packet (Both Space3 Space3) :=
  -Complex.I • ∑ j, if i.1 = j.1 ↔ i.2 = j.2 then mult (fun κ => ph (s * E i κ)) (atPlace (F.V i j) 1 (mult (fun κ => ph (-(s * E j κ))) (a j))) else 0
```

### `PhyslibColdAtoms.Scattering.PairForce.exists_bound`

```lean
theorem PhyslibColdAtoms.Scattering.PairForce.exists_bound.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ (i j : ι₁ × ι₂)
        (x :
          PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3),
        ‖F.V i j x‖ ≤ C
```

### `PhyslibColdAtoms.Scattering.PairForce.ofPotential`

**Every force that falls like `1/r²` or faster is such a force**, with a bounded and continuous potential `v i` for each pair of states `i`. This holds for the `1/r³` between two dipoles and the `1/r⁶` between two atoms in their ground states.

```lean
def PhyslibColdAtoms.Scattering.PairForce.ofPotential.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [DecidableEq ι₁] [DecidableEq ι₂] (v : ι₁ × ι₂ → PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (cv : ∀ (i : ι₁ × ι₂), Continuous (v i)) (C : ℝ)
  (h : ∀ (i : ι₁ × ι₂) (x : PhyslibColdAtoms.Scattering.Space3), |v i x| ≤ C / (1 + ‖x‖) ^ 2) :
  PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂
```

Definition:

```lean
noncomputable def ofPotential (v : ι₁ × ι₂ → Space3 → ℝ) (cv : ∀ i, Continuous (v i)) (C : ℝ) (h : ∀ i x, |v i x| ≤ C / (1 + ‖x‖) ^ 2) : PairForce ι₁ ι₂ where
  V i j x := if i = j then ((v i (x.fst - x.snd) : ℝ) : ℂ) else 0
  reach x := |C| / (1 + ‖x‖) ^ 2
  cont i j := by
    have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
    have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
    split_ifs
    · exact Complex.continuous_ofReal.comp ((cv i).comp (c1.sub c2))
    · exact continuous_const
  within i j := by
    have c1 : Continuous fun κ : Both Space3 Space3 => κ.fst := (WithLp.fstL 2 ℝ Space3 Space3).continuous
    have c2 : Continuous fun κ : Both Space3 Space3 => κ.snd := (WithLp.sndL 2 ℝ Space3 Space3).continuous
    have le : ∀ x : Both Space3 Space3, ‖(if i = j then ((v i (x.fst - x.snd) : ℝ) : ℂ) else 0 : ℂ)‖ ≤ |C| / (1 + ‖x.fst - x.snd‖) ^ 2 := fun x => by
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (h i _).trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity))
      · rw [norm_zero]; positivity
    refine ⟨?_, by fun_prop, ⟨|C|, fun x => (le x).trans (div_le_self (abs_nonneg C) (one_le_pow₀ (by linarith [norm_nonneg (x.fst - x.snd)])))⟩, ?_, le⟩
    · split_ifs
      · exact (Complex.continuous_ofReal.comp ((cv i).comp (c1.sub c2))).measurable
      · exact measurable_const
    · have k := (integrable_one_add_norm (E := Space3) (μ := volume) (r := 4) (by simp; norm_num)).const_mul (C ^ 2)
      refine k.congr (ae_of_all _ fun x => ?_)
      have p : 0 < 1 + ‖x‖ := by positivity
      beta_reduce
      rw [div_pow, sq_abs, ← pow_mul, Real.rpow_neg p.le, div_eq_mul_inv, show (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  real i j x := by
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, map_zero]
```

### `PhyslibColdAtoms.Scattering.Lasers.withForce`

**The lasers of a pair together with the force between its atoms**, at the time `T` after the collision.

```lean
def PhyslibColdAtoms.Scattering.Lasers.withForce.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [DecidableEq ι₁] [DecidableEq ι₂]
  (L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) (T : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
noncomputable def Lasers.withForce (L : Lasers (ι₁ × ι₂) (Both Space3 Space3)) (F : PairForce ι₁ ι₂) (T : ℝ) : Lasers (ι₁ × ι₂) (Both Space3 Space3) where
  energy := L.energy
  strength i j s := if i.1 = j.1 ↔ i.2 = j.2 then 1 else L.strength i j s
  profile i j v := if i.1 = j.1 ↔ i.2 = j.2 then F.V i j (T • v) else L.profile i j v
```

### `PhyslibColdAtoms.Scattering.Lasers.OneByOne`

Lasers that act on one atom at a time.

```lean
def PhyslibColdAtoms.Scattering.Lasers.OneByOne.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  (L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)) :
  Prop
```

Definition:

```lean
def Lasers.OneByOne (L : Lasers (ι₁ × ι₂) (Both Space3 Space3)) : Prop := ∀ i j s, (i.1 = j.1 ↔ i.2 = j.2) → L.strength i j s = 0
```

### `PhyslibColdAtoms.Scattering.Lasers.dark`

The same lasers switched off.

```lean
def PhyslibColdAtoms.Scattering.Lasers.dark.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  (L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)) :
  PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
def Lasers.dark (L : Lasers (ι₁ × ι₂) (Both Space3 Space3)) : Lasers (ι₁ × ι₂) (Both Space3 Space3) := ⟨L.energy, fun _ _ _ => 0, L.profile⟩
```

### `PhyslibColdAtoms.Scattering.oneByOne_pair`

```lean
theorem PhyslibColdAtoms.Scattering.oneByOne_pair.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [DecidableEq ι₁] [DecidableEq ι₂]
  {S₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ PhyslibColdAtoms.Scattering.Space3}
  {S₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ PhyslibColdAtoms.Scattering.Space3} {A₁ B₁ A₂ B₂ : ℝ}
  [Fintype ι₁] [Fintype ι₂] (h₁ : S₁.OneAtom A₁ B₁) (_h₂ : S₂.OneAtom A₂ B₂) :
  (PhyslibColdAtoms.Scattering.pairLasers S₁ S₂).OneByOne
```

Hypotheses:

- `h₁ : S₁.OneAtom A₁ B₁`
- `_h₂ : S₂.OneAtom A₂ B₂`

### `PhyslibColdAtoms.Scattering.atPlace_scaled`

```lean
theorem PhyslibColdAtoms.Scattering.atPlace_scaled
  (W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ)
  {T : ℝ} (hT : T ≠ 0)
  (f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  (PhyslibColdAtoms.Scattering.atPlace (fun v => W (T • v)) T) f =
    (PhyslibColdAtoms.Scattering.atPlace W 1) f
```

Hypotheses:

- `hT : T ≠ 0`

### `PhyslibColdAtoms.Scattering.term_withForce`

```lean
theorem PhyslibColdAtoms.Scattering.term_withForce.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) (h : L.OneByOne) {T : ℝ} (hT : T ≠ 0) (s : ℝ)
  (i j : ι₁ × ι₂)
  (f :
    ↥(PhyslibColdAtoms.Scattering.Packet
        (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3))) :
  (L.withForce F T).strength i j s •
      (PhyslibColdAtoms.Scattering.atPlace ((L.withForce F T).profile i j) T) f =
    L.strength i j s • (PhyslibColdAtoms.Scattering.atPlace (L.profile i j) T) f +
      if i.1 = j.1 ↔ i.2 = j.2 then (PhyslibColdAtoms.Scattering.atPlace (F.V i j) 1) f else 0
```

Hypotheses:

- `h : L.OneByOne`
- `hT : T ≠ 0`

### `PhyslibColdAtoms.Scattering.push_withForce`

**The push of the lasers and of the force add up.**

```lean
theorem PhyslibColdAtoms.Scattering.push_withForce.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) (h : L.OneByOne) {T : ℝ} (hT : T ≠ 0) (s : ℝ)
  (a :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  (L.withForce F T).push T s a = L.push T s a + F.push L.energy s a
```

Hypotheses:

- `h : L.OneByOne`
- `hT : T ≠ 0`

### `PhyslibColdAtoms.Scattering.regular_withForce`

```lean
theorem PhyslibColdAtoms.Scattering.regular_withForce.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {A B : ℝ} (hL : L.Regular A B) (T : ℝ) :
  ∃ A' B', 0 ≤ A' ∧ (L.withForce F T).Regular A' B'
```

Hypotheses:

- `hL : L.Regular A B`

### `PhyslibColdAtoms.Scattering.hermitian_withForce`

```lean
theorem PhyslibColdAtoms.Scattering.hermitian_withForce.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) (hL : L.Hermitian) (T : ℝ) :
  (L.withForce F T).Hermitian
```

Hypotheses:

- `hL : L.Hermitian`

### `PhyslibColdAtoms.Scattering.switched_withForce`

```lean
theorem PhyslibColdAtoms.Scattering.switched_withForce.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂)
  (hL : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s) (T : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => (L.withForce F T).strength i j s
```

Hypotheses:

- `hL : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s`

### `PhyslibColdAtoms.Scattering.exists_forced`

**Every start has a motion in the lasers with the force.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_forced.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {A B : ℝ} (hL : L.Sound A B) (T : ℝ) {s₀ s₁ : ℝ}
  (hs : s₀ ≤ s₁)
  (x :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a, (L.withForce F T).Moves T s₀ s₁ a ∧ a s₀ = x
```

Hypotheses:

- `hL : L.Sound A B`
- `hs : s₀ ≤ s₁`

### `PhyslibColdAtoms.Scattering.sound_dark`

```lean
theorem PhyslibColdAtoms.Scattering.sound_dark.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {A B : ℝ} (hL : L.Sound A B) : L.dark.Sound A B
```

Hypotheses:

- `hL : L.Sound A B`

### `PhyslibColdAtoms.Scattering.push_dark`

```lean
theorem PhyslibColdAtoms.Scattering.push_dark.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (T s : ℝ)
  (a :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  L.dark.push T s a = 0
```

## B. How far the force takes the pair

### `PhyslibColdAtoms.Scattering.norm_force_le`

The size of the push of the force.

```lean
theorem PhyslibColdAtoms.Scattering.norm_force_le.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂)
  (E :
    ι₁ × ι₂ →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ)
  (mE : ∀ (i : ι₁ × ι₂), Measurable (E i)) (s : ℝ)
  (a :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (F.push E s a) ≤
    ∑ i,
      ∑ j,
        ‖(PhyslibColdAtoms.Scattering.atPlace (F.V i j) 1)
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(s * E j κ)))
              (a j))‖
```

Hypotheses:

- `mE : ∀ (i : ι₁ × ι₂), Measurable (E i)`

### `PhyslibColdAtoms.Scattering.forced_sub_le`

**The force takes a pair away from a given motion by at most the time integral of its push** on that motion.

```lean
theorem PhyslibColdAtoms.Scattering.forced_sub_le.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {A B : ℝ} (hL : L.Sound A B) (h : L.OneByOne)
  {T : ℝ} (hT : T ≠ 0) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {a d :
    ℝ →
      ι₁ × ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (ha : L.Moves T s₀ s₁ a) (hd : (L.withForce F T).Moves T s₀ s₁ d) {ε : ℝ}
  (small : ∀ s ∈ Set.Ico s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (F.push L.energy s (a s)) ≤ ε) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (d s₁ - a s₁) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (d s₀ - a s₀) + ε * (s₁ - s₀)
```

Hypotheses:

- `hL : L.Sound A B`
- `h : L.OneByOne`
- `hT : T ≠ 0`
- `hs : s₀ ≤ s₁`
- `ha : L.Moves T s₀ s₁ a`
- `hd : (L.withForce F T).Moves T s₀ s₁ d`
- `small : ∀ s ∈ Set.Ico s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (F.push L.energy s (a s)) ≤ ε`

## C. The force has nothing left to act on

### `PhyslibColdAtoms.Scattering.exists_flies`

The velocities that belong to kinetic energies.

```lean
theorem PhyslibColdAtoms.Scattering.exists_flies.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {α₁ α₂ : ℝ} (kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (L.energy j)) :
  ∃ v, L.Flies v ∧ ∀ (i : ι₁ × ι₂), Continuous (v i)
```

Hypotheses:

- `kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (L.energy j)`

### `PhyslibColdAtoms.Scattering.eventually_term_small`

One term of the push of the force, on a pair that is close to a sum of free parts.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_term_small.{u_3} {β : Type u_3} [Fintype β]
  {W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℂ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (R : PhyslibColdAtoms.Scattering.Reach W g)
  {E :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      ℝ}
  (cE : Continuous E)
  {Θ :
    β →
      ℕ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  {τ τ' : β → ℕ → ℝ}
  (kin : ∀ (b : β) (n : ℕ), PhyslibColdAtoms.Scattering.Kinetic (τ b n) (τ' b n) (Θ b n))
  (lim : ∀ (b : β), Filter.Tendsto (τ b) Filter.atTop Filter.atTop) {s₀ s₁ : ℝ}
  {x :
    ℕ →
      ℝ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {y :
    β →
      ℝ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (cy :
    ∀ (b : β),
      ContinuousOn
        (fun s =>
          (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(s * E κ)))
            (y b s))
        (Set.Icc s₀ s₁))
  (near :
    ∀ ε > 0,
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ s ∈ Set.Icc s₀ s₁,
          ‖x n s -
                ∑ b,
                  (PhyslibColdAtoms.Scattering.mult fun κ =>
                      PhyslibQuantumMechanics.Bragg.ph (-Θ b n κ))
                    (y b s)‖ <
            ε)
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ s ∈ Set.Icc s₀ s₁,
      ‖(PhyslibColdAtoms.Scattering.atPlace W 1)
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(s * E κ)))
              (x n s))‖ ≤
        ε
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Reach W g`
- `cE : Continuous E`
- `kin : ∀ (b : β) (n : ℕ), PhyslibColdAtoms.Scattering.Kinetic (τ b n) (τ' b n) (Θ b n)`
- `lim : ∀ (b : β), Filter.Tendsto (τ b) Filter.atTop Filter.atTop`
- `cy : ∀ (b : β), ContinuousOn (fun s => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(s * E κ))) (y b s)) (Set.Icc s₀ s₁)`
- `near : ∀ ε > 0, ∀ᶠ (n : ℕ) in Filter.atTop, ∀ s ∈ Set.Icc s₀ s₁, ‖x n s - ∑ b, (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-Θ b n κ)) (y b s)‖ < ε`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_push_small`

**During a pulse the push of the force falls to zero**, for a pair that starts as a sum of free parts.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_push_small.{u_1, u_2, u_3} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {A B : ℝ} (S : L.Sound A B) {T : ℕ → ℝ}
  (hT : Filter.Tendsto T Filter.atTop Filter.atTop) {β : Type u_3} [Fintype β]
  {Θ :
    β →
      ℕ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℝ}
  {τ τ' : β → ℕ → ℝ}
  (kin : ∀ (b : β) (n : ℕ), PhyslibColdAtoms.Scattering.Kinetic (τ b n) (τ' b n) (Θ b n))
  (lim : ∀ (b : β), Filter.Tendsto (τ b) Filter.atTop Filter.atTop)
  {u :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3}
  (cu : ∀ (b : β), Measurable (u b))
  (h :
    ∀ (b : β)
      (η κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
      Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop
        (nhds (inner ℝ η (u b κ))))
  {s₀ s₁ : ℝ}
  {W :
    β →
      ℝ →
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ}
  (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b))
  (G :
    β →
      ι₁ × ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3)))
  {a :
    ℕ →
      ℝ →
        ι₁ × ι₂ →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ -
            PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b =>
              PhyslibColdAtoms.Scattering.turned (W b s₀) (G b)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (F.push L.energy s (a n s)) ≤ ε
```

Hypotheses:

- `S : L.Sound A B`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `kin : ∀ (b : β) (n : ℕ), PhyslibColdAtoms.Scattering.Kinetic (τ b n) (τ' b n) (Θ b n)`
- `lim : ∀ (b : β), Filter.Tendsto (τ b) Filter.atTop Filter.atTop`
- `cu : ∀ (b : β), Measurable (u b)`
- `h : ∀ (b : β) (η κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u b κ)))`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b => PhyslibColdAtoms.Scattering.turned (W b s₀) (G b)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.tendsto_forced_pulse`

**A pulse with the force ends as without it**, after a long flight.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_forced_pulse.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {A B : ℝ} (S : L.Sound A B) (o : L.OneByOne)
  {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {a d :
    ℕ →
      ℝ →
        ι₁ × ι₂ →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n))
  (small :
    ∀ ε > 0,
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (F.push L.energy s (a n s)) ≤ ε)
  (hd : ∀ (n : ℕ), (L.withForce F (T n)).Moves (T n) s₀ s₁ (d n))
  (start :
    Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (d n s₀ - a n s₀)) Filter.atTop
      (nhds 0)) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (d n s₁ - a n s₁)) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `S : L.Sound A B`
- `o : L.OneByOne`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `hs : s₀ ≤ s₁`
- `ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n)`
- `small : ∀ ε > 0, ∀ᶠ (n : ℕ) in Filter.atTop, ∀ s ∈ Set.Icc s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (F.push L.energy s (a n s)) ≤ ε`
- `hd : ∀ (n : ℕ), (L.withForce F (T n)).Moves (T n) s₀ s₁ (d n)`
- `start : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (d n s₀ - a n s₀)) Filter.atTop (nhds 0)`

## D. The way between the pulses

### `PhyslibColdAtoms.Scattering.push_parts_le`

The push of the force on a sum of free parts that are at rest in the frame without free phases.

```lean
theorem PhyslibColdAtoms.Scattering.push_parts_le.{u_1, u_2, u_3} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {β : Type u_3} [Fintype β]
  {E :
    ι₁ × ι₂ →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  {α₁ α₂ : ℝ} (kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (E j)) (a0 : 0 < α₁)
  {e :
    β →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ}
  (kin' : ∀ (b : β), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (e b))
  {H :
    β →
      ι₁ × ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {K : ℝ}
  (hK :
    ∀ (b : β) (j : ι₁ × ι₂)
      {W :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3 →
          ℂ},
      PhyslibColdAtoms.Scattering.Reach W F.reach →
        ∀ {α₁ α₂ : ℝ}
          {E :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3 →
              ℝ},
          PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E →
            0 < α₁ →
              ‖(PhyslibColdAtoms.Scattering.atPlace W 1)
                    ((PhyslibColdAtoms.Scattering.mult fun κ =>
                        PhyslibQuantumMechanics.Bragg.ph (-E κ))
                      (H b j))‖ ≤
                K / √(α₁ ^ 3))
  (K0 : 0 ≤ K) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (F.push E s (PhyslibColdAtoms.Scattering.branchSum (fun b κ => t * e b κ) H)) ≤
    ↑(Fintype.card (ι₁ × ι₂)) *
      (↑(Fintype.card (ι₁ × ι₂)) * (↑(Fintype.card β) * (K / √((t * α₁) ^ 3))))
```

Hypotheses:

- `kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (E j)`
- `a0 : 0 < α₁`
- `kin' : ∀ (b : β), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (e b)`
- `hK : ∀ (b : β) (j : ι₁ × ι₂) {W : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3 → ℂ}, PhyslibColdAtoms.Scattering.Reach W F.reach → ∀ {α₁ α₂ : ℝ} {E : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3 → ℝ}, PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ E → 0 < α₁ → ‖(PhyslibColdAtoms.Scattering.atPlace W 1) ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-E κ)) (H b j))‖ ≤ K / √(α₁ ^ 3)`
- `K0 : 0 ≤ K`
- `ht : 0 < t`
- `hs : 0 ≤ s`

### `PhyslibColdAtoms.Scattering.tendsto_way_bound`

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_way_bound {α : ℝ} (a0 : 0 < α) (Q c : ℝ) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
  Filter.Tendsto (fun n => Q * (1 / √((t n * α) ^ 3)) * (t n + c)) Filter.atTop (nhds 0)
```

Hypotheses:

- `a0 : 0 < α`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Scattering.tendsto_forced_way`

**On the way between the pulses the force changes nothing** in the limit of a long flight, though it acts for a time that grows like the flight. The time integral of its push falls like `1/√t`.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_forced_way.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {L :
    PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂)
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂) {A B : ℝ} (S : L.Sound A B) {α₁ α₂ : ℝ}
  (kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (L.energy j)) (a0 : 0 < α₁)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {σ ρ₀ : ℝ} (σ0 : 0 ≤ σ)
  (H :
    ι₁ × ι₂ →
      ι₁ × ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3)))
  {c :
    ℕ →
      ℝ →
        ι₁ × ι₂ →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (hc : ∀ (n : ℕ), (L.dark.withForce F (t n)).Moves (t n) σ (t n + ρ₀) (c n))
  (start :
    Filter.Tendsto
      (fun n => ‖c n σ - PhyslibColdAtoms.Scattering.branchSum (fun b κ => t n * L.energy b κ) H‖)
      Filter.atTop (nhds 0)) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (c n (t n + ρ₀) - c n σ))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `S : L.Sound A B`
- `kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ (L.energy j)`
- `a0 : 0 < α₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `σ0 : 0 ≤ σ`
- `hc : ∀ (n : ℕ), (L.dark.withForce F (t n)).Moves (t n) σ (t n + ρ₀) (c n)`
- `start : Filter.Tendsto (fun n => ‖c n σ - PhyslibColdAtoms.Scattering.branchSum (fun b κ => t n * L.energy b κ) H‖) Filter.atTop (nhds 0)`

## E. The whole flight

### `PhyslibColdAtoms.Scattering.ForcedPulses`

**A pair flies through a mirror pulse and a splitting pulse with a force between its atoms at all times**: during the mirror pulses (`a`), on the way (`c`), from the end of the mirror pulses at `σ` to the start `t + ρ₀` of the splitting
pulses, and during these (`b`). The time is counted from the start of the mirror pulses, and `t` is the time from the collision until then.

```lean
structure PhyslibColdAtoms.Scattering.ForcedPulses.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂)
  (M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ PhyslibColdAtoms.Scattering.Space3)
  (M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ PhyslibColdAtoms.Scattering.Space3)
  (t t' σ ρ₀ ρ₁ : ℝ)
  (a c b :
    ℝ →
      ι₁ × ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
structure ForcedPulses (F : PairForce ι₁ ι₂) (M₁ N₁ : Lasers ι₁ Space3) (M₂ N₂ : Lasers ι₂ Space3) (t t' σ ρ₀ ρ₁ : ℝ) (a c b : ℝ → ι₁ × ι₂ → Packet (Both Space3 Space3)) : Prop where
  mirror : ((pairLasers M₁ M₂).withForce F t).Moves t 0 σ a
  way : ((pairLasers M₁ M₂).dark.withForce F t).Moves t σ (t + ρ₀) c
  meet : c σ = a σ
  split : ((pairLasers N₁ N₂).withForce F t').Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)
```

### `PhyslibColdAtoms.Scattering.exists_forcedPulses`

**Every start has a flight with the force.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_forcedPulses.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂)
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ PhyslibColdAtoms.Scattering.Space3} {A A' B B' : ℝ}
  (m₁ : M₁.OneAtom A B) (n₁ : N₁.OneAtom A B) (m₂ : M₂.OneAtom A' B') (n₂ : N₂.OneAtom A' B')
  {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀)
  (x :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a c b, PhyslibColdAtoms.Scattering.ForcedPulses F M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ' a c b ∧ a 0 = x
```

Hypotheses:

- `m₁ : M₁.OneAtom A B`
- `n₁ : N₁.OneAtom A B`
- `m₂ : M₂.OneAtom A' B'`
- `n₂ : N₂.OneAtom A' B'`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : σ ≤ t + ρ₀`

### `PhyslibColdAtoms.Scattering.exists_turns_sound`

```lean
theorem PhyslibColdAtoms.Scattering.exists_turns_sound.{u_3, u_4} {A B : ℝ} {ι : Type u_3} {S : Type u_4}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  (h : L.Sound A B) {u : S → S} (cu : Measurable u) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
  ∃ W, L.Turns u s₀ s₁ W ∧ ∀ (κ : S), W s₀ κ = 1
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `cu : Measurable u`
- `hs : s₀ ≤ s₁`

### `PhyslibColdAtoms.Scattering.ForcedPulses.size_eq`

**The force takes no atoms out of the pair.**

```lean
theorem PhyslibColdAtoms.Scattering.ForcedPulses.size_eq.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2}
  [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ PhyslibColdAtoms.Scattering.Space3} {A A' B B' : ℝ}
  (m₁ : M₁.OneAtom A B) (n₁ : N₁.OneAtom A B) (m₂ : M₂.OneAtom A' B') (n₂ : N₂.OneAtom A' B')
  {F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂} {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
  (ht : σ ≤ t + ρ₀)
  {a c b :
    ℝ →
      ι₁ × ι₂ →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.ForcedPulses F M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ' a c b) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ') = PhyslibColdAtoms.Scattering.sizeOf₂ (a 0)
```

Hypotheses:

- `m₁ : M₁.OneAtom A B`
- `n₁ : N₁.OneAtom A B`
- `m₂ : M₂.OneAtom A' B'`
- `n₂ : N₂.OneAtom A' B'`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : σ ≤ t + ρ₀`
- `h : PhyslibColdAtoms.Scattering.ForcedPulses F M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ' a c b`

### `PhyslibColdAtoms.Scattering.tendsto_forced`

**A long flight with a force between the atoms ends as without it.** `a'`, `b'` is the flight without the force and `a`, `c`, `b` the one with it, from the same start, which tends to the free pair `f`. Then the amplitudes of the two flights after
the last pulse come as close as we like, in all states and for all momenta together.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_forced.{u_1, u_2} {ι₁ : Type u_1} {ι₂ : Type u_2} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] (F : PhyslibColdAtoms.Scattering.PairForce ι₁ ι₂)
  {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ PhyslibColdAtoms.Scattering.Space3} {A A' B B' : ℝ}
  (m₁ : M₁.OneAtom A B) (n₁ : N₁.OneAtom A B) (m₂ : M₂.OneAtom A' B') (n₂ : N₂.OneAtom A' B')
  (e₁ : N₁.energy = M₁.energy) (e₂ : N₂.energy = M₂.energy) {α₁ α₂ : ℝ}
  (kin :
    ∀ (j : ι₁ × ι₂),
      PhyslibColdAtoms.Scattering.Kinetic α₁ α₂
        ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy j))
  (a0 : 0 < α₁) {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {σ ρ₀ ρ' : ℝ}
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ')
  (f :
    ι₁ × ι₂ →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {a' b' :
    ℕ →
      ℝ →
        ι₁ × ι₂ →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (plain :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' (a' n) (b' n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a' n 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {a c b :
    ℕ →
      ℝ →
        ι₁ × ι₂ →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (forced :
    ∀ (n : ℕ),
      PhyslibColdAtoms.Scattering.ForcedPulses F M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' (a n) (c n)
        (b n))
  (same : ∀ (n : ℕ), a n 0 = a' n 0) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (b n ρ' - b' n ρ')) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `m₁ : M₁.OneAtom A B`
- `n₁ : N₁.OneAtom A B`
- `m₂ : M₂.OneAtom A' B'`
- `n₂ : N₂.OneAtom A' B'`
- `e₁ : N₁.energy = M₁.energy`
- `e₂ : N₂.energy = M₂.energy`
- `kin : ∀ (j : ι₁ × ι₂), PhyslibColdAtoms.Scattering.Kinetic α₁ α₂ ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy j)`
- `a0 : 0 < α₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `plain : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' (a' n) (b' n)`
- `start : Filter.Tendsto (fun n => ‖a' n 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `forced : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.ForcedPulses F M₁ N₁ M₂ N₂ (t n) (2 * t n) σ ρ₀ ρ' (a n) (c n) (b n)`
- `same : ∀ (n : ℕ), a n 0 = a' n 0`
