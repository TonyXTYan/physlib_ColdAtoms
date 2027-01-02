# A count law with a different rate after each kick

Module `PhyslibColdAtoms.Trap.ClockProfile`, source [`PhyslibColdAtoms/Trap/ClockProfile.lean`](../../../PhyslibColdAtoms/Trap/ClockProfile.lean).

## Overview

For a deterministic sequence of shifts, the scattering rate after n
kicks is a number aₙ. Integrating the forward equation one level at a
time gives the chance of reaching each count. These probabilities are
ordered in the level and increase in time. A single uniform variable
then realises all the count marginals on nondecreasing paths.

## Key results

* `crossing_deriv` solves the forward equation for each count level.
* `profile_law` realises it as an ensemble satisfying the jump law.
* `cooling_profile` supplies a cooling run for each deterministic
  sequence of shifts with the required initial value and step bound.
* `aligned_profile` realises the threshold of 76 kicks for aligned recoil.
* `unit_rate_witness` attains the general exit bound when every kick
  is maximal and the intensity is one per lifetime.

## Hypotheses

The rates are nonnegative and uniformly bounded. The uniform variable
couples the marginals to verify the hypotheses used for the bounds.
This construction makes no claim about the conditional law of the
waiting times or the directions of actual spontaneous emissions.

### `PhyslibColdAtoms.Doppler.Recoil.crossing`

Crossing probabilities obtained by an integrating factor at each
level. The sequence a gives the rate at each completed count.

```lean
def PhyslibColdAtoms.Doppler.Recoil.crossing (a : ℕ → ℝ) : ℕ → ℝ → ℝ
```

Definition:

```lean
def crossing (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun t => Real.exp (-(a n * t)) *
      ∫ s in (0 : ℝ)..t, Real.exp (a n * s) * a n * crossing a n s
```

### `PhyslibColdAtoms.Doppler.Recoil.crossing_cont`

All crossing probabilities vary continuously with time.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.crossing_cont (a : ℕ → ℝ) (n : ℕ) :
  Continuous (PhyslibColdAtoms.Doppler.Recoil.crossing a n)
```

### `PhyslibColdAtoms.Doppler.Recoil.crossing_deriv`

The rate on level n times the mass there gives the flux into n+1.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.crossing_deriv (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Doppler.Recoil.crossing a (n + 1))
    (a n *
      (PhyslibColdAtoms.Doppler.Recoil.crossing a n t -
        PhyslibColdAtoms.Doppler.Recoil.crossing a (n + 1) t))
    t
```

### `PhyslibColdAtoms.Doppler.Recoil.crossing_flux`

Every uniformly bounded nonnegative rate profile gives bounded
crossing fluxes for any horizon.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.crossing_flux {a : ℕ → ℝ} {Λ : ℝ}
  (ha : ∀ (n : ℕ), 0 ≤ a n ∧ a n ≤ Λ) (T : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.crossing a) Λ T
```

Hypotheses:

- `ha : ∀ (n : ℕ), 0 ≤ a n ∧ a n ≤ Λ`

### `PhyslibColdAtoms.Doppler.Recoil.profileCount`

Coupling of the count marginals by a common uniform variable x.
The first crossing probability below x identifies the count.

```lean
def PhyslibColdAtoms.Doppler.Recoil.profileCount (a : ℕ → ℝ) (t x : ℝ) : ℕ
```

Definition:

```lean
def profileCount (a : ℕ → ℝ) (t x : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, crossing a (n + 1) t < x then Nat.find h else 0
```

### `PhyslibColdAtoms.Doppler.Recoil.profile_tail`

A uniform choice in (0,1] gives precisely the prescribed count
marginals at every nonnegative time.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.profile_tail {a : ℕ → ℝ} {Λ t : ℝ}
  (ha : ∀ (n : ℕ), 0 ≤ a n ∧ a n ≤ Λ) (ht : 0 ≤ t) (n : ℕ) :
  PhyslibColdAtoms.Doppler.Recoil.countTail (MeasureTheory.volume.restrict (Set.Ioc 0 1))
      (PhyslibColdAtoms.Doppler.Recoil.profileCount a) n t =
    PhyslibColdAtoms.Doppler.Recoil.crossing a n t
```

Hypotheses:

- `ha : ∀ (n : ℕ), 0 ≤ a n ∧ a n ≤ Λ`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Doppler.Recoil.profile_law`

Existence of a monotone count process solving the forward equation
at every level, for arbitrary bounded nonnegative rates indexed by
the number of completed cycles.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.profile_law {a : ℕ → ℝ} {Λ : ℝ} (ha : ∀ (n : ℕ), 0 ≤ a n ∧ a n ≤ Λ)
  (T : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.JumpLaw (MeasureTheory.volume.restrict (Set.Ioc 0 1))
    (PhyslibColdAtoms.Doppler.Recoil.profileCount a)
    (fun s x => a (PhyslibColdAtoms.Doppler.Recoil.profileCount a s x)) T
```

Hypotheses:

- `ha : ∀ (n : ℕ), 0 ≤ a n ∧ a n ≤ Λ`

### `PhyslibColdAtoms.Doppler.Recoil.cooling_profile`

Any deterministic sequence of bounded shifts from rest is compatible
with the six-beam crossing law.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.cooling_profile (v : ℕ → ℝ) (h0 : v 0 = 0)
  (hs : ∀ (j : ℕ), |v (j + 1) - v j| ≤ 2 / 4500) :
  ∃ P N,
    MeasureTheory.IsProbabilityMeasure P ∧
      PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N fun j x => v j
```

Hypotheses:

- `h0 : v 0 = 0`
- `hs : ∀ (j : ℕ), |v (j + 1) - v j| ≤ 2 / 4500`

### `PhyslibColdAtoms.Doppler.Recoil.aligned_exit`

If every kick has the maximum allowed size and the same direction,
the first excursion occurs precisely at the 76th cycle.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.aligned_exit.{u_1} {Ω : Type u_1} (n : Ω → ℕ) :
  PhyslibColdAtoms.Doppler.Recoil.exitSet n (fun j x => ↑j * (2 / 4500)) (1 / 30) = {ω | 76 ≤ n ω}
```

### `PhyslibColdAtoms.Doppler.Recoil.aligned_profile`

One explicit cooling run has all kicks aligned, hence the threshold
76 is sharp for its motion.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.aligned_profile :
  ∃ P N,
    MeasureTheory.IsProbabilityMeasure P ∧
      (PhyslibColdAtoms.Doppler.Recoil.CoolingRun P N fun j x => ↑j * (2 / 4500)) ∧
        P.real
            (PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) (fun j x => ↑j * (2 / 4500)) (1 / 30)) =
          PhyslibColdAtoms.Doppler.Recoil.countTail P N 76 50
```

### `PhyslibColdAtoms.Doppler.Recoil.crossing_const`

The construction at constant rate gives the ordinary Poisson law.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.crossing_const {Λ t : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) (ht : 0 ≤ t) :
  PhyslibColdAtoms.Doppler.Recoil.crossing (fun x => Λ) n t =
    PhyslibColdAtoms.Doppler.Recoil.poissonTail n (Λ * t)
```

Hypotheses:

- `hΛ : 0 ≤ Λ`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Doppler.Recoil.unit_rate_witness`

The general exit estimate is attained. Unit intensity with aligned
maximal kicks gives precisely the Poisson tail at the threshold, under
the stated crossing and impulse assumptions.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.unit_rate_witness :
  ∃ P N u,
    MeasureTheory.IsProbabilityMeasure P ∧
      PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N (fun x x_1 => 1) 50 ∧
        (∀ (x : ℝ), u 0 x = 0) ∧
          (∀ (x : ℝ), ∀ j < N 50 x, |u (j + 1) x - u j x| ≤ 2 / 4500) ∧
            P.real (PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) =
              PhyslibColdAtoms.Doppler.Recoil.poissonTail 76 50
```
