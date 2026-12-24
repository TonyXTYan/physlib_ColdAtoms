# The ground state of the pair Hamiltonian exists

Module `PhyslibColdAtoms.Condensate.PairedState`, source [`PhyslibColdAtoms/Condensate/PairedState.lean`](../../../PhyslibColdAtoms/Condensate/PairedState.lean).

## Overview

`Depletion` counts the atoms in a state that no quasiparticle operator `u cᵢ + v c₋ᵢ†` can lower. This
file builds such a state, so those results are about something.

The states are square-summable amplitudes `f(n)`, `n` the occupation numbers of `d` modes, with
`|f(n)| ≤ C r^{n₁ + ... + n_d}` for some `r < 1`. All products of ladder operators are defined on them,
which would not be so on the whole Hilbert space. The state is

  `f(n) = ∏_{±k} (-v/u)^{n_k}` if `n_k = n₋ₖ` for all `k` and `n₀ = 0`, and zero otherwise:

atoms outside the condensate come in pairs `k`, `-k`.

## Key results

* `ladder`, `ladder_isStar` : the ladder operators, with creation the adjoint of annihilation.
* `exists_noQuasi` : **a state without quasiparticles exists**, with the condensate mode in its coherent
  state.

## A. Amplitudes that fall off geometrically

### `PhyslibColdAtoms.PairedState.total`

Number of atoms.

```lean
def PhyslibColdAtoms.PairedState.total {d : ℕ} (n : Fin d → ℕ) : ℕ
```

Definition:

```lean
def total (n : Fin d → ℕ) : ℕ := ∑ i, n i
```

### `PhyslibColdAtoms.PairedState.Decays`

`|f(n)| ≤ C r^{total n}` with `r < 1`.

```lean
def PhyslibColdAtoms.PairedState.Decays {d : ℕ} (f : (Fin d → ℕ) → ℂ) : Prop
```

Definition:

```lean
def Decays (f : (Fin d → ℕ) → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * r ^ total n
```

### `PhyslibColdAtoms.PairedState.summable_pow_total`

```lean
theorem PhyslibColdAtoms.PairedState.summable_pow_total {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (d : ℕ) :
  Summable fun n => x ^ PhyslibColdAtoms.PairedState.total n
```

Hypotheses:

- `h0 : 0 ≤ x`
- `h1 : x < 1`

### `PhyslibColdAtoms.PairedState.Decays.memℓp`

```lean
theorem PhyslibColdAtoms.PairedState.Decays.memℓp {d : ℕ} {f : (Fin d → ℕ) → ℂ}
  (h : PhyslibColdAtoms.PairedState.Decays f) : Memℓp f 2
```

Hypotheses:

- `h : PhyslibColdAtoms.PairedState.Decays f`

### `PhyslibColdAtoms.PairedState.Decays.add`

```lean
theorem PhyslibColdAtoms.PairedState.Decays.add {d : ℕ} {f g : (Fin d → ℕ) → ℂ}
  (hf : PhyslibColdAtoms.PairedState.Decays f) (hg : PhyslibColdAtoms.PairedState.Decays g) :
  PhyslibColdAtoms.PairedState.Decays (f + g)
```

Hypotheses:

- `hf : PhyslibColdAtoms.PairedState.Decays f`
- `hg : PhyslibColdAtoms.PairedState.Decays g`

### `PhyslibColdAtoms.PairedState.Decays.smul`

```lean
theorem PhyslibColdAtoms.PairedState.Decays.smul {d : ℕ} {f : (Fin d → ℕ) → ℂ}
  (hf : PhyslibColdAtoms.PairedState.Decays f) (c : ℂ) : PhyslibColdAtoms.PairedState.Decays (c • f)
```

Hypotheses:

- `hf : PhyslibColdAtoms.PairedState.Decays f`

### `PhyslibColdAtoms.PairedState.Decays.mul_total`

A factor `total n + 1` does no harm.

```lean
theorem PhyslibColdAtoms.PairedState.Decays.mul_total {d : ℕ} {f g : (Fin d → ℕ) → ℂ}
  (hf : PhyslibColdAtoms.PairedState.Decays f)
  (hg :
    ∀ (r : ℝ),
      0 < r →
        r < 1 →
          ∀ (C : ℝ),
            (∀ (n : Fin d → ℕ), ‖f n‖ ≤ C * r ^ PhyslibColdAtoms.PairedState.total n) →
              ∀ (n : Fin d → ℕ),
                ‖g n‖ ≤
                  (↑(PhyslibColdAtoms.PairedState.total n) + 1) *
                    (C * (r⁻¹ * r ^ PhyslibColdAtoms.PairedState.total n))) :
  PhyslibColdAtoms.PairedState.Decays g
```

Hypotheses:

- `hf : PhyslibColdAtoms.PairedState.Decays f`
- `hg : ∀ (r : ℝ), 0 < r → r < 1 → ∀ (C : ℝ), (∀ (n : Fin d → ℕ), ‖f n‖ ≤ C * r ^ PhyslibColdAtoms.PairedState.total n) → ∀ (n : Fin d → ℕ), ‖g n‖ ≤ (↑(PhyslibColdAtoms.PairedState.total n) + 1) * (C * (r⁻¹ * r ^ PhyslibColdAtoms.PairedState.total n))`

### `PhyslibColdAtoms.PairedState.Fock`

States of `d` modes: square-summable amplitudes that fall off geometrically with the number of
atoms. The inner product is that of `ℓ²`.

```lean
def PhyslibColdAtoms.PairedState.Fock (d : ℕ) : Submodule ℂ ↥(lp (fun x => ℂ) 2)
```

Definition:

```lean
def Fock : Submodule ℂ (lp (fun _ : Fin d → ℕ => ℂ) 2) where
  carrier := {f | Decays (f : (Fin d → ℕ) → ℂ)}
  add_mem' hf hg := hf.add hg
  zero_mem' := ⟨1 / 2, by norm_num, by norm_num, 0, le_rfl, fun n => by simp⟩
  smul_mem' c _ hf := hf.smul c
```

### `PhyslibColdAtoms.PairedState.mk`

A state from its amplitudes.

```lean
def PhyslibColdAtoms.PairedState.mk {d : ℕ} (f : (Fin d → ℕ) → ℂ)
  (hf : PhyslibColdAtoms.PairedState.Decays f) : ↥(PhyslibColdAtoms.PairedState.Fock d)
```

Definition:

```lean
def mk (f : (Fin d → ℕ) → ℂ) (hf : Decays f) : Fock d := ⟨⟨f, hf.memℓp⟩, hf⟩
```

### `PhyslibColdAtoms.PairedState.amp`

The amplitude of the occupation numbers `n`.

```lean
def PhyslibColdAtoms.PairedState.amp {d : ℕ} (φ : ↥(PhyslibColdAtoms.PairedState.Fock d))
  (n : Fin d → ℕ) : ℂ
```

Definition:

```lean
def amp (φ : Fock d) (n : Fin d → ℕ) : ℂ := (φ : lp (fun _ : Fin d → ℕ => ℂ) 2) n
```

### `PhyslibColdAtoms.PairedState.amp_decays`

```lean
theorem PhyslibColdAtoms.PairedState.amp_decays {d : ℕ} (φ : ↥(PhyslibColdAtoms.PairedState.Fock d)) :
  PhyslibColdAtoms.PairedState.Decays (PhyslibColdAtoms.PairedState.amp φ)
```

### `PhyslibColdAtoms.PairedState.amp_mk`

```lean
theorem PhyslibColdAtoms.PairedState.amp_mk {d : ℕ} (f : (Fin d → ℕ) → ℂ)
  (hf : PhyslibColdAtoms.PairedState.Decays f) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp (PhyslibColdAtoms.PairedState.mk f hf) n = f n
```

Hypotheses:

- `hf : PhyslibColdAtoms.PairedState.Decays f`

### `PhyslibColdAtoms.PairedState.ext`

```lean
theorem PhyslibColdAtoms.PairedState.ext {d : ℕ} {φ ψ : ↥(PhyslibColdAtoms.PairedState.Fock d)}
  (h :
    ∀ (n : Fin d → ℕ),
      PhyslibColdAtoms.PairedState.amp φ n = PhyslibColdAtoms.PairedState.amp ψ n) :
  φ = ψ
```

Hypotheses:

- `h : ∀ (n : Fin d → ℕ), PhyslibColdAtoms.PairedState.amp φ n = PhyslibColdAtoms.PairedState.amp ψ n`

### `PhyslibColdAtoms.PairedState.amp_add`

```lean
theorem PhyslibColdAtoms.PairedState.amp_add {d : ℕ} (φ ψ : ↥(PhyslibColdAtoms.PairedState.Fock d))
  (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp (φ + ψ) n =
    PhyslibColdAtoms.PairedState.amp φ n + PhyslibColdAtoms.PairedState.amp ψ n
```

### `PhyslibColdAtoms.PairedState.amp_sub`

```lean
theorem PhyslibColdAtoms.PairedState.amp_sub {d : ℕ} (φ ψ : ↥(PhyslibColdAtoms.PairedState.Fock d))
  (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp (φ - ψ) n =
    PhyslibColdAtoms.PairedState.amp φ n - PhyslibColdAtoms.PairedState.amp ψ n
```

### `PhyslibColdAtoms.PairedState.amp_smul`

```lean
theorem PhyslibColdAtoms.PairedState.amp_smul {d : ℕ} (c : ℂ) (φ : ↥(PhyslibColdAtoms.PairedState.Fock d))
  (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp (c • φ) n = c * PhyslibColdAtoms.PairedState.amp φ n
```

### `PhyslibColdAtoms.PairedState.amp_real_smul`

```lean
theorem PhyslibColdAtoms.PairedState.amp_real_smul {d : ℕ} (c : ℝ)
  (φ : ↥(PhyslibColdAtoms.PairedState.Fock d)) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp (c • φ) n = ↑c * PhyslibColdAtoms.PairedState.amp φ n
```

### `PhyslibColdAtoms.PairedState.amp_zero`

```lean
theorem PhyslibColdAtoms.PairedState.amp_zero {d : ℕ} (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp 0 n = 0
```

### `PhyslibColdAtoms.PairedState.inner_eq`

```lean
theorem PhyslibColdAtoms.PairedState.inner_eq {d : ℕ} (φ ψ : ↥(PhyslibColdAtoms.PairedState.Fock d)) :
  inner ℂ φ ψ =
    ∑' (n : Fin d → ℕ),
      (starRingEnd ℂ) (PhyslibColdAtoms.PairedState.amp φ n) * PhyslibColdAtoms.PairedState.amp ψ n
```

## B. Ladder operators

### `PhyslibColdAtoms.PairedState.up`

One more atom in mode `i`.

```lean
def PhyslibColdAtoms.PairedState.up {d : ℕ} (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ
```

Definition:

```lean
def up (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ := n + Pi.single i 1
```

### `PhyslibColdAtoms.PairedState.down`

One atom fewer in mode `i`.

```lean
def PhyslibColdAtoms.PairedState.down {d : ℕ} (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ
```

Definition:

```lean
def down (i : Fin d) (n : Fin d → ℕ) : Fin d → ℕ := n - Pi.single i 1
```

### `PhyslibColdAtoms.PairedState.up_same`

```lean
theorem PhyslibColdAtoms.PairedState.up_same {d : ℕ} (i : Fin d) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.up i n i = n i + 1
```

### `PhyslibColdAtoms.PairedState.up_of_ne`

```lean
theorem PhyslibColdAtoms.PairedState.up_of_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.up i n j = n j
```

Hypotheses:

- `h : j ≠ i`

### `PhyslibColdAtoms.PairedState.down_up`

```lean
theorem PhyslibColdAtoms.PairedState.down_up {d : ℕ} (i : Fin d) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.down i (PhyslibColdAtoms.PairedState.up i n) = n
```

### `PhyslibColdAtoms.PairedState.up_down`

```lean
theorem PhyslibColdAtoms.PairedState.up_down {d : ℕ} {i : Fin d} {n : Fin d → ℕ} (h : n i ≠ 0) :
  PhyslibColdAtoms.PairedState.up i (PhyslibColdAtoms.PairedState.down i n) = n
```

Hypotheses:

- `h : n i ≠ 0`

### `PhyslibColdAtoms.PairedState.up_comm`

```lean
theorem PhyslibColdAtoms.PairedState.up_comm {d : ℕ} (i j : Fin d) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.up i (PhyslibColdAtoms.PairedState.up j n) =
    PhyslibColdAtoms.PairedState.up j (PhyslibColdAtoms.PairedState.up i n)
```

### `PhyslibColdAtoms.PairedState.up_injective`

```lean
theorem PhyslibColdAtoms.PairedState.up_injective {d : ℕ} (i : Fin d) :
  Function.Injective (PhyslibColdAtoms.PairedState.up i)
```

### `PhyslibColdAtoms.PairedState.total_up`

```lean
theorem PhyslibColdAtoms.PairedState.total_up {d : ℕ} (i : Fin d) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.total (PhyslibColdAtoms.PairedState.up i n) =
    PhyslibColdAtoms.PairedState.total n + 1
```

### `PhyslibColdAtoms.PairedState.le_total`

```lean
theorem PhyslibColdAtoms.PairedState.le_total {d : ℕ} (i : Fin d) (n : Fin d → ℕ) :
  n i ≤ PhyslibColdAtoms.PairedState.total n
```

### `PhyslibColdAtoms.PairedState.sqrt_le_total`

```lean
theorem PhyslibColdAtoms.PairedState.sqrt_le_total {d : ℕ} (i : Fin d) (n : Fin d → ℕ) :
  √(↑(n i) + 1) ≤ ↑(PhyslibColdAtoms.PairedState.total n) + 1
```

### `PhyslibColdAtoms.PairedState.lowerFun`

`(aᵢf)(n) = √(nᵢ + 1) f(n + eᵢ)`.

```lean
def PhyslibColdAtoms.PairedState.lowerFun {d : ℕ} (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ
```

Definition:

```lean
noncomputable def lowerFun (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  (√(n i + 1 : ℝ) : ℂ) * f (up i n)
```

### `PhyslibColdAtoms.PairedState.raiseFun`

`(aᵢ†f)(n) = √nᵢ f(n - eᵢ)`.

```lean
def PhyslibColdAtoms.PairedState.raiseFun {d : ℕ} (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ
```

Definition:

```lean
noncomputable def raiseFun (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  if n i = 0 then 0 else (√(n i : ℝ) : ℂ) * f (down i n)
```

### `PhyslibColdAtoms.PairedState.raiseFun_up`

```lean
theorem PhyslibColdAtoms.PairedState.raiseFun_up {d : ℕ} (i : Fin d) (f : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.raiseFun i f (PhyslibColdAtoms.PairedState.up i n) =
    ↑√(↑(n i) + 1) * f n
```

### `PhyslibColdAtoms.PairedState.raiseFun_zero`

```lean
theorem PhyslibColdAtoms.PairedState.raiseFun_zero {d : ℕ} {i : Fin d} (f : (Fin d → ℕ) → ℂ) {n : Fin d → ℕ}
  (h : n i = 0) : PhyslibColdAtoms.PairedState.raiseFun i f n = 0
```

Hypotheses:

- `h : n i = 0`

### `PhyslibColdAtoms.PairedState.lower_decays`

```lean
theorem PhyslibColdAtoms.PairedState.lower_decays {d : ℕ} (i : Fin d) {f : (Fin d → ℕ) → ℂ}
  (hf : PhyslibColdAtoms.PairedState.Decays f) :
  PhyslibColdAtoms.PairedState.Decays (PhyslibColdAtoms.PairedState.lowerFun i f)
```

Hypotheses:

- `hf : PhyslibColdAtoms.PairedState.Decays f`

### `PhyslibColdAtoms.PairedState.raise_decays`

```lean
theorem PhyslibColdAtoms.PairedState.raise_decays {d : ℕ} (i : Fin d) {f : (Fin d → ℕ) → ℂ}
  (hf : PhyslibColdAtoms.PairedState.Decays f) :
  PhyslibColdAtoms.PairedState.Decays (PhyslibColdAtoms.PairedState.raiseFun i f)
```

Hypotheses:

- `hf : PhyslibColdAtoms.PairedState.Decays f`

### `PhyslibColdAtoms.PairedState.lower`

The annihilation operator of mode `i`.

```lean
def PhyslibColdAtoms.PairedState.lower {d : ℕ} (i : Fin d) :
  Module.End ℂ ↥(PhyslibColdAtoms.PairedState.Fock d)
```

Definition:

```lean
noncomputable def lower (i : Fin d) : Module.End ℂ (Fock d) where
  toFun φ := mk (lowerFun i (amp φ)) (lower_decays i (amp_decays φ))
  map_add' φ ψ := ext fun n => by simp [lowerFun, mul_add]
  map_smul' c φ := ext fun n => by simp [lowerFun]; ring
```

### `PhyslibColdAtoms.PairedState.raise`

The creation operator of mode `i`.

```lean
def PhyslibColdAtoms.PairedState.raise {d : ℕ} (i : Fin d) :
  Module.End ℂ ↥(PhyslibColdAtoms.PairedState.Fock d)
```

Definition:

```lean
noncomputable def raise (i : Fin d) : Module.End ℂ (Fock d) where
  toFun φ := mk (raiseFun i (amp φ)) (raise_decays i (amp_decays φ))
  map_add' φ ψ := ext fun n => by
    simp only [raiseFun, amp_mk, amp_add]
    split_ifs <;> ring
  map_smul' c φ := ext fun n => by
    simp only [raiseFun, amp_mk, amp_smul, RingHom.id_apply]
    split_ifs <;> ring
```

### `PhyslibColdAtoms.PairedState.amp_lower`

```lean
theorem PhyslibColdAtoms.PairedState.amp_lower {d : ℕ} (i : Fin d)
  (φ : ↥(PhyslibColdAtoms.PairedState.Fock d)) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp ((PhyslibColdAtoms.PairedState.lower i) φ) n =
    ↑√(↑(n i) + 1) * PhyslibColdAtoms.PairedState.amp φ (PhyslibColdAtoms.PairedState.up i n)
```

### `PhyslibColdAtoms.PairedState.amp_raise_up`

```lean
theorem PhyslibColdAtoms.PairedState.amp_raise_up {d : ℕ} (i : Fin d)
  (φ : ↥(PhyslibColdAtoms.PairedState.Fock d)) (n : Fin d → ℕ) :
  PhyslibColdAtoms.PairedState.amp ((PhyslibColdAtoms.PairedState.raise i) φ)
      (PhyslibColdAtoms.PairedState.up i n) =
    ↑√(↑(n i) + 1) * PhyslibColdAtoms.PairedState.amp φ n
```

### `PhyslibColdAtoms.PairedState.amp_raise_zero`

```lean
theorem PhyslibColdAtoms.PairedState.amp_raise_zero {d : ℕ} {i : Fin d}
  (φ : ↥(PhyslibColdAtoms.PairedState.Fock d)) {n : Fin d → ℕ} (h : n i = 0) :
  PhyslibColdAtoms.PairedState.amp ((PhyslibColdAtoms.PairedState.raise i) φ) n = 0
```

Hypotheses:

- `h : n i = 0`

### `PhyslibColdAtoms.PairedState.sqrt_mul_self_cast`

```lean
theorem PhyslibColdAtoms.PairedState.sqrt_mul_self_cast (j : ℕ) : ↑√(↑j + 1) * ↑√(↑j + 1) = ↑j + 1
```

### `PhyslibColdAtoms.PairedState.ladder`

The ladder operators of `d` modes.

```lean
def PhyslibColdAtoms.PairedState.ladder (d : ℕ) :
  LadderSystem ℂ (↥(PhyslibColdAtoms.PairedState.Fock d)) d
```

Definition:

```lean
noncomputable def ladder : LadderSystem ℂ (Fock d) d where
  a := lower
  ac := raise
  comm_a_ac i j := by
    change lower i * raise j - raise j * lower i = _
    refine LinearMap.ext fun φ => ext fun n => ?_
    rw [LinearMap.sub_apply, amp_sub, mul_apply_eq_comp, mul_apply_eq_comp, amp_lower]
    split_ifs with hij
    · subst hij
      rw [amp_raise_up, one_apply_eq_self]
      by_cases h : n i = 0
      · rw [amp_raise_zero _ h, h, ← mul_assoc]
        simp
      · obtain ⟨m, rfl⟩ : ∃ m, n = up i m := ⟨down i n, (up_down h).symm⟩
        rw [amp_raise_up, amp_lower, ← mul_assoc, ← mul_assoc, sqrt_mul_self_cast, sqrt_mul_self_cast, up_same]
        push_cast; ring
    · rw [LinearMap.zero_apply, amp_zero]
      by_cases h : n j = 0
      · rw [amp_raise_zero _ h, amp_raise_zero _ ((up_of_ne (Ne.symm hij) n).trans h)]; ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = up j m := ⟨down j n, (up_down h).symm⟩
        rw [up_comm, amp_raise_up, amp_raise_up, amp_lower, up_of_ne hij, up_of_ne (Ne.symm hij)]
        ring
  comm_a_a i j := by
    change lower i * lower j - lower j * lower i = 0
    refine LinearMap.ext fun φ => ext fun n => ?_
    rw [LinearMap.sub_apply, amp_sub, LinearMap.zero_apply, amp_zero, sub_eq_zero]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    simp only [mul_apply_eq_comp, amp_lower, up_comm i j, up_of_ne hij, up_of_ne hij.symm]
    ring
  comm_ac_ac i j := by
    change raise i * raise j - raise j * raise i = 0
    refine LinearMap.ext fun φ => ext fun n => ?_
    rw [LinearMap.sub_apply, amp_sub, LinearMap.zero_apply, amp_zero, sub_eq_zero]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    simp only [mul_apply_eq_comp]
    by_cases hi : n i = 0
    · rw [amp_raise_zero _ hi]
      by_cases hj : n j = 0
      · rw [amp_raise_zero _ hj]
      · obtain ⟨m, rfl⟩ : ∃ m, n = up j m := ⟨down j n, (up_down hj).symm⟩
        rw [amp_raise_up, amp_raise_zero _ ((up_of_ne hij m).symm.trans hi), mul_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = up i m := ⟨down i n, (up_down hi).symm⟩
      rw [amp_raise_up]
      by_cases hj : m j = 0
      · rw [amp_raise_zero _ hj, amp_raise_zero _ ((up_of_ne hij.symm m).trans hj), mul_zero]
      · obtain ⟨l, rfl⟩ : ∃ l, m = up j l := ⟨down j m, (up_down hj).symm⟩
        rw [amp_raise_up, up_comm, amp_raise_up, amp_raise_up, up_of_ne hij, up_of_ne hij.symm]
        ring
```

### `PhyslibColdAtoms.PairedState.ladder_isStar`

Creation is the adjoint of annihilation.

```lean
theorem PhyslibColdAtoms.PairedState.ladder_isStar {d : ℕ} :
  PhyslibColdAtoms.Depletion.IsStar (PhyslibColdAtoms.PairedState.ladder d)
```

## C. The paired state

### `PhyslibColdAtoms.PairedState.pairedFun`

`∏ᵢ cᵢ^{nᵢ}` if every mode has as many atoms as the opposite one, zero otherwise.

```lean
def PhyslibColdAtoms.PairedState.pairedFun.{u_1} {d : ℕ} {G : Type u_1} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (c : Fin d → ℂ) (n : Fin d → ℕ) : ℂ
```

Definition:

```lean
noncomputable def pairedFun (c : Fin d → ℂ) (n : Fin d → ℕ) : ℂ :=
  open Classical in if ∀ i, n (P.neg i) = n i then ∏ i, c i ^ n i else 0
```

### `PhyslibColdAtoms.PairedState.prod_up`

```lean
theorem PhyslibColdAtoms.PairedState.prod_up {d : ℕ} (c : Fin d → ℂ) (i : Fin d) (n : Fin d → ℕ) :
  ∏ j, c j ^ PhyslibColdAtoms.PairedState.up i n j = c i * ∏ j, c j ^ n j
```

### `PhyslibColdAtoms.PairedState.paired_decays`

```lean
theorem PhyslibColdAtoms.PairedState.paired_decays.{u_1} {d : ℕ} {G : Type u_1} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) {c : Fin d → ℂ}
  (hc : ∀ (i : Fin d), ‖c i‖ < 1) :
  PhyslibColdAtoms.PairedState.Decays (PhyslibColdAtoms.PairedState.pairedFun P c)
```

Hypotheses:

- `hc : ∀ (i : Fin d), ‖c i‖ < 1`

### `PhyslibColdAtoms.PairedState.balanced_up_up`

Adding a pair keeps the balance, and nothing else does.

```lean
theorem PhyslibColdAtoms.PairedState.balanced_up_up.{u_1} {d : ℕ} {G : Type u_1} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) (i : Fin d) (n : Fin d → ℕ) :
  (∀ (j : Fin d),
      PhyslibColdAtoms.PairedState.up i (PhyslibColdAtoms.PairedState.up (P.neg i) n) (P.neg j) =
        PhyslibColdAtoms.PairedState.up i (PhyslibColdAtoms.PairedState.up (P.neg i) n) j) ↔
    ∀ (j : Fin d), n (P.neg j) = n j
```

### `PhyslibColdAtoms.PairedState.exists_noQuasi`

**A state without quasiparticles exists.** For every finite set of momenta there is a state, not
zero, that all `u cᵢ + v c₋ᵢ†` with `i ≠ 0` annihilate, and `c₀` too. By `pair_energy_eq_iff` it has the
lowest energy of every pair `±k`.

```lean
theorem PhyslibColdAtoms.PairedState.exists_noQuasi.{u_1} {d : ℕ} {G : Type u_1} [AddCommGroup G]
  (P : PhyslibColdAtoms.PairHamiltonian.Momenta G d) {m G' : ℝ} (hm : 0 < m) (hG : 0 ≤ G')
  {k : Fin d → ℝ} (hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k)
  (hP : ∀ (i : Fin d), i ≠ P.zero → P.neg i ≠ i) :
  ∃ φ,
    φ ≠ 0 ∧
      PhyslibColdAtoms.Depletion.NoQuasi (PhyslibColdAtoms.PairedState.ladder d) P m G' k φ ∧
        ((PhyslibColdAtoms.PairedState.ladder d).a P.zero) φ = 0
```

Hypotheses:

- `hm : 0 < m`
- `hG : 0 ≤ G'`
- `hk : PhyslibColdAtoms.Depletion.IsWaveNumber P k`
- `hP : ∀ (i : Fin d), i ≠ P.zero → P.neg i ≠ i`
