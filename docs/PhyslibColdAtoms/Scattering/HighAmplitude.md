# The slopes of all partial amplitudes of large angular momentum

Module `PhyslibColdAtoms.Scattering.HighAmplitude`, source [`PhyslibColdAtoms/Scattering/HighAmplitude.lean`](../../../PhyslibColdAtoms/Scattering/HighAmplitude.lean).

## Overview

A wave of large angular momentum is compared with the free wave up to its turning point (`HighGap`) and by an integral equation
beyond it (`FarSlopes`). Both sides change it, and the two slopes of its amplitude in the wave number, by small powers of
`1/l`. So the amplitudes of all partial waves and their slopes can be added up.

## Key results

* `free_near_turning` : the free waves from just below the turning point on.
* `LongTail.exists_high_slopes` : **`|f_l|`, `|f_l'|` and `|f_l''|` are at most `C/(l+1)²`** from some `l` on, for a range of wave numbers.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.

## A. The free waves near the turning point

### `PhyslibColdAtoms.Scattering.IsFree.near_turning`

One free wave from just below its turning point on.

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.near_turning {l : ℕ} {g g' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') {σ M : ℝ} (h1 : 1 ≤ σ)
  (hσ : (σ ^ 2) ^ 2 = ↑l * (↑l + 1)) (hbig : 2 * M ≤ σ ^ 2) (hbig' : 2 * M ≤ ↑l * (↑l + 1))
  (b0 : ∀ (x : ℝ), σ ^ 2 ≤ x → |g x| ≤ 2 * σ) (b1 : ∀ (x : ℝ), σ ^ 2 ≤ x → |g' x| ≤ 1) {x : ℝ}
  (hx : 0 < x) (hxM : ↑l * (↑l + 1) - M ≤ x ^ 2) : |g x| ≤ 4 * σ ∧ |g' x| ≤ 4 * σ
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `h1 : 1 ≤ σ`
- `hσ : (σ ^ 2) ^ 2 = ↑l * (↑l + 1)`
- `hbig : 2 * M ≤ σ ^ 2`
- `hbig' : 2 * M ≤ ↑l * (↑l + 1)`
- `b0 : ∀ (x : ℝ), σ ^ 2 ≤ x → |g x| ≤ 2 * σ`
- `b1 : ∀ (x : ℝ), σ ^ 2 ≤ x → |g' x| ≤ 1`
- `hx : 0 < x`
- `hxM : ↑l * (↑l + 1) - M ≤ x ^ 2`

### `PhyslibColdAtoms.Scattering.free_near_turning`

**Both free waves from just below the turning point on** are at most `4(l(l+1))^{1/4}`, and so are their slopes.

```lean
theorem PhyslibColdAtoms.Scattering.free_near_turning {l : ℕ} (hl : 1 ≤ l) {M : ℝ} (hbig : 2 * M ≤ ↑l)
  {x : ℝ} (hx : 0 < x) (hxM : ↑l * (↑l + 1) - M ≤ x ^ 2) :
  (|PhyslibColdAtoms.Scattering.freeS l x| ≤ 4 * PhyslibColdAtoms.Scattering.LongTail.rootL l ∧
      |PhyslibColdAtoms.Scattering.freeC l x| ≤ 4 * PhyslibColdAtoms.Scattering.LongTail.rootL l ∧
        |PhyslibColdAtoms.Scattering.freeS' l x| ≤
            4 * PhyslibColdAtoms.Scattering.LongTail.rootL l ∧
          |PhyslibColdAtoms.Scattering.freeC' l x| ≤
            4 * PhyslibColdAtoms.Scattering.LongTail.rootL l) ∧
    |PhyslibColdAtoms.Scattering.freeCoeff l x| ≤ 1
```

Hypotheses:

- `hl : 1 ≤ l`
- `hbig : 2 * M ≤ ↑l`
- `hx : 0 < x`
- `hxM : ↑l * (↑l + 1) - M ≤ x ^ 2`

### `PhyslibColdAtoms.Scattering.SlopesLe.neg`

```lean
theorem PhyslibColdAtoms.Scattering.SlopesLe.neg.{u_1} {F : Type u_1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : ℝ → F} {k₀ b S : ℝ} (hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b S) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => -f k) k₀ b S
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.SlopesLe f k₀ b S`

### `PhyslibColdAtoms.Scattering.IsFree.slopes_at`

A free wave at a fixed distance `b` as a function of the wave number.

```lean
theorem PhyslibColdAtoms.Scattering.IsFree.slopes_at {l : ℕ} {g g' : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.IsFree l g g') {b k₀ N S : ℝ} (hb : 0 < b) (hk : 0 < k₀)
  (hbS : b ≤ S) (b0 : |g (k₀ * b)| ≤ N) (b1 : |g' (k₀ * b)| ≤ N)
  (hw : |PhyslibColdAtoms.Scattering.freeCoeff l (k₀ * b)| ≤ 1) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => g (k * b)) k₀ N S
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.IsFree l g g'`
- `hb : 0 < b`
- `hk : 0 < k₀`
- `hbS : b ≤ S`
- `b0 : |g (k₀ * b)| ≤ N`
- `b1 : |g' (k₀ * b)| ≤ N`
- `hw : |PhyslibColdAtoms.Scattering.freeCoeff l (k₀ * b)| ≤ 1`

## B. The comparison at the turning point

### `PhyslibColdAtoms.Scattering.LongTail.TurningAt`

A distance just below the turning point of the wave `l` at the wave number `k₀`, and what is needed of it.

```lean
structure PhyslibColdAtoms.Scattering.LongTail.TurningAt (L : PhyslibColdAtoms.Scattering.LongTail) (D k₂ : ℝ)
  (l : ℕ) (k₀ b S : ℝ) : Prop
```

Definition:

```lean
structure TurningAt (L : LongTail) (D k₂ : ℝ) (l : ℕ) (k₀ b S : ℝ) : Prop where
  k_pos : 0 < k₀
  core_lt : L.core < b
  one_le : 1 ≤ b
  le_scale : b ≤ S
  scale_le : S ≤ 2 * b
  near : l * (l + 1) - (L.bound + D + 3) ≤ (k₀ * b) ^ 2
  root_le : rootL l ^ 2 ≤ 3 * k₂ * b
  l_le : l ≤ 3 * k₂ * b
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_turningAt`

The numbers of `TurningAt`, for all large `l`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_turningAt {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k₂ k₀ B a : ℝ} {l : ℕ} (hk0 : 0 < k₀) (hk₂ : k₀ ≤ k₂) (hB : B = L.bound + D) (hB0 : 0 ≤ B)
  (ha1 : 1 ≤ a) (hca : L.core < a) (hl1 : 1 ≤ l)
  (hlN' : 2 * (B + 1) + 2 + 4 * a * (2 * k₂ + 1) < ↑l) :
  ∃ Λ κ b,
    0 < κ ∧
      k₀ < κ ∧
        κ ≤ 2 * k₂ ∧
          κ ^ 2 * b ^ 2 < Λ ∧
            b ≤ PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2 / κ ∧
              Λ + B = ↑l * (↑l + 1) ∧
                1 ≤ κ * (√Λ / κ) ∧
                  a < b ∧
                    ↑l * (↑l + 1) ≤ 8 * k₂ ^ 2 * b ^ 2 ∧
                      1 ≤ PhyslibColdAtoms.Scattering.riseRate Λ κ a ∧
                        L.TurningAt D k₂ l k₀ b (√Λ / κ)
```

Hypotheses:

- `hk0 : 0 < k₀`
- `hk₂ : k₀ ≤ k₂`
- `hB : B = L.bound + D`
- `hB0 : 0 ≤ B`
- `ha1 : 1 ≤ a`
- `hca : L.core < a`
- `hl1 : 1 ≤ l`
- `hlN' : 2 * (B + 1) + 2 + 4 * a * (2 * k₂ + 1) < ↑l`

### `PhyslibColdAtoms.Scattering.LongTail.exists_gap_bound`

**What the potential does to `u'/u` just below the turning point**, for all large `l` and a range of wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_gap_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k₁ k₂ : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ k₀ ∈ Set.Icc k₁ k₂,
          ∃ b S,
            L.TurningAt D k₂ l k₀ b S ∧
              (∀ᶠ (k : ℝ) in nhds k₀,
                  L.radial l k b ≠ 0 ∧ PhyslibColdAtoms.Scattering.freeS l (k * b) ≠ 0) ∧
                PhyslibColdAtoms.Scattering.SlopesLe
                  (fun k =>
                    L.radialSlope l k b / L.radial l k b -
                      k * PhyslibColdAtoms.Scattering.freeS' l (k * b) /
                        PhyslibColdAtoms.Scattering.freeS l (k * b))
                  k₀ (C / b ^ 5) S
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk : k₁ ≤ k₂`

## C. Beyond the turning point

### `PhyslibColdAtoms.Scattering.Volterra.farValue_smul`

The value far away is linear in the start.

```lean
theorem PhyslibColdAtoms.Scattering.Volterra.farValue_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {a : ℝ}
  (m : ↥(PhyslibColdAtoms.Scattering.Volterra.Kernel E a)) (c : ℝ) (x : E) :
  PhyslibColdAtoms.Scattering.Volterra.farValue m (c • x) =
    c • PhyslibColdAtoms.Scattering.Volterra.farValue m x
```

Hypotheses:

- `[CompleteSpace E]`

### `PhyslibColdAtoms.Scattering.LongTail.startPair`

The start of the integral equation beyond the turning point, for the wave that agrees with `ŝ_l` there. `G` is the difference
of the two values of `u'/u`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.startPair (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : ℝ × ℝ
```

Definition:

```lean
noncomputable def startPair (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : ℝ × ℝ :=
  (1 + k⁻¹ * (G k * (freeS l (k * b) * freeC l (k * b))), -(k⁻¹ * (G k * (freeS l (k * b) * freeS l (k * b)))))
```

### `PhyslibColdAtoms.Scattering.LongTail.factorPair_eq`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.factorPair_eq {L : PhyslibColdAtoms.Scattering.LongTail}
  {l : ℕ} {b k : ℝ} (hb : 0 < b) (hk : 0 < k) (hu : L.radial l k b ≠ 0)
  (hs : PhyslibColdAtoms.Scattering.freeS l (k * b) ≠ 0) :
  L.factorPair l k b =
    (L.radial l k b / PhyslibColdAtoms.Scattering.freeS l (k * b)) •
      PhyslibColdAtoms.Scattering.LongTail.startPair l b
        (fun k =>
          L.radialSlope l k b / L.radial l k b -
            k * PhyslibColdAtoms.Scattering.freeS' l (k * b) /
              PhyslibColdAtoms.Scattering.freeS l (k * b))
        k
```

Hypotheses:

- `hb : 0 < b`
- `hk : 0 < k`
- `hu : L.radial l k b ≠ 0`
- `hs : PhyslibColdAtoms.Scattering.freeS l (k * b) ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.farChange`

The value far away minus `(1, 0)`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.farChange (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : ℝ × ℝ
```

Definition:

```lean
noncomputable def farChange (L : LongTail) (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) : ℝ × ℝ :=
  farValue (tailOp L.U l b k) (startPair l b G k) - (1, 0)
```

### `PhyslibColdAtoms.Scattering.LongTail.startPair_eq`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.startPair_eq (l : ℕ) (b : ℝ) (G : ℝ → ℝ) (k : ℝ) :
  PhyslibColdAtoms.Scattering.LongTail.startPair l b G k =
    (1, 0) +
      ((ContinuousLinearMap.inl ℝ ℝ ℝ)
          (k⁻¹ *
            (G k *
              (PhyslibColdAtoms.Scattering.freeS l (k * b) *
                PhyslibColdAtoms.Scattering.freeC l (k * b)))) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ)
          (-(k⁻¹ *
              (G k *
                (PhyslibColdAtoms.Scattering.freeS l (k * b) *
                  PhyslibColdAtoms.Scattering.freeS l (k * b))))))
```

### `PhyslibColdAtoms.Scattering.LongTail.farChange_slopes`

**The two factors far away**, for the wave that agrees with `ŝ_l` at the turning point: `(1, 0)` up to a small change with small
slopes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.farChange_slopes {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k₂ : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hD0 : 0 ≤ D) {l : ℕ} (hl : 1 ≤ l)
  {k₀ b S e : ℝ} (hT : L.TurningAt D k₂ l k₀ b S) (hbig : 2 * (L.bound + D + 3) + 1 ≤ ↑l)
  {G : ℝ → ℝ} (hG : PhyslibColdAtoms.Scattering.SlopesLe G k₀ e S)
  (hη : 2048 * (e * PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2) / k₀ ≤ 1 / 2)
  (hμ : 1536 * PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2 * D / (k₀ * b ^ 5) ≤ 1 / 2) :
  (∀ᶠ (k : ℝ) in nhds k₀, ‖PhyslibColdAtoms.Scattering.tailOp L.U l b k‖ < 1) ∧
    PhyslibColdAtoms.Scattering.SlopesLe (L.farChange l b G) k₀
      (4096 * (e * PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2) / k₀ +
        96 * (1536 * PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2 * D / (k₀ * b ^ 5)))
      S
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hD0 : 0 ≤ D`
- `hl : 1 ≤ l`
- `hT : L.TurningAt D k₂ l k₀ b S`
- `hbig : 2 * (L.bound + D + 3) + 1 ≤ ↑l`
- `hG : PhyslibColdAtoms.Scattering.SlopesLe G k₀ e S`
- `hη : 2048 * (e * PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2) / k₀ ≤ 1 / 2`
- `hμ : 1536 * PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2 * D / (k₀ * b ^ 5) ≤ 1 / 2`

### `PhyslibColdAtoms.Scattering.LongTail.partialAmplitude_eq_farChange`

The amplitude from the two factors far away.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.partialAmplitude_eq_farChange
  {L : PhyslibColdAtoms.Scattering.LongTail} {D : ℝ}
  (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) {l : ℕ} {b k : ℝ} (hb : 0 < b)
  (hcb : L.core < b) (hk : 0 < k) (hu : L.radial l k b ≠ 0)
  (hs : PhyslibColdAtoms.Scattering.freeS l (k * b) ≠ 0)
  (hm : ‖PhyslibColdAtoms.Scattering.tailOp L.U l b k‖ < 1) {G : ℝ → ℝ}
  (hG :
    G = fun k =>
      L.radialSlope l k b / L.radial l k b -
        k * PhyslibColdAtoms.Scattering.freeS' l (k * b) /
          PhyslibColdAtoms.Scattering.freeS l (k * b)) :
  L.partialAmplitude l k =
    ↑(L.farChange l b G k).2 * ↑k⁻¹ *
      (1 + (↑(L.farChange l b G k).1 - Complex.I * ↑(L.farChange l b G k).2))⁻¹
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hb : 0 < b`
- `hcb : L.core < b`
- `hk : 0 < k`
- `hu : L.radial l k b ≠ 0`
- `hs : PhyslibColdAtoms.Scattering.freeS l (k * b) ≠ 0`
- `hm : ‖PhyslibColdAtoms.Scattering.tailOp L.U l b k‖ < 1`
- `hG : G = fun k => L.radialSlope l k b / L.radial l k b - k * PhyslibColdAtoms.Scattering.freeS' l (k * b) / PhyslibColdAtoms.Scattering.freeS l (k * b)`

### `PhyslibColdAtoms.Scattering.LongTail.exists_high_slopes`

**All partial amplitudes of large angular momentum and their two slopes** are at most `C/(l+1)²`, for a range of wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_high_slopes {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k₁ k₂ : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
  ∃ C,
    0 ≤ C ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ k ∈ Set.Icc k₁ k₂,
          PhyslibColdAtoms.Scattering.SlopesLe (L.partialAmplitude l) k (C / (↑l + 1) ^ 2) 1
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk : k₁ ≤ k₂`
