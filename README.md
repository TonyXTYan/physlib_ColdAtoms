# physlib_ColdAtoms

Machine-checked proofs of textbook cold atom physics, in Lean 4: harmonic traps, the ideal Bose gas and
its condensation, interacting condensates, collisions of two atoms of the same or of different species,
time of flight, and the methods by which such gases are simulated.

Every declaration is checked by Lean, with no `sorry` and no added axioms: `scripts/CheckAxioms.lean`
goes through the whole library and fails unless it uses only `propext`, `Classical.choice` and
`Quot.sound`. It runs on every push and pull request.

**Read the proofs:** [documentation website](https://tonyxtyan.github.io/physlib_ColdAtoms/), with every
statement and its hypotheses. AI agents: start at [docs/README.md](docs/README.md), the same reference as
plain text.

[What is proved](#what-is-proved) | [What is assumed](#what-is-assumed) |
[Use it in your project](#use-it-in-your-project) | [All results](#all-results) |
[Related libraries](#related-libraries) | [Building](#building)

## What is proved

- **[Trap levels](#trap-levels).** All levels of an anisotropic harmonic trap in any dimension, and
  how many lie below an energy.
- **[Ideal Bose gas](#ideal-bose-gas).** The Bose occupation from the states of identical bosons and the
  largest entropy; the condensed fraction `1 - (T/T_c)³` as the limit of a sum over levels, not of an
  integral; the shift of `T_c` for a finite number of atoms.
- **[Condensate](#condensate).** The Thomas-Fermi profile and its error; for a weak interaction, that no
  state of many atoms does better than one state shared by all (the mean-field limit), and condensation in a
  trap; the Bogoliubov spectrum, the quantum depletion and the energy of Lee, Huang and Yang;
  the core of a vortex and the energy of moving vortex pairs, rings and solitons.
- **[Two-atom scattering](#two-atom-scattering-and-the-coupling).** The scattering length, the
  low-energy limits, and the coupling `4πħ²a/m` for two atoms.
- **[From two atoms to a gas](#from-two-atoms-to-a-gas).** The coupling `4πħ²a/m` in the energy of many
  atoms, for a repulsion of any strength: the lowest energy of a uniform dilute gas is `(g/2)ρN` (Lieb and
  Yngvason 1998), with or without a condition at the walls, and that of a gas in a trap is the
  Gross-Pitaevskii energy (Lieb, Seiringer and Yngvason 2000). The atoms in the trap condense: the share of
  them in one state tends to one as their number grows (Lieb and Seiringer 2002).
- **[Two species](#two-species-unequal-masses-the-halo-statistics-and-entangled-pairs).** Unequal masses,
  the collision halo, identical bosons and fermions, every partial wave with a `1/r⁶` tail, that their sum
  is the only scattering wave and that a colliding packet ends with its amplitude, that every start of a
  collision has exactly one solution, and the Bell test on pairs from a halo and on the atoms of such a packet.
- **[Measurement](#measurement).** The Kalman filter as the best linear estimate from noisy pictures, the
  limits of feedback cooling with a noisy detector, and of feedback with a delay.
- **[Time of flight](#time-of-flight).** Free expansion, the far field, the expansion of a condensate and
  the inversion of its aspect ratio.
- **[Simulation methods](#simulation-methods).** What the standard numerical methods keep exactly, and how
  large their errors are.
- **[Atoms exchanged with a classical field](#atoms-exchanged-with-a-classical-field)** and
  **[the classical field at a finite temperature](#the-classical-field-at-a-finite-temperature).** Jumps
  of one atom, and the approach to the thermal state.

## What is assumed

Lean checks that the conclusions follow. These steps go into the statements as hypotheses or as the model,
and are **not** proved here:

- **From two atoms to a gas.** For a repulsive potential, the lowest energy of a dilute gas is proved to be
  that of the coupling `4πħ²a/m`, for a uniform gas and in every smooth trap that grows at infinity, and the
  atoms in such a trap are proved to condense. **Not** proved: how fast the limits are reached, condensation in
  a uniform gas of any size, and anything of this for an attractive potential. The rows on the trapped condensate and on
  Bogoliubov's theory start from one state for all atoms, with the coupling `4πħ²a/m` as a hypothesis. The
  mean-field limit there is a different one, for bounded interactions that get weaker with the number of
  atoms, with the Born value `∫w` as the coupling.
- **One state for all atoms.** The time-dependent Gross-Pitaevskii equation assumes that atoms that start
  in one state stay in one state. That its solutions exist and are smooth is assumed where a row says
  so. Its ground state is proved to exist in three dimensions, for a repulsion in a smooth trap that grows at
  infinity.
- **Bogoliubov's approximation.** What it drops is bounded for each fixed state above a coherent
  condensate. That the true ground state is of this kind is not proved.
- **Scattering potentials.** They depend on the distance alone, with no spin-dependent part. Many rows hold away from a
  zero-energy resonance, and the bounds on the higher partial waves need a condition that has to be checked
  for each potential.
- **Bell tests.** One pair per trial and ideal pulses, except in the rows that treat extra pairs, loss,
  whole trials and detuned or real pulses.
- **The classical field.** That it describes a Bose gas is a hypothesis, and the finite-temperature section
  starts from the Fokker-Planck equation, not from the noisy equation.
- **Numerical methods.** They are mathematical objects with exact arithmetic. Nothing here says that a given
  program implements them.

The Status column of each table names the hypotheses of that row.

## Use it in your project

The library is built with Lean `v4.36.0` and Mathlib `v4.36.0`, so your `lean-toolchain` file has to say
`leanprover/lean4:v4.36.0`. Add this to your `lakefile.toml`:

```toml
[[require]]
name = "PhyslibColdAtoms"
git = "https://github.com/TonyXTYan/physlib_ColdAtoms"
rev = "main"  # better: a commit, so that your build does not change
```

Fetch it, with a prebuilt Mathlib (the rest is compiled on your machine):

```
lake update PhyslibColdAtoms
lake exe cache get
```

Then import one file, or everything with `import PhyslibColdAtoms`:

```lean
import PhyslibColdAtoms.BoseGas.CriticalTemperature

-- N₀/N → max(0, 1 - τᵈ) for N atoms at the temperature τ·T_c(N)
#check @PhyslibColdAtoms.HarmonicTrap.tendsto_condensedFraction
```

It builds on [TonyXTYan/physlib](https://github.com/TonyXTYan/physlib), a fork of
leanprover-community/physlib, pinned to commit `9e41c32`, and on
[physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics), pinned to `6a29ac2`. Lake
fetches both.

## All results

In the tables, `name` (`Folder/File`) is a declaration in `PhyslibColdAtoms/Folder/File.lean`, written
without its namespace. Where only the file is given, the line above the table names the folder. "Proved" means that Lean checked the statement with the hypotheses that its row names.

### Trap levels

Files in `Trap/`.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| Counting under a sloping plane: the number of `n ∈ ℕᵈ` with `∑ εᵢnᵢ ≤ E` is between `Eᵈ/(d! ∏ εᵢ)` and `(E + ∑ εᵢ)ᵈ/(d! ∏ εᵢ)`, for every `E ≥ 0` | `count_ge`, `count_le`, `tendsto_count` (`Trap/Counting`) | proved |
| Anisotropic harmonic trap in `d` dimensions, made of Physlib's one-dimensional oscillators: product waves solve the stationary equation with `E = ∑ (nᵢ + 1/2)ħωᵢ` | `HarmonicTrap`, `wave_tise` (`Trap/Levels`) | proved |
| **These are all the levels**: any square-integrable solution of `Hψ = Eψ`, even in the weak sense, is a finite sum of product waves with energy `E`; the product waves are complete in `d` dimensions; the solutions with energy `E` form a space whose dimension is the number of `n` with that energy, so the count below includes every level with its multiplicity | `ae_zero_of_orthogonal_prod` (`Trap/Completeness`), `weak_solution_eq`, `exists_energy_eq`, `finrank_stationary`, `numLevels_eq_sum_finrank` (`Trap/AllLevels`) | proved; no condition on the slope of `ψ`, only that it is square integrable |
| **Number of levels below `E`**: `(E - E₀)³ ≤ 6ħ³ω₁ω₂ω₃ · N(E) ≤ (E + E₀)³` with `E₀` the lowest energy, so `N(E)/E³ → 1/(6ħ³ω₁ω₂ω₃)`; the same in any dimension | `numLevels_three_bounds`, `tendsto_numLevels_three`, `numLevels_ge`, `numLevels_le`, `tendsto_numLevels` (`Trap/Levels`) | proved |
| Round trap: `(N+1)(N+2)/2` levels with `N` quanta (from physlib_QuantumMechanics), `(N+1)(N+2)(N+3)/6` with at most `N` | `ncard_shell_three`, `six_mul_numLevels_round` (`Trap/Levels`) | proved |

</details>

### Ideal Bose gas

Files in `BoseGas/`.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| Bose occupation of one level from the weights `e^{-nx}`, `x = (E - μ)/kT`: mean `1/(eˣ - 1)`, variance `n̄(1 + n̄)`; between `e^{-x}` and `1/x`, with the limits of few and many atoms | `mean_occupation`, `variance_occupation`, `exp_neg_lt_bose`, `bose_lt_inv`, `inv_sub_half_lt_bose`, `tendsto_bose_mul_exp`, `tendsto_mul_bose` (`BoseGas/Occupation`) | proved; the weights are derived in the next rows |
| **States of identical bosons**: amplitudes of `N` atoms that do not change under relabelling are exactly the functions of the occupation numbers, and the energy acts as `∑ nᵢεᵢ` | `occupation_eq_iff`, `byOccupation`, `byOccupation_energy` (`BoseGas/ManyBosons`) | proved; no interactions |
| **Grand canonical weights** `e^{-(E - μN)/k_BT}/Z`: the one distribution over all states of the gas with the largest entropy at given mean energy and mean number; they are the probabilities of Physlib's canonical ensemble for the energy `E - μN` | `entropy_le_gibbs`, `eq_gibbs_of_entropy_ge` (`BoseGas/MaximumEntropy`), `HarmonicTrap.entropy_le`, `probability_eq_gibbs` (`BoseGas/GrandCanonical`) | proved; the principle of largest entropy is the starting point, and `β`, `μ` are taken to exist for the given means |
| **Product over levels**, also for infinitely many: `Z = ∏ᵢ 1/(1 - e^{-xᵢ})`, finite when the Bose occupations have a finite sum; occupations of different levels are independent and one level has the weights `e^{-nx}`; mean number and mean energy are sums over levels | `hasProd_partitionSum`, `levels_independent`, `hasSum_one_level`, `hasSum_mean_cost` (`BoseGas/OccupationStates`), `HarmonicTrap.hasSum_mean_number` (`BoseGas/GrandCanonical`) | proved |
| **Detailed balance**: with factors `1 + n` for the final levels, collisions `1 + 2 ⇄ 3 + 4` that conserve energy run equally fast both ways; **and only** the Bose occupation has this property | `detailed_balance`, `eq_bose_of_balance` (`BoseGas/Occupation`) | proved; converse for continuous `n(E) > 0` on `E ≥ 0` |
| Ideal Bose gas in a trap, `d ≥ 2`: atoms in excited levels `= ∑ₖ zᵏ(∏ᵢ 1/(1 - e^{-kħωᵢ/k_BT}) - 1)`, finite even at `z = 1` (saturation); each `N > 0` fixes one fugacity | `hasSum_excited`, `excited_le_saturated`, `existsUnique_fugacity` (`BoseGas/TrapCondensation`) | proved; no interactions |
| Saturated number: `N_ex · ∏ (ħωᵢ/k_BT) → ζ(d)` as `k_BT → ∞` in a fixed trap, `d ≥ 2` | `tendsto_excited`, `tendsto_saturated` (`BoseGas/TrapCondensation`, `BoseGas/CriticalTemperature`) | proved; **the sum over levels is not replaced by a density of states** |
| **Condensed fraction**: `N` atoms at `T = τT_c(N)` in a fixed trap, `d ≥ 2`, have `N₀/N → max(0, 1 - τᵈ)` as `N → ∞`, so `1 - (T/T_c)³` in space | `tendsto_condensedFraction`, `tendsto_condensed` (same files) | proved; no interactions |
| Critical temperature `k_BT_c = ħ(N∏ωᵢ/ζ(d))^{1/d}` for `d ≥ 2`: factor `√6/π` in the plane, between `0.940` and `0.941` in space | `criticalTemp`, `criticalTemp_pow`, `criticalTemp_two`, `criticalTemp_three_bounds`, `zetaSum_three_bounds` (`BoseGas/CriticalTemperature`, `BoseGas/ZetaSum`) | proved |
| **Next term of the saturated number**: `N_sat = ζ(d)/∏xᵢ + ζ(d-1)∑xᵢ/(2∏xᵢ) + …` with `xᵢ = ħωᵢ/k_BT`, for `d ≥ 3`; in space, at every temperature, correct up to `(∑xᵢ)²/∏xᵢ` from below and the same times `3/4 + log(1 + 1/x_min)/4` from above | `tendsto_excited_second`, `excited_three_ge`, `excited_three_le` (`BoseGas/SaturatedNumber`) | proved from the sum over levels; `d = 2`, where a logarithm appears, is not treated |
| **Critical temperature of `N` atoms**, defined as the one temperature at which the full excited levels hold exactly `N`: for `d ≥ 3` it lies below the large-cloud value by an energy that tends to `ζ(d-1)/(2dζ(d)) ∑ħωᵢ`, a relative shift `ζ(d-1)/(2ζ(d)^{1-1/d}) (ω_mean/ω_geom) N^{-1/d}`, with the number `0.726` to `0.729` in space | `existsUnique_saturated`, `finiteCriticalTemp`, `tendsto_shift`, `tendsto_relative_shift`, `shift_coefficient_three` (`BoseGas/FiniteNumberShift`) | proved; a finite gas has no sharp transition, so this **definition** is a choice, and the condensed fraction at it tends to zero (`tendsto_condensedFraction_finite`); no interactions |
| The same in space for finite `N`: once `A = ∑ħωᵢ ≤ (4/5)k_BT_c^∞`, the critical temperature is lower than `T_c^∞`, and the leading shift is correct up to `A²/(2k_BT_c^∞) (1 + log(1 + k_BT_c^∞/ħω_min)/4)` | `finiteCriticalTemp_lt`, `shift_three_error` (`BoseGas/FiniteNumberShift`) | proved; no interactions, whose own shift is not included |

</details>

### Condensate

Files in `Condensate/`.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **Thomas-Fermi profile** `n = max(0, μ - V)/g` in an anisotropic trap, for repulsion `g > 0`: the only minimiser of `∫ (Vn + ½gn²)` at fixed `N`, and any other density costs at least `½g∫(n - n_TF)²` more | `energy_ge`, `ae_eq_of_energy_le`, `potential_add_density` (`Condensate/ThomasFermi`) | proved for the energy without its kinetic term; the next row bounds the error |
| **Error of the Thomas-Fermi energy**: with `δ = ħ²(ω₁² + ω₂² + ω₃²)/μ²`, proportional to `(Na/a_ho)^{-4/5}` for a given shape of the trap, the lowest Gross-Pitaevskii energy lies between `𝓔_TF` and `𝓔_TF (1 + 21δ log(1 + 1/δ))/(1 - 15δ/2)²`, so in a fixed trap their ratio tends to one as `Na/a_ho → ∞`; a wave with energy `𝓔_TF + η` has `½g∫(\|φ\|² - n_TF)² ≤ η` | `gpGround_ge`, `gpGround_le`, `density_error`, `minimiser_density_error`, `tendsto_energy_ratio` (`Condensate/ThomasFermiError`, `Condensate/SmoothedProfile`) | proved; upper bound for `δ < 2/15`; that the lowest value is reached is not proved |
| Its radii `Rᵢ = √(2μ/m)/ωᵢ`, `N = (8π/15)(μ/g)R₁R₂R₃`, `μ = (ħω̄/2)(15Na/a_ho)^{2/5}`, energy `(5/7)μN` | `integral_density`, `chemicalPotential_eq`, `chemicalPotential_pow`, `energy_density`, `energy_parts` (`Condensate/ThomasFermi`) | proved; same energy; `g = 4πħ²a/m` is a definition here, derived for two atoms in `Scattering/` |
| **Gross-Pitaevskii energy from many atoms**: `N` bosons in one state `ψ` with a pair interaction `w` have the energy `N(∫((ħ²/2m)\|∇ψ\|² + V\|ψ\|²) + ((N-1)/2)∬w\|ψ\|²\|ψ\|²)`; when the range of `w` goes to zero at fixed `g = ∫w`, this tends to the Gross-Pitaevskii energy of `√N ψ` with coupling `g(N-1)/N` | `manyEnergy_product`, `tendsto_pairEnergy`, `tendsto_manyEnergy` (`Condensate/ManyAtoms`) | proved; hypothesis: all atoms are in one state, justified for weak bounded interactions in the rows on the mean-field limit. `g = ∫w` is the Born value, not `4πħ²a/m` |
| Lowest energy of `N` atoms: at most that of the best product state, for `V, w ≥ 0` | `groundEnergy_le`, `groundEnergy_div_le` (`Condensate/ManyAtoms`) | proved; the other half is the next row |
| **Mean-field limit: no correlated state does better.** With the interaction `w/(N-1)` the lowest energy per atom of `N` bosons tends to that of the best single state; for `w` of positive type it is at most `w(0)/(2(N-1))` lower | `meanFieldLimit`, `meanFieldLimit_cosTransform`, `groundEnergy_bounds`, `groundEnergy_bounds_positive` (`Condensate/MeanField`) | proved for `V ≥ 0` and every `w` that is a difference of two measurable interactions of positive type, so every `w` with an integrable Fourier transform, repulsive or attractive; no minimiser is assumed to exist. Such a `w` is bounded and does not get stronger or shorter in range with `N`: this is **not** the dilute-gas theorem of Lieb, Seiringer and Yngvason, and says nothing about `4πħ²a/m` |
| Interactions of positive type, `∑ᵢⱼ cᵢcⱼw(xᵢ-xⱼ) ≥ 0`: every `w(x) = ∫g(k)cos(k·x)dk` with `g ≥ 0`, so a Gaussian; with integrable `g` of any sign, `w` is a difference of two | `isPositiveType_cosTransform`, `isPositiveType_gaussian`, `cosTransform_eq_sub`, `IsPositiveType.nonneg_against` (`Condensate/PositiveType`) | proved |
| A mixture of states never has less energy than the best single state: the root of its density, smoothed as `√(ρ + δ²) - δ`, has no more kinetic energy | `gradSq_smoothRoot_le`, `mixture_ge`, `mixture_ge_integral` (`Condensate/MixedStates`) | proved for a bounded, measurable `w` |
| **Most atoms are in one state**: if in the mean field of `φ` everything outside `φ` costs at least `Δ`, the share of atoms outside is at most `w(0)/(2(N-1)Δ)` in a state of lowest energy, so their number stays bounded | `energy_ge_share`, `one_sub_share_le` (`Condensate/Condensation`) | proved for `w` of positive type; hypothesis: the gap `Δ`. The next row removes it for a weak interaction |
| **Condensation in a harmonic trap**: for every `ε > 0` one state, the same for all `N`, holds a share of at least `1 - ε` of the atoms, in every state of many atoms with nearly the lowest energy | `HarmonicTrap.exists_condensate`, `HarmonicTrap.gap` (`Condensate/TrapGap`), `exists_hasGap` (`Condensate/Condensation`) | proved for `w ≥ 0` of positive type with `w(0) < ħωᵢ` for every axis; interaction `w/(N-1)`, zero temperature |
| **Stationary Gross-Pitaevskii equation**: a twice continuously differentiable state of lowest energy at fixed `N` solves `-(ħ²/2m)Δφ + Vφ + g\|φ\|²φ = μφ` everywhere, with `μ = (∫((ħ²/2m)\|∇φ\|² + V\|φ\|² + g\|φ\|⁴))/N` | `hasDerivAt_gpEnergy`, `stationary_of_minimiser` (`Condensate/GrossPitaevskii`) | proved for a continuous potential; that a minimiser exists and is twice continuously differentiable is assumed here, and proved in three dimensions in the table on the way [from two atoms to a gas](#from-two-atoms-to-a-gas) |
| Time-dependent equation `iħ∂ₜψ = Hψ`, with `H` the gradient of the energy: `e^{-iμt/ħ}φ` solves it, and it **conserves the number of atoms and the energy** | `stationary_solves`, `number_conserved`, `energy_conserved` (`Condensate/GrossPitaevskii`) | proved for a continuous potential and twice continuously differentiable solutions that fall off faster than `\|x\|⁻ᵈ`, together with their derivatives; hypothesis: atoms that start in one state stay in one state |
| **Linearised equation as a derivative**: `e^{-iμt/ħ}(√n + sφ)` misses the Gross-Pitaevskii equation by exactly `sLφ + O(s²)`, up to the common phase `e^{-iμt/ħ}`; Bogoliubov waves solve it up to `O(s²)`, uniformly in space and time | `residual_disturbed`, `hasDerivAt_residual`, `wave_iff`, `spectrum`, `residual_wave_le` (`Condensate/Linearised`) | proved in any dimension |
| **Pair Hamiltonian from the many-atom Hamiltonian**: with `a₀ = c₀ + √(nΩ)` and `μ = gn`, `H - μN = -gn²Ω/2 + H₂ + g√(n/Ω)H₃ + (g/2Ω)H₄` exactly, and `H₂` is one pair Hamiltonian for each `±k` plus the condensate mode | `contact_element`, `hamiltonian_displace`, `quadratic_eq`, `quadratic_diagonal` (`Condensate/PairHamiltonian`) | proved; finitely many momenta, contact interaction |
| What Bogoliubov drops: at most `g√(n/Ω)‖H₃v‖ + (g/2Ω)‖H₄v‖` on a state `v`, so it vanishes as `Ω → ∞` at fixed density and a fixed finite set of momenta | `error_le`, `tendsto_error` (`Condensate/PairHamiltonian`) | proved for each fixed state above the coherent condensate; that the true ground state is of this kind is not proved |
| **Bogoliubov spectrum** `E(k) = √(ε(ε + 2gn))` of a uniform condensate, from the linearised Gross-Pitaevskii equation and from the pair Hamiltonian by `α = ua + vb†` | `linearised_iff`, `bdg_nontrivial_iff`, `diagonalise` (`Condensate/Bogoliubov`) | proved; both starting points are derived in the rows above |
| Its limits: `E² = (ħck)² + ε²`, `E/ħk → c = √(gn/m)`, `E - ε → gn`; Landau's critical velocity is `c`; attraction makes `0 < ħ²k² < 4m\|g\|n` unstable | `energy_eq_sound`, `tendsto_sound`, `tendsto_free`, `landau`, `unstable_iff` (`Condensate/Bogoliubov`) | proved |
| **Atoms outside the condensate at zero temperature**: a state has the lowest energy of every pair `±k` exactly when no quasiparticle operator `α = uaₖ + va₋ₖ†` can lower it, and then it holds `v² = ((ε + gn)/E - 1)/2` atoms at each `k ≠ 0` | `pair_energy_eq_iff`, `meanNumber_eq`, `quadratic_energy_ge` (`Condensate/Depletion`) | proved from the pair Hamiltonian; what that leaves out is in the rows above |
| Such a state **exists**: amplitudes `∏ (-v/u)^{nₖ}`, one factor for each pair `±k`, on occupation numbers with `nₖ = n₋ₖ`, so the atoms leave the condensate in pairs | `ladder`, `exists_noQuasi` (`Condensate/PairedState`), `exists_state_depletion` (`Condensate/DepletedDensity`) | proved; finitely many momenta |
| From a sum over the momenta of a box to an integral: `hᵈ ∑_{n ≠ 0} f(h‖n‖) → ∫ f(‖x‖) dᵈx` for a decreasing `f ≥ 0`, continuous on `(0, ∞)` and with a finite integral over space, which may be infinite at the origin | `summable_box`, `tendsto_box` (`Condensate/BoxSum`) | proved in any dimension |
| **Quantum depletion**: the density outside the condensate has a finite value for all momenta of a box, and tends to `(m gn₀)^{3/2}/(3π²ħ³)` in a large box; with `g = 4πħ²a/m` the depleted fraction is `x` up to a factor between `1 - 2x` and `1`, where `x = (8/3√π) √(na³)` and `n` counts all atoms | `tendsto_partialDepletion`, `tendsto_boxDepletion`, `depletedDensity_eq`, `depletedFraction_le`, `le_depletedFraction`, `tendsto_depletedFraction` (`Condensate/DepletedDensity`) | proved within Bogoliubov's approximation; hypothesis: the two-atom coupling `4πħ²a/m` holds in the gas |
| **Tail of the momentum distribution**: `k⁴v² → (m gn₀/ħ²)² = (4πn₀a)²`, with `(κ/k)⁴(1 - 4(κ/k)²) ≤ v² ≤ (κ/k)⁴` at every `k`, `κ = √(m gn₀)/ħ`; for long waves `kv² → κ/2` | `tendsto_tail`, `vAmp_sq_le`, `vAmp_sq_ge`, `tendsto_tail_scatteringLength`, `tendsto_small` (`Condensate/DepletedDensity`) | proved; same hypotheses; for a contact interaction, so for `k` well below the inverse range of the real one |
| **Energy beyond the mean field**: `(gn²/2)(1 + (128/15√π) √(na³))` per volume (Lee, Huang, Yang) | `energy_renormalised`, `tendsto_boxCorrection`, `correctionDensity_eq` (`Condensate/GroundEnergy`) | sum and limit proved; hypotheses: as above, and the relation `g₀ = g + (g²/Ω)∑1/(2ε)` between the bare and the true coupling is put in by hand; in the sum over pairs `g₀` is replaced by `g` |
| **Core of a vortex** with `d` quanta: `∫ (1 - f²)² d²r = πd²` in units of `ξ² = ħ²/(m g n₀)`, for every solution `f` of the radial equation, which has no closed form; so its interaction energy is `d²πn₀ħ²/(2m)` (Brezis, Merle and Rivière 1994) | `IsVortexProfile.integral_core_plane`, `IsVortexProfile.interaction_energy` (`Condensate/VortexCore`) | proved; that a profile exists and approaches the uniform gas is assumed |
| **Waves of permanent form**, such as a vortex pair, a ring or a grey soliton, that move along the axis `a`: their energy is `(ħ²/m)∫\|∂ₐφ\|²`, with the derivative along the motion alone (Jones and Roberts 1982) | `divergence_stress`, `energy_eq` (`Condensate/MovingWave`) | proved in any dimension; that the wave exists and the integrals converge is assumed |
| Sound with phenomenological damping, `iħ∂ₜψ = (1 - iγ)(H - μ)ψ`: with `G = gn` the amplitude decays at `γ(ε + G)/ħ` and oscillates at `√(E² - γ²G²)/ħ`; waves with `E < γG` do not oscillate, and one of their two rates vanishes like `k²` | `isDampedWave_iff`, `isRate_iff`, `rate_of_oscillating`, `rate_of_overdamped`, `slow_rate_le` (`Condensate/DampedSound`) | proved for weak standing waves; the damped equation is phenomenological |
| At a hard wall `√n tanh(z/ξ)` solves the Gross-Pitaevskii equation, and the wall pushes away the atoms of a layer of thickness `ξ` | `wallWave_solves`, `integral_missing` (`Condensate/WallProfile`) | proved |

</details>

### Two-atom scattering and the coupling

Files in `Scattering/`.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| Radial equation `u'' = (mV/ħ² - k²)u` for a potential that may jump: a solution exists, value and slope at one point fix it, and it depends continuously on the potential with an explicit bound | `isRadialWave_wave`, `IsRadialWave.unique`, `abs_wave_sub_wave_le` (`Scattering/RadialWave`) | proved; hypothesis: `V` is bounded and measurable outside an optional hard core, zero beyond a range `R` |
| Two atoms in space with centre of mass at rest: `Ψ = u(r)/r` solves `-ħ²/2m (Δ₁ + Δ₂)Ψ + VΨ = (ħ²k²/m)Ψ` | `laplacian_radial`, `two_atom_equation` (`Scattering/TwoAtoms`) | proved where `V` is continuous |
| **Scattering length** `a`: beyond the range the zero-energy wave is `∝ r - a`, and `a` is the only such number; the wave is flat at a resonance | `u_zero_eq`, `eq_scatteringLength`, `u_zero_resonance` (`Scattering/ScatteringLength`) | proved |
| Repulsion: `core ≤ a ≤ R` and `a` is at most its Born value; Born approximation, without a hard core, `a(λ)/λ → ∫ s²(mV/ħ²) ds` for a weak potential of either sign | `core_le_scatteringLength`, `scatteringLength_le_range`, `scatteringLength_le_born`, `tendsto_born` (same file) | proved |
| Phase shift and s-wave amplitude exist and are unique; `Im f = k\|f\|²`, `σ ≤ 4π/k²` | `u_eq_sin`, `phaseShift_unique`, `eq_amplitude`, `im_amplitude`, `crossSection_le` (`Scattering/LowEnergy`) | proved; for the s-wave |
| **Low energy**: `k cot δ → -1/a`, `f → -a`, `σ → 4πa²` (`8πa²` for identical bosons); at a resonance `k²σ → 4π` | `tendsto_k_cot`, `tendsto_amplitude`, `tendsto_crossSection`, `tendsto_crossSection_bosons`, `tendsto_crossSection_resonance` (same file) | proved; away from a zero-energy resonance, except the last statement |
| Hard sphere `a = R`; square well `a = R - tan(qR)/q` with resonances at `qR = (n + 1/2)π`, `a → ∓∞` on the two sides of the first; square barrier `a = R - tanh(κR)/κ`, a hard sphere as `κ → ∞` | `hardSphere_scatteringLength`, `well_scatteringLength`, `well_resonance_iff`, `tendsto_well_below`, `tendsto_well_above`, `barrier_scatteringLength`, `tendsto_barrier` (`Scattering/Examples`) | proved |
| **The coupling, first way**: `∫ V ψ₀ d³x = 4πħ²a/m` exactly, `ψ₀` the zero-energy pair wave that is `1` far away; with a hard core, the same number from the flux of `∇ψ₀`; `g ≤ ∫ V d³x` for repulsion, equal to first order in `V` | `integral_potential_mul_pairWave`, `coupling_eq_integral`, `flux_pairWave`, `coupling_le_integral`, `tendsto_coupling_born` (`Scattering/Coupling`) | proved for two atoms, away from a zero-energy resonance |
| **The coupling, second way**: when the two atoms stay within a distance `L` of each other, the s-wave levels of a pair shift by `g\|φₙ(0)\|²` up to terms smaller than `1/L³`, for `g = 4πħ²a/m` and no other `g`, hard core or not | `exists_levels`, `tendsto_level_shift`, `tendsto_energy_sub_contact`, `eq_coupling_of_tendsto` (`Scattering/PairLevels`) | proved for two atoms, away from a zero-energy resonance; for many atoms see [the next section](#from-two-atoms-to-a-gas) |

</details>

### From two atoms to a gas

Files in `DiluteGas/`. The potential `V ≥ 0` depends on the distance alone and has a finite range; it may be
as strong as one likes and have a hard core. `a` is its scattering length and `g = 4πħ²a/m`. Waves of many
atoms are continuously differentiable and vanish where two cores overlap; nothing else is assumed about
them, and there is no condition at the walls of the box unless a row says so. In a trap the waves have
compact support, as large as one likes.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **Dyson's lemma**: `a\|f(R)\|² ≤ ∫₀ᴿ r²(\|f'\|² + (mV/ħ²)\|f\|²) dr` for every wave `f` along a ray and every `R` beyond the range | `dyson_ray` (`DiluteGas/DysonRay`) | proved |
| **A strong potential traded for a weak one**: in a convex region, `N` atoms have at least the energy of a soft potential between each atom and its nearest neighbour, of longer range and with a strength given by `a` alone | `dyson_star`, `dyson_among`, `dyson_atom` (`DiluteGas/DysonLemma`), `dyson_many` (`DiluteGas/BoxEnergy`) | proved for every wave of `N` atoms, however correlated |
| **Gap of the kinetic energy in a cube of side `ℓ`**: `⟨\|Ψ\|²⟩ - \|⟨Ψ⟩\|² ≤ (ℓ²/2)∑ᵢ⟨\|∇ᵢΨ\|²⟩`, with a factor that does not depend on `N` | `integral_norm_sq_le_sum`, `box_gap` (`DiluteGas/BoxGap`) | proved; the best factor is `ℓ²/π²` |
| **`N` atoms in a box, from below**: energy at least `(g/2)N(N-1)/ℓ³` times an explicit factor | `integral_soft_ge` (`DiluteGas/SoftAverage`), `mean_energy_ge`, `boxEnergy_ge` (`DiluteGas/BoxEnergy`) | proved for every wave of `N` atoms |
| **From above**: the product over all pairs of a wave near `ψ₀ = 1 - a/r` has the energy `(g/2)N(N-1)/ℓ³` up to a factor near one and terms of order `1/ℓ⁶`; it does not change when atoms are exchanged | `pairTrial`, `lintegral_pairTrial_le` (`DiluteGas/PairTrial`), `jastrow_symm`, `mean_jastrow_energy_le`, `mean_jastrow_norm_ge` (`DiluteGas/BoxUpper`) | proved |
| **The coupling `4πħ²a/m` for `N` atoms**: the lowest energy of `N` bosons in a cube of side `ℓ` has `ℓ³E₀(N, ℓ) → (g/2)N(N-1)` as `ℓ → ∞` | `tendsto_boxGround` (`DiluteGas/BoxLimit`) | proved for every fixed `N`; no assumption about the state of the atoms |
| **A dilute gas of any number of atoms, from below**: for every `θ > 0` there is a density `ρ₀` such that every wave of `N ≥ N₀` atoms in a cube at a density `ρ ≤ ρ₀` has at least the energy `(1-θ)(g/2)ρN`; `ρ₀` does not depend on `N` | `gas_ge` (`DiluteGas/GasCells`), `gasEnergy_ge`, `dilute_gas_ge` (`DiluteGas/GasEnergy`) | proved; the lower half of the theorem of Lieb and Yngvason (1998) |
| **From above**: the product over all pairs of the whole gas. One atom at a time is taken out of the wave, so its tiny norm drops out of the energy | `remove_atom`, `gasWave_energy_le` (`DiluteGas/GasTrial`), `boxGround_dilute_le` (`DiluteGas/GasLimit`) | proved for any number of atoms, after Dyson (1957) |
| **The energy of a dilute Bose gas**: for every `ε > 0` there is a density `ρ₀` such that `\|E₀/(ρN) - g/2\| ≤ ε` for `N ≥ N₀` bosons at any density `ρ ≤ ρ₀`; `E₀/(ρN) → g/2` along any sequence of gases with `N → ∞` and `ρ → 0` | `dilute_gas_energy`, `tendsto_dilute_gas` (`DiluteGas/GasLimit`) | proved; the theorem of Lieb and Yngvason (1998), without a rate, and without the limit `N → ∞` at one fixed density as a number |
| **The walls do not matter**: the same for waves that vanish at the walls, where `N₀` depends on the density | `dilute_gas_energy_walls` (`DiluteGas/GasLimit`) | proved |
| **The trap taken out of the wave**: with a wave `Φ > 0` of one atom and `Ψ = ∏ Φ(xᵢ) F`, the energy of `Ψ` in the trap `W` is that of `F` without a trap, with the weight `∏ Φ²`, plus the potential `W - ΔΦ/Φ` | `integral_trapped_eq` (`DiluteGas/TrapWave`) | proved for every wave of compact support |
| **A gas in a trap, from below**, in small cells where the density hardly changes, and **from above**, with one wave for the whole gas | `trapped_ge` (`DiluteGas/TrapCells`), `trap_lower` (`DiluteGas/TrapLower`), `trapWave_energy_le` (`DiluteGas/TrapTrial`), `trap_upper` (`DiluteGas/TrapUpper`) | proved; the two finite bounds hold for any number of atoms, the two limits as in the next row |
| **The energy of a dilute gas in a trap is the Gross-Pitaevskii energy**: for `N` bosons in the trap `L⁻²V(x/L)` with `L = λN`, so that `Na/L` is fixed, `L²E₀/N → ∫((ħ²/2m)\|∇φ\|² + Vφ² + ½(g/λ)φ⁴)` with `g = 4πħ²a/m` | `tendsto_trapGround`, `tendsto_trapGround_of_minimiser` (`DiluteGas/TrapLimit`) | proved, the energy part of the theorem of Lieb, Seiringer and Yngvason (2000), without a rate; here `φ` is a given positive solution of the Gross-Pitaevskii equation, and the last rows show that it exists |
| **Such a `φ` has the lowest Gross-Pitaevskii energy** among waves of compact support; and **a trap where nothing is assumed**: a harmonic trap with a dip, in which `φ` is a Gaussian for every coupling | `IsCondensate.le_energy` (`DiluteGas/TrapLimit`), `gauss_gp`, `tendsto_trapGround_gauss` (`DiluteGas/TrapExample`) | proved |
| **The Gross-Pitaevskii ground state exists**: for `g ≥ 0`, in a continuously differentiable trap that grows at infinity, there is a `φ > 0` with two continuous derivatives that solves `-(ħ²/2m)Δφ + Vφ + gφ³ = μφ`, goes to zero far away, and has the lowest energy among all continuously differentiable states of finite energy | `exists_limit_wave` (`DiluteGas/GroundCompact`), `exists_weak_state` (`DiluteGas/GroundWeak`), `pos_of_equation` (`DiluteGas/GroundPositive`), `contDiff_field_one`, `contDiff_field_two` (`DiluteGas/SourceField`), `exists_condensate` (`DiluteGas/GroundState`), `exists_gp_state` (`DiluteGas/GroundLimit`) | proved, in three dimensions |
| **The energy of a dilute gas in any such trap**: `L²E₀/N` tends to the lowest Gross-Pitaevskii energy with `g = 4πħ²a/m`, with no assumption on the state of the atoms or on `φ`; so also in a harmonic trap of any three frequencies | `tendsto_trapGround_lowestGP`, `tendsto_trapGround_harmonic` (`DiluteGas/GroundLimit`) | proved for a repulsion of finite range and any strength, without a rate |
| **The rest of the energy bound**: half of the kinetic energy relative to the condensate, `∏φ² \|∇ᵢF\|²`, of the atoms that are farther than `R` from all others comes on top of the lower bound | `share`, `farDensity` (`DiluteGas/DysonLemma`), `trap_lower_far` (`DiluteGas/TrapLower`) | proved; the balls of radius `R` about all atoms fill as small a part of the trap as one likes |
| **A wave in a cube with a hole** is close to its mean if its slope is small outside of a set of small volume and bounded in it | `cube_hole_le` (`DiluteGas/OneAtom`), `one_atom_stretched_le` (`DiluteGas/OneAtomTrap`) | proved, with constants that are far from the best ones |
| **Bose-Einstein condensation in a trap**: in waves whose energy per atom, times `L²`, gets as close to the lowest one as one likes, the share of the atoms in the Gross-Pitaevskii ground state `φ(x/L)` tends to one as `N → ∞` with `Na/L` fixed | `occupation`, `outside_le` (`DiluteGas/Occupation`), `condensation`, `exists_condensed_wave`, `tendsto_condensate_fraction` (`DiluteGas/Condensation`) | proved for a repulsion of finite range and any strength, in every continuously differentiable trap that grows at infinity; the theorem of Lieb and Seiringer (2002), without a rate |

</details>

### Two species: unequal masses, the halo, statistics and entangled pairs

`m_r = m₁m₂/M` is the reduced mass and `M = m₁ + m₂`. A `ShortRange` potential is `U = 2m_r V/ħ²`, so
every row of the last table holds for two different atoms with `m` read as `2m_r`.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **Centre of mass and relative motion separate**: `Δ₁/m₁ + Δ₂/m₂ = Δ_X/M + Δ_x/m_r` for every wave of two atoms that is twice differentiable at the point, in any dimension | `laplacian_separation`, `schroedinger_product`, `kinetic_eq` (`Scattering/ReducedMass`) | proved |
| Two different atoms with total momentum `ħK`: `e^{iK·X}u(r)/r` has the energy `ħ²K²/2M + ħ²k²/2m_r` | `two_species_equation` (same file) | proved where `V` is continuous; no relative angular momentum |
| **Coupling of two species** `g = 2πħ²a/m_r`: from `∫ V ψ₀ d³x`, from the flux when there is a hard core, and from the levels in a large sphere; equal masses give `4πħ²a/m` | `integral_speciesPotential_mul_pairWave`, `flux_pairWave_species`, `tendsto_species_energy_sub_contact`, `eq_speciesCoupling_of_tendsto`, `speciesCoupling_self` (same file) | proved for two atoms, away from a zero-energy resonance; bounded potentials of finite range, as above |
| **One potential, different masses**: `u₁'(R)u₂'(R)(a₂ - a₁) = ∫(U₂ - U₁)u₁u₂`; for a repulsive potential `a` grows with the reduced mass; for hard spheres it does not change | `sub_scatteringLength`, `scatteringLength_massScale_mono`, `hardSphere_massScale` (`Scattering/MassScaling`) | proved; hypothesis: the potential `V(r)` is the same for both pairs (Born-Oppenheimer) |
| **The collision halo**: momentum and energy conservation leave exactly one unit vector free; the species come out on spheres in velocity with the same centre `V` and the radii `(m₂/M)\|v₁ - v₂\|` and `(m₁/M)\|v₁ - v₂\|`; the momenta of the two atoms cancel in the centre-of-mass frame | `isElastic_iff_direction`, `norm_sub_centre_left`, `norm_sub_centre_right`, `back_to_back` (`Scattering/Halo`) | proved; elastic collisions of two atoms, no later collisions |
| After a time `t` of flight, also under uniform gravity, the two spheres still have the same centre and `t` times these radii; clouds with a spread of velocities make a shell with a width, but only the spread of the total momentum blurs the back-to-back correlation | `norm_flight_sub`, `abs_norm_flight_sub_le`, `abs_norm_sub_centre_mean_le`, `back_to_back_spread` (same file) | proved |
| **S-wave scattering fills the halo evenly**, whatever the potential; every velocity component has the variance `r²/3`, and the two atoms are fully anticorrelated along each axis | `scattered_flux`, `haloMean_sWave`, `haloFraction_sWave`, `mean_velocity_mul`, `mean_velocity_cross` (`Scattering/Directions`) | proved; hypothesis: the share of atoms in `dΩ` is `\|f\|²dΩ/σ`, which the flux of the outgoing wave supports |
| **Statistics**: exchange of equal masses is the parity of the relative wave, and an odd wave has no s-wave part; so the s-wave gives `4π\|f\|²` for different atoms, `8π\|f\|²` for identical bosons and `0` for identical fermions at every energy; for any amplitude the last two add up to twice the first | `exchange_iff`, `integral_odd_wave`, `identical_sWave`, `identicalCrossSection_add`, `exchanged_right_angle` (`Scattering/Statistics`) | proved; fermions in the same spin state; the amplitude `f(n) ± f(-n)` with each pair counted once is the definition for identical atoms |
| **The p-wave** of every short-range potential, with or without a hard core: `(x·e)v(r)` with `(r⁴v')' = r⁴(U - k²)v` exists, is unique, depends continuously on the energy, and solves the equation of two atoms of any masses; for equal masses it changes sign under exchange | `regWave_eq`, `regWave_unique`, `exists_regWave_sub_le` (`Scattering/RegularWave`, for every angular momentum), `p_wave_equation`, `pairPWave_swap` (`Scattering/PWaveSpace`) | proved; the equation in space where `V` is continuous |
| **Threshold law of the p-wave**: `tan δ₁/k³ → -V_p` and `f₁/k² → -V_p`, with the scattering volume `V_p` read from the zero-energy wave `1 - 3V_p/r³`; `V_p = R³/3` for a hard sphere; `Im f₁ = k\|f₁\|²` | `tendsto_tan_pWave`, `tendsto_pAmplitude`, `pWave_zero_eq`, `eq_scatteringVolume`, `hardSphere_scatteringVolume`, `im_pAmplitude` (`Scattering/PWave`) | proved away from a p-wave resonance |
| **Identical fermions stop colliding at low energy**: with s-wave and p-wave together different atoms have `4π\|f₀\|² + 12π\|f₁\|²`, bosons `8π\|f₀\|² → 8πa²`, fermions `24π\|f₁\|² = 24πV_p²k⁴` to leading order | `crossSection_s_add_p`, `tendsto_crossSection_fermions`, `tendsto_crossSection_bosons_s_add_p` (same file) | proved for these two waves; with every wave included in the last rows of this table |
| **A collision makes one coherent superposition of all directions**: with a contact term, scattered pairs of the same energy have the same amplitude and phase at every time and to all orders; first-order amplitude `-(iG/ħ)∫e^{i(ε-ε₀)s/ħ}ds` with an error of at most `(\|G\|nt/ħ)²/2` | `eq_of_energy_eq`, `sum_normSq`, `first_order`, `norm_on_shell_sub_le` (`Scattering/HaloPairs`) | proved; hypotheses: `n` modes, one sharp total and one sharp initial relative momentum |
| **Two pairs of opposite directions on the halo are a Bell state**: `π/2` Bragg pulses on both atoms give `E = -cos(φ_A + φ_B)` and `S = 2√2`, for any two masses; one atom alone is an incoherent mixture of its momenta with purity `1/n` for `n` equally likely directions | `bell`, `bell_of_norm_eq`, `chsh`, `reducedState_eq`, `purity_eq_inv_card` (same file) | proved; as above, and one pair per trial, ideal pulses, coincidences in the chosen modes only; the rows below take these away one by one |
| **What a collision adds to any wave packet, to all orders**: for a bounded interaction the wave exists at all times and is unique, keeps its norm, and the scattered part is at most `(1/ħ)∫₀ᵗ‖V U(s)φ‖ds` | `exists_isWave`, `IsWave.unique`, `IsWave.norm_eq`, `IsWave.norm_sub_le` (`Scattering/ScatteredWave`) | proved; any Hilbert space, no limit on the number of modes |
| **Slow identical fermions stop colliding, with every partial wave included**: for an odd packet with wave vectors up to `q`, in turns per length (`e^{2πik·r}`), the scattered wave has at most the norm `(t/ħ)2πq∫\|φ\|dk(∫W²r²d³r)^{1/2}` | `norm_scattered_le_of_odd`, `norm_scattered_le_of_odd_of_le` (`Scattering/PacketScattering`) | proved to all orders; bounded potentials with finite `∫W²r²`, no hard core; the bound grows with the time |
| **Everything beyond the s-wave at once**: for a radial potential the scattered wave of any packet is the same in all directions up to `(t/ħ)4π∫\|k\|\|φ\|dk(∫W²r²d³r)^{1/2}`; for an interaction that acts on the s-wave only it is exactly the same | `norm_anisotropy_le` (same file), `IsWave.symmetry_eq` (`Scattering/ScatteredWave`) | proved, as above, `k` in turns per length; for sharp momenta the last rows of this table have a bound without the strength of the potential |
| **The Bell test with wave packets instead of sharp momenta**: `E = -𝒱cos(φ_A + φ_B - α)` and `S = 2√2𝒱`, where `𝒱` is the overlap of the two branches over their mean weight; a violation iff `𝒱 > 1/√2`; also for mixed initial states and any spread of the total momentum | `packetTable_splitter`, `packetCorr_splitter`, `packet_chsh`, `packet_violation_iff`, `one_sub_le_visibility`, `visibility_ge_of_slices` (`Scattering/PacketBell`) | proved; one pair per trial, ideal `π/2` pulses, coincidences in the chosen packets |
| **The contrast that a collision gives**: for any packet, a radial bounded potential and all orders, `𝒱 ≥ 1 - (A + ε)²/N` with the bound `ε` for everything beyond the s-wave and the change `A` of the wave across one selection, which the Doppler shift `2⟨p - p', x⟩` bounds if the wave there is a smooth function of the energy alone | `halo_visibility_ge`, `visibility_ge_of_mirror`, `norm_sq_offset_sub`, `radial_mismatch_le` (`Scattering/HaloContrast`) | proved; the initial packet has no weight in the two selections, which have the same shape, symmetric under the mirror that exchanges the two directions |
| **Closed formula**: Gaussian selections of width `w` on a halo of thickness `s`, directions at the angle `ϑ`: `𝒱 = (1 + ρ²sin²ϑ/4(1 + ρ))^{-1/2}`, `ρ = w²/s²`; full contrast for opposite directions; a violation iff `ρ²sin²ϑ < 4(1 + ρ)` | `gaussShell_visibility`, `gaussShell_opposite`, `gaussShell_violation_iff` (same file) | proved; the halo is taken as flat across a selection |
| **A mirror pulse half way takes the time of flight out** for every packet; a phase of at most `η` from unequal times costs at most the contrast `η` | `visibility_flight`, `visibility_echo`, `visibility_dephased_ge` (`Scattering/PacketBell`) | proved; ideal mirror pulse |
| **Pulses that are not ideal**: the correlation for any unitary pulses that may depend on the momentum; square pulses with detunings `\|Δ\| ≤ rΩ` change it by at most `2(r_A + r_B) + 2(r_A² + r_B²) + 9r_A²r_B²` | `packetCorr_pulses`, `abs_packetCorr_sub_le`, `abs_packetCorr_detuned_le`, `doppler_detuning` (same file) | proved; each pulse couples two momenta only |
| **Extra pairs and loss on top of the momentum spread**: a violation iff `𝒱(1 + μ)/(1 + 3μ) > 1/√2` with `μ` pairs per mode, and with every trial kept, a missing atom counted as a fixed outcome `±1` and equal efficiencies `η`, iff `η > 2/(1 + √2𝒱)` | `violation_with_extra_pairs_iff`, `violation_with_loss_iff` (same file) | proved; the weights for extra pairs are those of thermal pair numbers, proved in `physlib_QuantumOptics` |
| **Potentials with a long tail**, such as `-C₆/r⁶`: if `∫r²\|U\|dr` is finite, the wave far away is the free one, the scattering length exists and is unique, `α a = c + ∫sUu ds`, the scattering lengths of the cut potentials tend to it, and `f → -a`, `σ → 4πa²`; what lies beyond `R` in a `1/r⁶` tail counts like `R⁻³` | `tendsto_u_sub_outer`, `tendsto_u_zero_sub`, `eq_scatteringLength`, `tendsto_cut_scatteringLength`, `tendsto_amplitude`, `tendsto_crossSection`, `integrable_of_inv_six`, `tail_le_of_inv_six` (`Scattering/LongTail`) | proved for the s-wave, away from a resonance; the potential is bounded outside the core; for all other waves see the last rows of this table |
| **Every partial wave**: the free waves `x j_l(x)`, `-x y_l(x)` with their equation, their form far away and their sizes for `x ≤ 1`; for every short-range potential, with or without a hard core, the wave of angular momentum `l`, its phase shift and its amplitude with `Im f_l = k\|f_l\|²`; the same as above for `l = 0` and `l = 1` | `hasDerivAt_freeS'`, `tendsto_freeS`, `free_match_le` (`Scattering/FreeWaves`), `hasDerivAt_radialSlope`, `wave_outside`, `phase_far`, `im_partialAmplitude`, `partialAmplitude_one` (`Scattering/PartialWaves`), `partialAmplitude_zero` (`Scattering/HigherWaves`) | proved; the radial equation where `V` is continuous |
| **A bound on the higher waves without the strength of the potential**: if `R u_l'(R)/u_l(R) ≥ 1` at the range `R`, then `\|tan δ_l\| ≤ (kR)^{2l+1}/((2l+1)!!(2l-1)!!)` for `l ≥ 1`, `kR ≤ 1`; all waves beyond the s-wave together are at most `(9/8)R(kR)²` in every direction, and all beyond the p-wave `R(kR)⁴/8` | `abs_waveSin_le` (`Scattering/PartialWaves`), `norm_sub_sWave_le`, `norm_sub_spWave_le`, `abs_legendre_le_one` (`Scattering/HigherWaves`, `Scattering/Legendre`) | proved, hard and steep cores included; finite range, the tail follows below; that the partial-wave series is the wave in space is the last row |
| **When that condition holds**: by Sturm's comparison one wave without a zero up to `R` decides about all higher ones: the zero-energy s-wave if `0 ≤ a < R`, the zero-energy p-wave for `l ≥ 2` if `-R³/6 ≤ V_p < R³/3`, both for `kR ≤ 1`; or any wave at any energy that meets the condition itself, for all higher `l` and lower energies; always for a repulsive potential, `l ≥ 1` and `kR ≤ 1` | `RadialFrom.compare`, `growsAtEdge_of_scatteringLength`, `growsAtEdge_of_scatteringVolume`, `growsAtEdge_of_wave`, `growsAtEdge_of_nonneg` (`Scattering/EdgeGrowth`) | proved for measurable potentials; a wave that has zeros, as in a potential with bound states of that `l`, has to be checked by itself, see the next row |
| **Waves with zeros, as in a deep potential**: between two zeros of a wave lies one of the same wave at any higher energy (Sturm), so the number of zeros up to `R` never falls with the energy; if a wave has as many at `κ` as at zero energy and `R u'(R)/u(R) ≥ 1` at `κ`, it has that for all `0 ≤ k ≤ κ`; the finitely many waves up to and including the first one without a zero therefore settle the condition for every `l ≥ 1`: all of them must meet it at `κ`, and those below the last must have as many zeros at `κ` as at zero energy | `exists_zero_between`, `finite_nodes`, `ncard_nodes_mono`, `growsAtEdge_of_nodes`, `SixTail.of_nodes` (`Scattering/NodeCount`) | proved for measurable potentials, hard cores and `1/r⁶` tails included; the values at the two energies are an input |
| **The Bell test on the halo with every partial wave**: `S ≥ 2√2(1 - 2ε²/(\|f₀\| - ε)²)` for two different directions while `ε = (9/8)R(kR)² < \|f₀\|`, and `S → 2√2` as `k → 0` | `halo_chsh_ge`, `halo_chsh_ge_of_pWave`, `halo_chsh_ge_of_scatteringLength`, `tendsto_halo_chsh` (`Scattering/HigherWaves`) | proved under the condition above; sharp momenta, one pair per trial, only pairs in the two selected directions counted, ideal pulses, `a ≠ 0` and no resonance for the limit |
| **Low-energy cross-sections with every partial wave**: `4πa²` for different atoms, `8πa²` for identical bosons, `24πV_p²k⁴` to leading order for identical fermions, who have `σ ≤ (81π/8)R²(kR)⁴` for all `kR ≤ 1` | `tendsto_crossSection_all_waves`, `crossSection_fermions_le` (same file) | proved under the condition above, away from resonances |
| **How large a free wave can be at a finite distance**: for `g = Aŝ_l + Bĉ_l` that grows before its turning point, `g² ≤ 320x⁴(l(l+1))^{-3/2}(A² + B²)` for `x ≥ 1`, one bound for all `l ≥ 1` that can be summed with the weights `2l + 1` | `energy_le`, `sq_le_turning`, `sq_le_envelope`, `sq_le_near` (`Scattering/FreeEnvelope`) | proved from the equation alone; the constant is not sharp |
| **Every partial wave of a potential with a `1/r⁶` tail**: far away the wave of each `l` is again a free one, `Aŝ_l + Bĉ_l`, and its amplitude is the limit of those of the cut potentials; along the tail the amplitude changes by at most `∫\|U\|u²/(k²(A² + B²))dr` | `tendsto_radial_sub`, `tendsto_factors`, `tendsto_flow`, `partialAmplitude_zero` (`Scattering/TailWaves`), `norm_flow_sub_le`, `grows_near`, `grows_far`, `norm_flow_le` (`Scattering/AmplitudeFlow`) | proved, `U` measurable and bounded outside the core; the first two statements need no condition on the waves |
| **All waves together, with the whole tail** `\|U\| ≤ D/r⁶` beyond `R`: everything beyond the s-wave is at most `ε = (9/8)R(kR)² + Dk²(75/(32R) + 680k)`, everything beyond the p-wave at most `R(kR)⁴/8 + 683Dk³`; `S ≥ 2√2(1 - 2ε²/(\|f₀\| - ε)²)` on the halo for two different directions while `ε < \|f₀\|`, and `S → 2√2`; the scattering volume exists, `f₁/k² → -V_p`, and `σ → 4πa²`, `8πa²`, `24πV_p²k⁴` | `norm_sub_sWave_le`, `norm_sub_spWave_le`, `halo_chsh_ge`, `tendsto_halo_chsh`, `tendsto_scatteringVolume`, `tendsto_partialAmplitude_one`, `tendsto_crossSection_all_waves` (`Scattering/TailAllWaves`) | proved if `4D ≤ R⁴` and the waves `l ≥ 1` of the potential cut at `R` grow there up to some `κ ≤ 1/R`, for which one p-wave at `κ` that has no zero and `R u'(R)/u(R) ≥ 1` is enough (`of_pWave`), or finitely many waves with zeros at two energies (`of_nodes`); constants not sharp; limits away from a zero-energy resonance of the s-wave, `S → 2√2` for `a ≠ 0` |
| **A plane wave in partial waves** (Rayleigh): `e^{ixt} = Σ_l (2l+1) i^l j_l(x) P_l(t)` for `x > 0`, `\|t\| ≤ 1`; and a series of partial waves in space may be differentiated term by term when the radial functions fall fast enough with `l` | `hasSum_planeWave` (`Scattering/PlaneWave`), `laplacian_partialWave`, `laplacian_series` (`Scattering/SeriesInSpace`) | proved |
| **The sum of all partial waves is the scattering wave of two atoms**: at any energy the series converges, solves `(-ħ²Δ₁/2m₁ - ħ²Δ₂/2m₂ + V)Ψ = EΨ` for any two masses, vanishes on a hard core, and far away is `e^{ik·x} + f(n)e^{ikr}/r + o(1/r)` in every direction at once, with `f` the amplitude of the rows above | `laplacian_waveInSpace`, `waveInSpace_core` (`Scattering/WaveInSpace`), `two_atom_equation`, `waveInSpace_far`, `summable_partialAmplitude` (`Scattering/WaveFarAway`), `eventually_highWave` (`Scattering/HighWaveSeries`) | proved for every `U` that is measurable and bounded outside the core with `\|U\| ≤ D/r⁶` from some distance on, finite range included, with no condition on the waves; the equation where `V` is continuous and the atoms do not coincide |
| **It is the only scattering wave**: a wave of the relative motion that solves `Δψ = (U - k²)ψ` beyond the core, with `rψ → 0` at the core (at the centre if there is none) and the form `e^{ik·x} + f(n)e^{ikr}/r + o(1/r)` far away in every direction at once, is the sum of the row above, and `f` is its amplitude | `isScatteringWave_iff`, `eq_waveInSpace_of_contDiffAt` (`Scattering/OnlyWave`), `IsScatteringWave.unique` (`Scattering/WaveUnique`), `eq_zero_of_integral_legendre` (`Scattering/DirectionsComplete`) | proved for the same potentials, which may jump; the equation is asked for on average over smooth test functions, which every solution with two continuous derivatives satisfies |
| **A colliding wave packet ends with this amplitude**: a packet `Ψ = ∫ φ(K) ψ_K e^{-iE_K t/ħ} dK` of the waves above is the free packet long before the collision, `∫ \|Ψ - Ψ_free\|² → 0`, and long after it the free packet plus the outgoing wave with the amplitude `f`, `∫ \|Ψ - Ψ_free - Ψ_scattered\|² → 0`; it solves `iħ ∂Ψ/∂t = (ħ²/2m_r)(-Δ + U)Ψ`, with `rΨ → 0` at the core | `packet_before`, `packet_after` (`Scattering/CollidingPacket`), `packet_equation`, `packet_core` (`Scattering/PacketEquation`), `exists_range_bound` (`Scattering/WavesOfARange`) | proved for the same potentials and every continuous `φ` that is zero except for wave numbers from some `k₁ > 0` to some `k₂`; integrals over all space beyond the core; the equation on average over smooth test functions; no other solution starts as this packet, as the row "The start of a collision fixes the whole flight" says |
| **Where the atoms are found after the collision**: in directions into which no atom flew before, the probability per solid angle tends to `2π ∫ \|k² ∫ φ(ke) f(k, e → n) dΩ(e)\|² dk`; for a narrow beam, over which `f` changes by at most `δ`, the inner integral is `f` times `∫ φ(ke) dΩ(e)`, up to `δ ∫ \|φ(ke)\| dΩ(e)` | `packet_in_cone` (`Scattering/CollidingPacket`), `tendsto_scattered_late`, `norm_haloAmplitude_sub_le` (`Scattering/PacketHalo`), `freePacket_cone`, `tendsto_wave_cone` (`TimeOfFlight/Cones`) | proved, as above, for any measurable set of directions; the directions of the beam are in the next row |
| **The momenta after the collision**: long after it the packet is again a free one, with the momentum amplitudes `φ_out(K) = φ(K) + (i\|K\|/2π) ∫ φ(\|K\|e) f(\|K\|, e → K/\|K\|) dΩ(e)`, `∫ \|Ψ - Ψ_free[φ_out]\|² → 0`; in every cone of directions, those of the beam included, the probability tends to `(2π)³∫\|φ_out\|²d³K` | `packet_out`, `packet_in_every_cone`, `isPacket_outMomenta` (`Scattering/OutMomenta`), `tendsto_momenta` (`Scattering/MeasuredMomenta`), `tendsto_farWave` (`TimeOfFlight/FarWave`) | proved, as above |
| **No atoms are lost in the collision**: the beam and the scattered atoms together hold what came in, `∫\|φ_out\|²d³K = ∫\|φ\|²d³K`, at each energy too; what is missing from the beam is what is found in all other directions; the optical theorem `∫\|f(k, e → n)\|²dΩ(n) = (4π/k) Im f(k, e → e)` with every partial wave. The probability to find the exact packet anywhere tends to `(2π)³∫\|φ\|²d³K` both for `t → -∞` and for `t → ∞` | `integral_norm_sq_outMomenta`, `beam_loss`, `optical_theorem`, `atoms_before`, `atoms_after` (`Scattering/AtomsConserved`), `integral_norm_sq_add_scattered` (`Scattering/OpticalTheorem`), `integral_legendre_mul_self`, `integral_legendre_mul_of_ne` (`Scattering/LegendreProjections`) | proved with a hard core and the whole `1/r⁶` tail; in time as limits `t → ±∞`, and at every time in the next row |
| **The number of atoms stays the same during the collision too**: `∫\|Ψ(x, t)\|²d³x = (2π)³∫\|φ\|²d³K` at every time `t`. Each partial wave keeps its own atoms: nothing flows through the core, and what flows through a far sphere averages out over the energies. Two packets stay as far apart as they start, so the packet at one time fixes its whole flight | `integral_norm_sq_wholePacket`, `integral_norm_sq_wholePacket_sub`, `eq_of_wholePacket_eq` (`Scattering/CountAtAllTimes`), `lintegral_waveAt`, `integral_radial_mul`, `tendsto_integral_radial` (`Scattering/RadialCount`) | proved with a hard core and the whole `1/r⁶` tail, for packets of the exact scattering waves with momenta in a bounded range away from zero |
| **The start of a collision fixes the whole flight**: two solutions of `iħ ∂Ψ/∂t = (ħ²/2m_r)(-Δ + U)Ψ` beyond the core that agree at one time agree at all times, and so do two that approach each other in the mean square long before the collision or long after it. So a solution that starts as the free packet `φ` is the packet of exact waves with the amplitudes `φ`, and no other | `IsFlight`, `eq_of_start`, `eq_of_tendsto_atBot`, `isFlight_packet`, `eq_packet`, `eq_packet_of_free` (`Scattering/OnlySolution`), `eq_zero_of_start` (`Scattering/RadialFlight`), `integral_inner_eq_zero` (`Scattering/NoFlow`) | proved for a bounded potential beyond a hard core, and for the packet with the whole `1/r⁶` tail; the solutions are continuous, vanish at the core and hold a bounded number of atoms over any stretch of time, with no condition on their energy; the next row gives every start a solution |
| **Every start of a collision has exactly one solution**: for every square-integrable wave function `φ` beyond the core, `iħ ∂Φ/∂t = (ħ²/2m_r)(-Δ + U)Φ` has one solution with `Φ(0) = φ`, and no other. The solutions form a unitary flow: they are linear in the start, no atoms are lost, and times add up. Every solution of the row above is part of this flow, and so is the colliding packet with any square-integrable amplitudes, Gaussians among them | `IsMeanFlight`, `existsUnique_meanFlight`, `LongTail.exists_flow` (`Scattering/MeanFlight`), `IsFlight.isMeanFlight`, `IsFlight.ae_eq_meanFlight`, `isMeanFlight_flight` (`Scattering/FlightsInFlow`), `EnergyOn.exists_motion` (`Scattering/OneMotion`), `exists_flow` (`Scattering/UnitaryFlow`), `EnergyOn.eq_resolvent` (`Scattering/EnergySpace`) | proved for every bounded potential that depends on the distance alone, with a hard core or without one, and for the packets with the whole `1/r⁶` tail. The solution is one in the mean square: it is continuous in time, the equation holds on average over smooth functions beyond the core, and its mean over any stretch of time is a limit of smooth functions that are zero near the core, together with their slopes. That it is continuous in space for a given start is not shown |
| **Every outgoing packet has exactly one incoming one**: for any momentum amplitudes `θ` after a collision, `φ_in(K) = θ(K) - (i\|K\|/2π) ∫ θ(\|K\|e) f*(\|K\|, e → K/\|K\|) dΩ(e)` are the amplitudes before it that end as `θ`, and no others do. A solution that ends as the free packet `θ` is the packet of exact waves that starts with `φ_in`. And a collision run backwards in time is again a collision, which starts with the reversed momenta of the atoms after the first one | `inMomenta`, `outMomenta_inMomenta`, `inMomenta_outMomenta`, `existsUnique_incoming`, `packet_ends_as`, `IsFlight.reversed`, `packet_reversed`, `IsFlight.eq_packet_of_end` (`Scattering/Backwards`) | proved for the same potentials, with the hard core, every partial wave and the whole `1/r⁶` tail, and for continuous `θ` that is zero except for wave numbers from some `k₁ > 0` to some `k₂`; for solutions, the conditions of the row on what the start of a collision fixes; other square-integrable `θ`, as the next row says |
| **Gaussian packets and every other square-integrable one**: the scattering operator, `φ_out(K) = φ(K) + (i\|K\|/2π) ∫ φ(\|K\|e) f(\|K\|, e → K/\|K\|) dΩ(e)`, is unitary on all square-integrable amplitudes. The colliding packet is the free packet `φ` long before the collision and the free packet `φ_out` long after it, holds the same number of atoms at every time and solves the equation of motion. A solution that starts as a free Gaussian packet is this colliding packet, and no other | `dense_packets` (`Scattering/SquareIntegrable`), `scatteringOperator`, `scatteringOperator_continuous`, `tendsto_flight_before`, `tendsto_flight_after`, `norm_flight`, `flight_equation` (`Scattering/AllPackets`), `IsFlight.ae_eq_flight_of_start`, `IsFlight.ae_eq_flight_of_end` (`Scattering/OnlyFlight`), `gaussian_after`, `IsFlight.eq_of_gaussian_start` (`Scattering/GaussianPacket`) | proved for the same potentials, with the hard core, every partial wave and the whole `1/r⁶` tail; the limits are in the mean square, the formula for `φ_out` holds for every continuous square-integrable `φ`, and the equation on average over smooth test functions; that the colliding packet is continuous in space is shown only for the packets of the rows above |
| **The Bell test on the atoms of a colliding packet**: for two selections `p + B` and `p' + B` of the relative momentum that hold some of the atoms, a mirror pulse at the time `t` and the last pulses at `2t`, `S` tends for `t → ∞` to its value for `φ_out`, for all laser phases, at best `2√2𝒱`. For every `δ > 0` a slow enough packet gives `S > 2√2 - δ` in any two different directions without beam, for all small enough selections and late enough times | `tendsto_collision_bellS`, `collision_chsh`, `collision_chsh_small`, `chsh_scatteredMomenta_ge`, `collision_chsh_near_max` (`Scattering/CollisionBell`), `tendsto_visibility_ball`, `visibility_total` (`Scattering/BranchLimits`) | proved with a hard core and the whole `1/r⁶` tail; one pair per trial, ideal pulses that act long after the collision; the total momentum is a separate factor of the wave; the last statement under the low-energy conditions of the `S → 2√2` row above, for a beam with `∫\|φ\|dΩ ≤ A\|∫φ dΩ\|` |
| **The Bell test on a colliding Gaussian packet**, or any continuous square-integrable `φ`, with the beam's own atoms in the two directions included: `S` tends for `t → ∞` to its value for `φ_out`. If the beam's amplitude in the two directions is at most `β < 1` times the one of the scattered atoms, `(k\|a\|/2π)\|∫ φ(ke) dΩ\|`, a slow enough pair gives `S > 2√2(1 - 2β²/(1 - β)²) - δ`. For `φ = e^{-s²\|K - kn₀\|²}` this is `β = 2(sk)² e^{-(sk)²\|n - n₀\|²}/(k\|a\|(1 - e^{-4(sk)²}))`, so a slow pair with a narrow enough spread of momenta gives `S > 2√2 - δ` in any two directions other than the beam's | `momenta_freeFlight`, `tendsto_momenta_flight`, `tendsto_flight_bellS`, `flight_chsh`, `flight_chsh_small`, `chsh_outMomenta_ge`, `flight_chsh_near_max`, `gaussian_chsh`, `gaussian_chsh_near_max` (`Scattering/GaussianBell`), `integral_exp_beam` (`Scattering/GaussianBeam`) | proved with a hard core and the whole `1/r⁶` tail; one pair per trial, ideal pulses that act long after the collision, small enough selections; the total momentum is a separate factor of the wave; the bounds with `β` under the low-energy conditions of the `S → 2√2` row above, and `∫\|φ\|dΩ ≤ A\|∫φ dΩ\|`, which a Gaussian centred on the collision meets with `A = 1` |
| **The Bell test on two Gaussian atoms** of any masses and widths, `e^{-s₁²\|p₁ - q₁\|²} e^{-s₂²\|p₂ - q₂\|²}`, whose total and relative momentum are correlated unless `s₁²m₁ = s₂²m₂`: `S` settles after the collision for any correlation, and at low energy the correlation costs nothing in the scattered atoms. It only widens the beam: `β` of the row above gets `s² = s₁² + s₂²`, and `σ` with `1/σ² = μ₂²/s₁² + μ₁²/s₂²` and `μᵢ = mᵢ/(m₁ + m₂)` in place of `s` in `e^{-(σk)²\|n - n₀\|²}`. Slow pairs with narrow enough spreads of momenta give `S > 2√2 - δ` in any two directions other than the beam's | `labelCorr_splitter`, `tendsto_pairCHSH` (`Scattering/PairMomentum`), `pair_chsh_small`, `pair_chsh_near_max` (`Scattering/PairBell`), `relativeWidthSq_eq_iff`, `isPairWave_twoAtoms` (`Scattering/TwoGaussians`), `two_gaussian_chsh`, `two_gaussian_chsh_near_max` (`Scattering/TwoGaussianBell`) | proved with a hard core and the whole `1/r⁶` tail, under the low-energy conditions of the row above; one pair per trial, small enough selections, both atoms centred on the collision; ideal pulses that act long after the collision, the same for every total momentum |
| **The same with real Bragg pulses**: a square mirror pulse and a square splitting pulse for each atom, with the Doppler shifts of the total and the relative momentum. The motion of the centre of mass detunes the two atoms by opposite amounts `±ħq·(P - P₀)/(m₁ + m₂)`, whatever their masses. So with the same Rabi frequency `Ω` for both splitting pulses the first two orders of the shift drop out, and `S` goes down by at most `((1 + β)/(1 - β))² (18X(1/Ω₁'² + 1/Ω₂'²) + 44X²/Ω⁴)`. Here `Ω₁'`, `Ω₂'` belong to the mirror pulses, and `X = (ħ\|q\|/(m₁ + m₂))² (1/(4a) + 4k²(s₁²μ₁ - s₂²μ₂)²/a²)` with `a = s₁²μ₁² + s₂²μ₂²` bounds the mean square of the shift. Strong enough pulses give `S > 2√2 - δ` | `norm_rotZ_sub_le`, `one_sub_re_mul_le`, `mirror_miss_le` (`Scattering/DetunedPulses`), `chsh_point_ge`, `label_chsh_ge` (`Scattering/PulsedPair`), `doppler₁_eq`, `doppler₂_eq`, `pulsed_pair_chsh` (`Scattering/PulsedCollision`), `integral_moment_scattered` (`Scattering/TotalMoments`), `pulsed_two_gaussian_chsh`, `pulsed_two_gaussian_chsh_near_max` (`Scattering/PulsedGaussianBell`) | proved for slow pairs, under the conditions of the row above but for the ideal pulses; lasers on resonance for the mean total momentum `P₀`, equal times of flight before and after the mirror pulse, small enough selections; each laser couples a momentum of an atom to one other only, and pairs with just one atom in the selected momenta are left out; the numbers `18` and `44` are not the best |
| **The same with every pair that the detectors see**: also those with one atom at `p` and the other at `-p'`, for total momenta in a window `\|P - P₀\| < w`. Such a crossed pair has the relative momentum `c = μ₂p + μ₁p'`, or `μ₂p' + μ₁p`, with `\|c\|² = k² - μ₁μ₂\|p' - p\|²`, so too little energy: after the collision its number is at most `N(e^{-σ²\|c - kn₀\|²} + A e^{-σ²(k - \|c\|)²}/(2σ²k))²` for `\|f\| ≤ A`. Without an error of the pulses the crossed pairs don't interfere with the Bell pairs, they only dilute them. If their amplitude is at most `γ` times the one of the scattered atoms, then for any `τ > 0` `S > 2√2(1 - 2β²/(1 - β)²) - (1 + τ)((1 + β)/(1 - β))²(18X(1/Ω₁'² + 1/Ω₂'²) + 44X²/Ω⁴) - (9 + 20/τ)(γ/(1 - β))² - δ`, where `X = (ħ\|q\|w/(m₁ + m₂))²` is now the square of the largest Doppler shift in the window. Narrow beams and strong pulses give `S > 2√2 - δ` for a window of any radius | `corr_fourPair`, `abs_corr_four_sub_le`, `four_point_ge` (`Scattering/CrossedPairs`), `norm_crossPoint_sq`, `eventually_window_chsh`, `window_pair_chsh` (`Scattering/CrossedCollision`), `integral_out_le`, `integral_window_ge` (`Scattering/CrossedShare`), `window_two_gaussian_chsh_common`, `window_two_gaussian_chsh_near_max` (`Scattering/CrossedGaussianBell`) | proved for slow pairs, under the conditions of the row above without the last one: only an atom outside all the selected momenta gives no click, and its pair is not counted; `β`, `γ` and the window are given by explicit conditions on the widths; the numbers `9` and `20` are not the best |
| **The same with unequal times of flight before and after the mirror pulse**: the splitting pulses come `T₁` and `T₂` too late. The two paths of a pair then get the phase `(T₁ - T₂) ħq·(P - P₀)/(m₁ + m₂)`, beside a constant that the laser phases take up and a part that vanishes for small selections. So a common delay `T₁ = T₂` of any length costs nothing, and the bound of the row above holds as it stands. A difference costs the second order: for any `σ > 0` the first term becomes `2√2(1 - (1 + σ) 2β²/(1 - β)²)`, and `(3/2)(1 + 1/σ)((1 + β)/(1 - β))² (T₁ - T₂)² X` goes off | `flightTurn_eq`, `energyPhase_delay`, `turn_ge`, `pulses_point_delay` (`Scattering/PulsedCollision`), `four_point_ge` (`Scattering/CrossedPairs`), `eventually_window_chsh` (`Scattering/CrossedCollision`), `window_two_gaussian_chsh`, `window_two_gaussian_chsh_common`, `window_two_gaussian_chsh_near_max` (`Scattering/CrossedGaussianBell`) | proved under the conditions of the row above, which holds for equal times or a common delay; `T₁` and `T₂` are fixed while the time `t` of the mirror pulses grows, and the selections are small enough for the delays at hand; the number `3/2` is not the best |
| **The same when the two atoms miss each other**: the packets start about any two places `x₁`, `x₂` (those of the free packets at `t = 0`), so the atoms pass at a distance or come at different times. How many atoms have each momentum stays the same, and so do the two equal amplitudes of the Bell pairs. The relative wave only gets the phase `e^{-iK·(x₁ - x₂)}`, which makes the scattered atoms rarer: for `\|P - P₀\| < w` their amplitude keeps at least the part `1 - ν` if `\|x₁ - x₂\|² ≤ 2ν(s₁² + s₂²)(1 - w/k)`. So the bounds of the two rows above hold as they stand, once the share `β` of the beam and the share `γ` of the crossed pairs are taken of an amplitude smaller by `1 - ν`. A common shift of both atoms changes nothing. At any fixed distance narrow enough beams give `S > 2√2 - δ` | `integral_beam_spread`, `norm_integral_beam_ge`, `norm_twoAtomsAt`, `norm_integral_twoAtomsAt_ge`, `twoAtomsAt_window` (`Scattering/MissedCollision`), `window_two_gaussian_chsh`, `window_two_gaussian_chsh_common`, `window_two_gaussian_chsh_near_max` (`Scattering/CrossedGaussianBell`) | proved under the conditions of the rows above, for `ν < 1`, so for atoms that pass within about `√2` times their joint width `(s₁² + s₂²)^{1/2}`, and for a window narrower than `k` unless `x₁ = x₂`; the number `2` is not the best |
| **The same from whole trials, with several pairs in each and detectors that miss atoms**: a trial holds a random number `n` of independent pairs, each atom is registered with a probability `e₁` or `e₂`, and `S` comes from the mean numbers of coincidences, whatever pairs the two atoms belong to. The mean number is `⟨n⟩` times the chance of a true coincidence plus `⟨n(n - 1)⟩` times the one of an accidental one, `⟨n(n - 1)⟩ = m⟨n⟩` for a Poisson distribution with the mean `m`. The pulses change neither total. With `r` accidental coincidences for each true one, `S ≥ (S₁ - 4r)/(1 + r)`, where `S₁` is the value of the rows above, and `e₁`, `e₂` drop out. For given selections few enough pairs in each trial give `S > 2√2 - δ` for two Gaussian atoms | `lintegral_coincidences`, `meanCount_eq`, `means_poisson`, `accidental_bellS` (`Scattering/SeveralPairs`), `lintegral_afterPulses`, `law_outcome`, `accidentalShare_pairAfter`, `exists_joint_version` (`Scattering/PulsedLaw`), `trialCHSH`, `trialCHSH_ge` (`Scattering/TrialBell`), `exists_isWaveOfPair`, `eventually_trial`, `trial_two_gaussian_near_max` (`Scattering/SeveralPairsBell`) | proved under the conditions of the rows above without the one pair per trial; the pairs are independent and in the same state, and a detector misses atoms of all momenta alike; coincidences only, so a missed atom is assumed to be like the others; the radius `w` of the window is at most half of `\|p' - p\|`; the number `4` holds for any accidental coincidences, equal numbers in the four outcomes would give `S₁/(1 + r)`; how few pairs are few enough depends on the size of the selections |

</details>

### Measurement

Following a fluctuating quantity, such as the amplitude of a density wave, through noisy pictures, and
feedback that uses what the pictures show (`Measurement/`).

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **Kalman filter**: for `xₘ₊₁ = aₘxₘ + ξₘ` seen as `yₘ = xₘ + wₘ`, the filter's estimate is the best of all linear combinations of the pictures so far; any other one has a mean square error larger by exactly its mean square distance from the estimate | `Record.estimate_optimal`, `Record.estimate_le` (`KalmanFilter`) | proved for any noise that is uncorrelated with the quantity and with the earlier pictures; that nothing nonlinear does better, true for Gaussian noise, is not proved |
| The filter's own numbers are the true mean square errors, before and after each picture | `Record.norm_sub_prediction`, `Record.norm_sub_estimate` (same file) | proved; hypothesis: the coefficients and noise variances are known |
| With constant coefficients, `\|a\| < 1` and `Q > 0`, the error settles to the positive root of `M² + ((1 - a²)R - Q)M - QR = 0`, at least as fast as `a²ᵐ` from any start | `settled_iff`, `Record.abs_errorBefore_sub_settled` (same file) | proved |
| **Feedback cooling of one mode**: a loop that damps at the rate `Γ` with a detector of white noise `S_ζ` leaves `⟨x²⟩ = ΓS_ζ + S_F/(4Γω₀²M²)`, from the integrals `∫ω²dω/((ω²-ω₀²)²+4Γ²ω²) = π/(2Γ)` and `∫dω/((ω²-ω₀²)²+4Γ²ω²) = π/(2Γω₀²)`; no gain takes `Mω₀²⟨x²⟩` below `ω₀√(S_ζS_F)`, so with `S_ζS_F ≥ ħ²/4` not below `ħω₀/2` | `integral_sq_mul_response`, `integral_response`, `variance_eq`, `two_mul_sqrt_le_energy`, `ground_state_le`, `energy_at_best_gain` (`ColdDamping`) | proved for every damping; the mean square is defined as the integral over the spectrum, the loop has no delay |
| **Damping that comes too late**: `a'(t) = -Γa(t - τ)` has only decaying exponential solutions exactly when `Γτ < π/2` (Hayes 1950) | `isMode_iff`, `re_neg`, `exists_growing`, `stable_iff` (`DelayedDamping`) | proved for the exponential solutions |

</details>

### Time of flight

How a cloud expands and falls once its trap is switched off (`TimeOfFlight/`).

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **Free fall and free flight of a wave** in any dimension: `Ψ` with the spectrum `𝓕 ψ₀` solves `iħ∂ₜΨ = -(ħ²/2m)ΔΨ - m⟨g,x⟩Ψ` and starts from `ψ₀`; gravity moves the density by `½gt²` and changes nothing else; without gravity it is, for `t > 0`, the Fresnel integral | `wave_solves`, `wave_fourier_zero`, `norm_wave_gravity`, `wave_eq_fresnel` (`FreeWave`) | proved; no interactions; `ψ₀` and its spectrum integrable, `ψ₀` continuous for the value at the start, and `\|w\|²𝓕ψ₀` too for the wave equation |
| **A long flight shows the momentum distribution**: with `L = ht/m`, `Lᵈ\|Ψ(½gt² + Lw, t)\|² = \|𝓕(e^{iπ\|y\|²/L}ψ₀)(w)\|²` exactly, so the picture summed over all positions is off by at most `(m/ħt)·(∫\|ψ₀\|²)^{1/2}(∫\|y\|⁴\|ψ₀\|²)^{1/2}`, and tends to it with no moment condition | `norm_sq_wave_eq`, `far_field_error`, `far_field_error_gas`, `tendsto_far_field` (`FarField`) | proved; no interactions |
| Plancherel's theorem for the Fourier integral of a function in `L¹ ∩ L²` | `fourier_toLp_ae`, `integral_norm_sq_fourier` (`FarField`) | proved |
| **Ideal gas released from a harmonic trap**: every level, and so a gas with any occupation of the levels, keeps its shape exactly, stretched by `√(1 + ωᵢ²t²)`. With the Bose occupation this holds at every temperature, condensate included | `scaled_solves`, `released_solves`, `norm_sq_released`, `gasDensity_eq`, `width_released`, `boseGas_released` (`TrapRelease`) | proved; no interactions, **no semiclassical approximation** |
| Classical atoms: `Var x(t) = Var x + 2t Cov(x,v) + t² Var v`; averages over `x(t)/t` give the velocity distribution up to `K·E\|x\|/t`; any distribution `F(E)` in a trap only changes its scale; a thermal cloud is Gaussian with `σᵢ² = (k_BT/m)(1/ωᵢ² + t²)` and ends up round | `variance_flight`, `velocity_error`, `cloudDensity_eq`, `thermal_density`, `tendsto_thermal_ratio` (`Ballistic`) | proved; no collisions |
| **Released condensate**: `n_TF(x/b)/(b₁b₂b₃)` with the velocity `(ḃᵢ/bᵢ)xᵢ` obeys the equations of an ideal fluid when `b̈ᵢ = ωᵢ²/(bᵢb₁b₂b₃)`, and `√n e^{iS}` satisfies the Gross-Pitaevskii equation up to **exactly** the quantum pressure | `continuity`, `euler`, `gross_pitaevskii_residual` (`CondensateExpansion`) | proved inside the cloud; hypothesis: the Gross-Pitaevskii equation is the starting point. The rows on the quantum pressure below bound what dropping it does |
| These scaling equations have one solution, for all times and in any dimension, with `∑(ḃᵢ/ωᵢ)² = 2(1 - 1/∏bⱼ)`; the interaction energy `(2/7)μN` ends up as motion | `exists_isScaling`, `IsScaling.unique`, `IsScaling.sum_sq_eq`, `IsScaling.exists_velocity` (`ScalingEquations`), `kinetic_energy`, `tendsto_kinetic_energy` (`CondensateExpansion`) | proved; same hypotheses for the energies |
| **The aspect ratio inverts**: for any two axes with different frequencies, however close, the cloud is shorter along the tight axis until one time `t₁` and longer ever after, with a final ratio above one | `IsScaling.inversion`, `IsScaling.limit_ratio` (`ScalingEquations`), `condensate_inversion`, `condensate_final_ratio` (`CondensateExpansion`) | proved from the scaling equations, with no expansion in the aspect ratio |
| **Quantum pressure, density**: with `n` the density of the scaling solution and `η` the Gross-Pitaevskii energy above the Thomas-Fermi energy `𝓔_TF` at the release, `½g∫(\|ψ\|² - n)² ≤ η/G²` at every later time, `G = 1 + (ω_min/ω_max)²(b - 1)` for the `b` of the tightest axis; any wave with the same number of atoms may be released | `density_error_released` (`QuantumPressure`) | proved; hypothesis: the solution `ψ` exists, is smooth and falls off faster than `\|x\|⁻³`, together with its derivatives. Relative to `½g∫n²`, which falls as the cloud spreads, the bound gets weaker with time |
| **Quantum pressure, size**: for a condensate released from its ground state, the mean square along each axis is that of the scaling solution up to the fraction `(2 + √5 L)²(𝓔/𝓔_TF - 1)`, with `L ≤ √6·√(b - 1)` in any trap and `L ≤ √6(π/2)ω_max/ω_min` **at all times** | `meanSquare_released`, `meanSquare_released_early`, `meanSquare_released_uniform` (`QuantumPressure`) | proved; hypotheses: the ground state and the solution `ψ` exist, smooth and falling off as above. The numbers are not optimal |
| **Quantum pressure, aspect ratio**: the ratio of the mean squares follows the scaling solution at all times up to a factor that tends to one as `Na/a_ho → ∞` in a fixed trap, uniformly in time, so for large `Na/a_ho` the true aspect ratio inverts as well | `aspectRatio_released`, `tendsto_meanSquare`, `aspectRatio_inverts` (`QuantumPressure`) | proved; same hypotheses; that it crosses one only once is proved for the scaling solution, not for `ψ` |
| Without a trap `Ẇᵢ = 2Sᵢ` and `mṠᵢ = 2Tᵢ + I` for the mean square `Wᵢ`, the outward current `Sᵢ`, the kinetic energy `Tᵢ` along an axis and the interaction energy `I`; in the trap the ground state has `2Tᵢ + I = mωᵢ²Wᵢ` and `Sᵢ = 0` | `hasDerivAt_meanSquare`, `hasDerivAt_outflow` (`Virial`), `axis_virial`, `axis_rest` (`Condensate/AxisVirial`) | proved; same hypotheses |

</details>

### Simulation methods

What the textbook methods for simulating a Bose gas keep exactly, and how large their errors are
(`Simulation/`, `BoseGas/Clusters`). The methods are mathematical objects here. That a given program
implements them is never part of a statement, and arithmetic is exact.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **Collisions by trials**: a proposal of density `q`, kept with probability `a` and carried out with `min(1, hr/(qa))`, gives events at exactly the rate `r`, whatever `q` and `a` are, until `hr` exceeds `qa`; beyond that the excess is lost, and `M` trials never give more than `M` expected events | `keep_mul_min`, `sum_marks`, `sum_marks_lost`, `trials_ge` (`JumpStep`) | proved |
| **Equilibrium under any step length**: if the rates satisfy detailed balance, a trial keeps the equilibrium exactly for every step for which its probabilities stay below one, and so do trials in any order | `isReversible_jumpStep`, `invariant_jumpStep`, `isReversible_withDensity`, `invariant_foldr` (`JumpStep`) | proved for any measurable state space |
| A step chosen by looking at the state is safe if the steps satisfy detailed balance and the choice does not change in the step, and **can destroy the equilibrium** otherwise, even if every single step keeps it | `invariant_piecewise`, `not_invariant_piecewise` (`JumpStep`) | proved, the second by an example with two states |
| **Pair collisions of numbered atoms** that arrive in a cell with `n` others with a factor `r(n)`: detailed balance with an explicit weight for **every** `r`, if collisions conserve energy and the rate for empty cells is the same both ways; for `r = 1 + n` the cells have the ideal Bose weights, for `r = 1` those of independent atoms | `weight_mul_pairRate`, `weight_mul_pairRate_boltzmann`, `sum_weight_bose`, `sum_weight_classical` (`PairCollisions`) | proved for a fixed number of atoms and discrete cells; the limit of small cells is not treated |
| **Bose occupation as independent clusters**: a Poisson number with mean `qˡ/l` of clusters of `l` atoms, `q = e^{-(E-μ)/k_BT}`; an atom has on average `n̄` partners in its cluster, and there are `log(1 + n̄)` clusters | `hasProd_clusters`, `hasSum_occupation`, `hasSum_cluster_partners`, `hasSum_cluster_number` (`BoseGas/Clusters`) | proved with generating functions |
| **Damping and noise with a finite step** `s`: the equilibrium variance is `1/(1 - s/2)` for Euler's step and `1/(1 + s²/(4 - 2s))` for Heun's, both for `s < 2`, and exactly `1` for the implicit midpoint and the exact step at every `s` | `euler_variance`, `heun_variance`, `heun_error`, `midpoint_variance`, `exact_variance`, `tendsto_variance` (`LinearDamping`) | proved for one linear amplitude |
| **Symmetric splitting** `e^{hA/2}e^{hB}e^{hA/2}`: after `n` steps over the time `T` it is off by at most `T³/n² · (‖[A,[A,B]]‖/24 + ‖[B,[B,A]]‖/12)`; the simple splitting is of first order, but it is the symmetric one seen half a step earlier, so its error does not build up faster | `norm_strang_pow_sub_le_comm` (`SplitStepUnitary`), `norm_strang_pow_sub_le`, `norm_lie_sub_le`, `lie_pow_eq` (`SplitStep`) | proved for bounded `A` and `B` (finitely many modes) that keep the norm and do not depend on time; for a field equation this means at fixed density |
| **Rates frozen during a step**: `n` steps of single trials approach the continuous process with an error proportional to the step, and a Poisson number of trials gives it exactly | `norm_trials_sub_exp_le`, `hasSum_poisson_trials`, `norm_trials_apply_sub_le` (`SplitStep`) | proved for bounded rates |
| The classical Runge-Kutta step of fourth order loses the fraction `z⁶/72 - z⁸/576` of the atoms `\|c\|²` in an oscillating amplitude `c`, `z` the phase per step, `0 < z² < 8` | `rk4_stages`, `normSq_rk4`, `rk4_normSq_lt` (`SplitStep`) | proved |
| **Projected Gross-Pitaevskii equation** on finitely many modes, with the interaction summed over nodes: it conserves the number of atoms and its own energy for every cutoff and **every grid, however coarse**; with modes of degree below `m`, `2m` Gauss nodes per axis make the interaction exact, `3m` three-body terms | `number_conserved`, `energy_conserved`, `gauss_exact_four`, `gauss_exact_six` (`ProjectedField`) | proved in continuous time; that the Gauss nodes exist is a hypothesis |
| Flight in a trap, kicks, a mirror and a common rescaling of velocities: what each keeps exactly at any step length | `flight_energy`, `step_reverse`, `reflect_norm`, `rescale_energy`, `rescale_momentum` (`ParticleMoves`) | proved |
| **Runs that are enough for a mean**: `v/(δε²)` independent runs for an error `ε` with probability `1 - δ`; if one run costs at most `KN^a` and scatters by `v ≤ c/N`, the total cost grows at most like `N^{a-1}`, plus one run | `prob_mean_ge`, `runs_enough`, `total_cost_le` (`Sampling`) | proved; `v ≤ c/N` is a hypothesis |

</details>

### Atoms exchanged with a classical field

A classical field describes the strongly filled modes of a Bose gas. When one atom joins or leaves a
mode, its content `X = |c|²` jumps to `Y = X ± 1`, and the phase of `c` turns by `±θ`, either way with
equal chance (`ClassicalField/`).

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| The event changes the number of atoms by **exactly one**, whatever the angle, and leaves everything orthogonal to the mode alone; the reverse event with the opposite turn restores the field exactly, unless the event empties the mode | `norm_sq_gain`, `norm_sq_loss`, `exchange_sub_inner_smul`, `exchange_reverse` (`AtomExchange`) | proved |
| **The angle**: with `sin θ = 1/(X + Y)` the average of `c` changes by the fraction `(Y - X)/(X + Y)`, and no other turn in `[0, π/2]` does this, unless the event empties the mode | `sin_exchangeAngle_gain`, `sin_exchangeAngle_loss`, `meanChange_exchangeAngle`, `meanChange_eq_iff` (`AtomExchange`) | proved |
| **Linear gain and loss**: gains at the rate `G(X + 1/2)` and losses at `L(X - 1/2)` then change the average of `c` at the rate `(G - L)/2`, exactly, at every `X ≥ 1`; for `X > 1` only this angle does so for all `G` and `L` | `meanDrift_exchangeAngle`, `meanDrift_eq_iff`, `average_exchange_drift` (`AtomExchange`) | proved; hypotheses: such jumps, with these rates and constant `G`, `L`, describe the transfer of atoms. The averages are finite sums, the random process is not constructed |
| **Below one atom** no loss is possible. An angle that is right for the loss from `X + 1` to `X`, and the same for its reverse, makes the gain act at `G/2`, not `(G - L)/2`; an angle that depends on `L/G` can repair this for the gain alone | `gain_of_reversible`, `gain_of_reversible_ne`, `exists_gain_angle` (`AtomExchange`) | proved; same hypotheses; the repair needs `L ≤ 2G(X + 1)` |
| With this angle the average of `c²` still misses the rate `G - L` by terms of order `1/X²` | `gain_sq_exchangeAngle`, `loss_sq_exchangeAngle` (`AtomExchange`) | proved |
| The weight `(G/L)^X` balances each gain with the loss that undoes it, and the angle plays no part | `exchange_balance` (`AtomExchange`) | proved; not that this weight is the only stationary one or is reached |

</details>

### The classical field at a finite temperature

Below an energy cutoff the field is `ψ = ∑ᵢ cᵢφᵢ` with finitely many modes and the energy
`K = ∑ᵢ (εᵢ - μ)|cᵢ|² + (g/2)∫|ψ|⁴`, which contains the chemical potential. With damping and noise it obeys
`dcᵢ = -(i/ħ + Gᵢ) ∂K/∂cᵢ* dt + dηᵢ`, `⟨|dηᵢ|²⟩ = 2Gᵢ kT dt`, the stochastic projected Gross-Pitaevskii
equation. This section proves that it settles to the thermal state `e^{-K/kT}/Z` (`ClassicalField/`).

**The Fokker-Planck equation for the probability density is the starting point.** Mathlib has no
stochastic integral yet, so the step from the noisy equation to it is not proved. A *solution* below is
twice differentiable, and its ratio to the thermal state grows at most like a power of the amplitudes.
That such a solution exists for a given start is a hypothesis, except in the rows that give one.
That a classical field describes the gas at all is a hypothesis throughout.

<details>
<summary><b>Show the results</b></summary>

| Result | Lean | Status |
|---|---|---|
| **The equation without damping and noise** has exactly one solution for all times from every field, conserves `K` and the number of atoms, and keeps volumes in the space of amplitudes (Liouville) | `Modes.exists_projected_flow` (`ThermalFlow`), `exists_flow` (`Flow`), `Modes.energy_conserved`, `Modes.number_conserved` (`ThermalField`) | proved for either sign of `g`; finitely many modes with finite `∫\|φᵢ\|⁴`, in space or on the nodes of a grid on which they are orthonormal |
| **The thermal state exists**: `Z` is finite for `g > 0` at every `μ`, and for `g = 0` when `μ` lies below every level. The motion of the row above keeps it exactly | `Modes.confined` (`ThermalField`), `Modes.isProbabilityMeasure_gibbs`, `Modes.measurePreserving_gibbs` (`ThermalFlow`) | proved |
| **Noise must match damping**: if each friction is `1/kT` times the noise strength, the thermal state is stationary; if every friction is at least that large, or every one at most, it is stationary only then, for all directions in which the energy changes. One set of strengths fits one temperature | `fokkerPlanck_gibbs`, `current_gibbs_iff`, `fokkerPlanck_gibbs_iff`, `temperature_unique` (`FokkerPlanck`), `growth_stationary` (`ModeSpace`) | proved for any energy that grows at least like `\|c\|²`; without the condition on the signs, the converse holds for the current along each direction |
| **The free energy never rises**: `d/dt ∫p log(p/p_Gibbs) = -∑ₖ Dₖ ∫ (∂ₖh)²/h p_Gibbs ≤ 0` with `h = p/p_Gibbs`, and with noise in every mode it stands still only in the thermal state; it is `(⟨K⟩ - TS)/kT` up to a constant | `hasDerivAt_entropy`, `entropy_antitone`, `eq_one_of_entropy_stationary`, `freeEnergy_eq` (`FreeEnergy`) | proved for solutions with `p > 0` whose `log h` also grows at most like a power |
| Without an equation: any random step that keeps the thermal state cannot raise the free energy, so this holds for a program with finite steps too, for the state that its steps keep | `klDiv_kernel_le`, `klDiv_run_antitone` (`FreeEnergy`) | proved, from Mathlib's data-processing inequality |
| **The interacting field reaches the thermal state exponentially fast**: with damping and noise in every mode there is one rate `λ > 0` for all starts, and every average obeys `\|⟨A⟩ₜ - ⟨A⟩\| ≤ e^{-λ(t-s)} (⟨A²⟩⟨(hₛ - 1)²⟩)^{1/2}` | `Modes.thermal_gap` (`ThermalField`), `Modes.average_approaches` (`IdealModes`), `exists_gap`, `chiSq_decay` (`Gap`) | proved for every solution, for `g > 0` at any `μ`. **The proof shows that a rate exists, not a useful number**, and it may depend on the cutoff |
| **Without interactions, solved**: a Gaussian with centre `e^{-(Gᵢ + i/ħ)Δᵢt}mᵢ` and mean square width `nᵢ + (sᵢ - nᵢ)e^{-2GᵢΔᵢt}`, where `Δᵢ = εᵢ - μ` and `nᵢ = kT/Δᵢ`, solves the equation from any centres `mᵢ` and widths `sᵢ ≥ 0`, a known field included, and tends to the thermal state | `gaussian_fokkerPlanck`, `integral_gaussian`, `tendsto_gaussian` (`IdealModes`) | proved for `μ` below every level and damping in every mode |
| For every solution without interactions `⟨\|cᵢ\|²⟩` approaches `kT/(εᵢ - μ)` exactly like `e^{-2Gᵢ(εᵢ - μ)t}`: the levels closest to `μ` are the slowest | `Modes.ideal_approach`, `Modes.ideal_solution` (`IdealModes`) | proved; the second gives a solution that starts away from equilibrium |
| Energy per mode in the thermal state: `⟨Re(cᵢ* ∂K/∂cᵢ*)⟩ = kT` for each mode, `⟨∑ᵢ(εᵢ - μ)\|cᵢ\|² + g∫\|ψ\|⁴⟩ = MkT` for `M` modes; without interactions `⟨\|cᵢ\|²⟩ = kT/(εᵢ - μ)` and `⟨\|cᵢ\|⁴⟩` is twice its square | `equipartition` (`ModeSpace`), `Modes.virial`, `Modes.mean_normSq_ideal`, `Modes.mean_normSq_sq_ideal` (`ThermalField`) | proved; the first two are tests of a simulation with interactions |
| **Noise that only turns phases** (energy damping, with Hermitian matrices) keeps the thermal state, but the average of any function of the number of atoms never changes. So alone it does not bring the field to the thermal state at `μ` | `scattering_stationary`, `scattering_number` (`ThermalFlow`), `average_const` (`Averages`) | proved for every solution |
| **Which modes may be classical**: with `x = (ε - μ)/kT` the classical `1/x` is above the Bose value `n = 1/(eˣ - 1)` by less than `1/2` atom, so the relative error is below `1/(2n)`; `M` modes hold less than `M/2` atoms too many | `classical_sub_bose`, `classical_rel_error`, `classical_rel_error_lt`, `sum_classical_sub_bose` (`ClassicalLimit`) | proved without interactions, each mode in equilibrium |
| Read as `n + 1/2`, the classical value is too small by at most `x/12`; the variance `n²` misses the fraction `1/(1 + n)` of `n² + n`; without a cutoff the total is infinite when the levels rise at most linearly | `inv_le_bose_add_half`, `bose_add_half_le`, `variance_rel_error`, `not_summable_classical` (`ClassicalLimit`) | proved; same conditions |

</details>

## Related libraries

These libraries share one Physlib commit and one version of Lean and Mathlib, so they can be used together:

- [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics): general quantum
  mechanics, from square wells and spin to Bragg pulses and Bell tests. This library uses it.
- [physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics): mode overlap, two-photon
  interference, squeezed light and frequency combs.
- [physlib_Relativity](https://github.com/TonyXTYan/physlib_Relativity): special relativity and light and
  orbits around a Schwarzschild black hole.

An overview of all four is at [tonyxtyan.github.io/lean](https://tonyxtyan.github.io/lean/).

## Building

```
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```

After a change to a statement or a docstring, run `lake env lean --run scripts/AgentDocs.lean` and commit
`docs/`: the build fails if it is out of date. The website is made again when `main` changes.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
