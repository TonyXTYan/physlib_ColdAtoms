# Photon records from moving atoms · 29 December 2026

## Start here

[Download the combined Lean project and replay](https://github.com/TonyXTYan/physlib_ColdAtoms/raw/f02cff10079a36be3c2cc196c1d6c9a70ded083d/laser-cooling/photon-records/physlib-photon-records.zip). This extends the [three-of-60 experiment](../2026-12-27-quiet-windows/handoff.md) with Zeeman branching, moving shelving, detector recovery and a decision using ordered pairs. The mathematical project keeps the namespace `PhyslibQuietWindows`. No user interface changes.

The ZIP SHA-256 is `a04b17644a6626663f69cbce812a33f539278cd56add6d5cef80790976d933d1`. The [archive, data and checksums](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/f02cff10079a36be3c2cc196c1d6c9a70ded083d/laser-cooling/photon-records) live on the independent `assets-only` history. Keep that branch separate. Future snapshots should get fresh commits and links.

## Recommended review and merge order

Leave merges to Tony, after green checks. The new branches sit above the [backend cleanup](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/127). Land the relevant cleanup PRs first, following their handoff. Retarget each research PR to main and check its diff after its base lands.

| Order | Research branch | Cleanup base | Tested proof revision |
|---|---|---|---|
| 1 | [QuantumMechanics #42](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/42) | [#41](https://github.com/TonyXTYan/physlib_QuantumMechanics/pull/41) | `b06594e89acadab544fdb3d1aad34d705a96649a` |
| 2 | [QuantumOptics #23](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/23) | [#22](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/22) | `d646ce60fcd3853076ffd955263f5db2c4b0e28f` |
| 3 | [ColdAtoms shelving recoil](https://github.com/TonyXTYan/physlib_ColdAtoms/tree/formalise/shelving-recoil) | [#126](https://github.com/TonyXTYan/physlib_ColdAtoms/pull/126) | `3981c05c8a981d86a8ce233a2e70c10a07ef5584` |

QuantumOptics and ColdAtoms can be reviewed in parallel. Both pin #42 and neither imports the other. Their combination lives in the ZIP. The ColdAtoms revision precedes the README link and this note. Preserve pinned ancestors where possible. If a revision is rewritten, refresh affected Lake requirements and manifests, rebuild and regenerate the library references, then rerun the consumer before publishing a replacement snapshot.

## What is established

* For opposite-parity J = 1/2 doublets with pure σ⁺ drive, an empty spectator and independent Markovian decay, the active block follows the shelving model. Isotropic rates give branching 1/3. The one per cent test uses selective reservoir weights 297/200 and 3/100, plus externally specified return rate 1/100. The two stationary sources have mean 2.7 per gate before dead time.
* The shelving model transports a positive internal state over finite classical momentum labels. Missed bright emissions, shelving and return all move the atom, including during the gap. Arbitrary stochastic transitions preserve the dark survival floor above 0.10261. The consumer normalises the full pair law and uses the unbounded two-level reference at recoil up to 1/4500. Moving means need not agree.
* The polarised example assigns σ recoil to bright and effective return and π to leakage. Conditional patterns and the return kick are modelling inputs. The 152-step comparison with continuous angles requires a uniform cubic remainder, common non-expansive update and separate endpoint tail bounds. The numerical agreement of finer quadratures is a diagnostic.
* A non-paralysable counter starts live and recovers across a gap with no triggers. The first candidate always registers. The two-empty probability survives any dead time, all occupancy probabilities survive if the gap covers recovery, and the full law returns at zero dead time. The remaining count probabilities require a time-tag law.
* Independently reset both the atom and detector between identical preparations. Under the two silence bounds 0.0134 and 0.1026, **59 pairs suffice**. Flag shelving for at least three empty pairs, or exactly two at positions 1 and j with 2 ≤ j ≤ 56. Fix the rule in advance and preserve acquisition order. False alarm and miss are at most 4.949748% and 4.947700%. The earlier three-of-60 threshold retains its 4.683% caps.
* No deterministic decision on 58 or fewer full ordered pairs can guarantee both 5% caps over this whole class. The proof uses admissible binary endpoint distributions. It does not bound a particular calibrated source. A 59-pair rule can safely reverse decisions where the other law has at least 2,000 times the likelihood. The separate 22-pair score demonstration uses the whole rounded stationary table at dead time five and gives 3.265942% false alarm and 4.909464% miss.

## Reproduce

Extract the ZIP, enter `physlib-photon-records`, then run the following commands. The README also gives the numerical environment and pinned QMKit checkout.

```sh
python3 verify.py --exact-only
lake exe cache get
python3 verify.py
```

For the 59-pair test use `python3 records.py pairs.csv` with columns `first,second`. For the original 60-pair threshold use `python3 classify.py pairs60.csv`. Start with `PhyslibQuietWindows.lean` and the modules `Joint`, `Response`, `ShelvingLaw`, `Ordered`, `Likelihood` and `Lower`.

Local verification compiled the consumer in dependency order with Lean 4.36.0 and existing dependency builds. All 16 Lake checkouts matched the generated manifest. The joint audit reported

```text
PhyslibQuantumMechanics checked 2791 declarations; standard axioms only: true
PhyslibQuantumOptics checked 1271 declarations; standard axioms only: true
PhyslibColdAtoms checked 11886 declarations; standard axioms only: true
PhyslibQuietWindows checked 405 declarations; standard axioms only: true
```

The extracted archive passed the exact checks and reproduced eight tables and two figures using QMKit `f33b0c1b81ca7e1accac5d2112fbfa56886a59ac`. The six-library compatibility tests passed, including 43 imported and five local theorems. The existing Electromagnetism catalogue still describes its original pinned snapshot.

## Unresolved extensions

Derive the angular response and truncation budgets directly for the moving source. Construct a physical time-tag law for the moving pair, including cross-gate recovery when the gap is shorter than the dead time. For a short calibrated test, quantify how accurately the full recorded pair table needs to be measured.
