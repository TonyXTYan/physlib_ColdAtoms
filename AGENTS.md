# AGENTS.md

## Project

Lean 4 proofs of textbook cold atom physics: traps, the ideal Bose gas, condensates, collisions of two atoms, dilute gases, measurement and feedback, time of flight, correlations, and the methods that simulate such gases. It builds on Tony's [Physlib fork](https://github.com/TonyXTYan/physlib), on [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics) and on [physlib_StatisticalMechanics](https://github.com/TonyXTYan/physlib_StatisticalMechanics), all pinned by commit.

The repository is public: name no private repository and no unreleased project in its files, commits or pull requests.

**Look a result up in [docs/README.md](docs/README.md)**, the plain-text reference made from the compiled library: `grep` in `docs/declarations.tsv` finds a theorem by name or keyword, and its page gives the statement with every hypothesis. The [README](README.md) says what is proved and under which conditions.

Folders in `PhyslibColdAtoms/`: `BoseGas`, `ClassicalField`, `Condensate`, `Correlations`, `DiluteGas`, `Measurement`, `Scattering`, `Simulation`, `TimeOfFlight`, `Trap`. General quantum mechanics (ladder operators, Wick's theorem, Bragg pulses) goes in physlib_QuantumMechanics and general statistical mechanics (entropy, ensembles) in physlib_StatisticalMechanics, and this library then moves its pin.

## Build and check

```sh
lake exe cache get                               # prebuilt Mathlib
lake build                                       # or one file: lake build PhyslibColdAtoms.BoseGas.CriticalTemperature
lake env lean scripts/CheckAxioms.lean           # no sorry, standard axioms only
lake env lean --run scripts/AgentDocs.lean       # writes docs/ again; commit the result
```

- Write `docs/` again, after `lake build`, whenever a statement or a docstring changes or a file is added. Never edit `docs/` by hand. CI fails if it is out of date, and prints the missing change as a patch.
- CI (`.github/workflows/build.yml`) runs the build, the axiom check and the `docs/` check on every push and pull request. Check locally first and push in batches. `docs-site.yml` makes the [website](https://tonyxtyan.github.io/physlib_ColdAtoms/) again when the library or the README changes on `main`.
- The website also has a page for each topic, made by `scripts/topic_pages.py` from `docs/` and the README, with no AI and no Lean. So the overview and the key results at the top of a Lean file are what people read there: write them for a reader, and name only declarations that exist (the script lists the ones that don't). A topic that needs more, such as a derivation, gets a folder in `companions/`; the head of the script says how.

## Proofs

- No `sorry`, no `native_decide` and no added axioms: only `propext`, `Classical.choice` and `Quot.sound`. Report the last line of the axiom check with each result.
- Say plainly which steps are still hypotheses, in the docstring, in the README row and in the pull request. A hypothesis that no object can meet proves nothing: check that something satisfies it.
- Design the proof before you write it, and look in Mathlib and Physlib first, so that nothing is proved twice.
- A new file starts with this header, is imported in `PhyslibColdAtoms.lean`, and gets a row or a mention in the README table of its topic:

  ```
  /-
  Copyright (c) 2026 Tony Yan. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  -/
  ```

## Where work goes

- General, reusable results belong here. Results for one paper or one program stay with that paper or program. Work meant for Physlib itself goes through the [fork](https://github.com/TonyXTYan/physlib).
- Prefer a Lake dependency or a fork over copied code. Forks keep the upstream names.
- The `physlib_*` libraries share one Physlib commit and one version of Lean and Mathlib, so that they can be used together. Don't move these pins in one library alone.

## Branches and pull requests

- `main` is Tony's. Work on a topic branch (`formalise/<topic>`, `fix/<topic>`, `docs/<topic>`) and open a pull request. It is merged only when its checks pass and Tony has agreed, for that pull request or in advance.
- **Merge pull requests one at a time.** They share `README.md`, the import list `PhyslibColdAtoms.lean` and `docs/`. Bring the next branch up to date with `main` and make `docs/` again before it is merged.
- Keep edits small and to the point, with no broad refactors unless asked. If an instruction is ambiguous and a wrong guess would be hard to undo, ask Tony first.

## Writing and decision records

- Write docs, comments and other text in British English.
- Settled decisions go in `.ai/memory/results/<yyyy-mm-dd>-<topic>.md`, each opening with its date and status, then the decision. Record one only when Tony asks for it or accepts it. What is built but still waits for his decision goes in `.ai/memory/project_<topic>.md`.
- When a result is superseded, move it to `.ai/memory/deprecated/` and prepend `> DEPRECATED YYYY-MM-DD: superseded by results/<new-file>.md: <reason>`. Never delete memory or deprecated files.

## AI workspace

- `.ai/` holds the agents' records; durable documentation goes in this file, the README or the docstrings. Read `.ai/memory/MEMORY.md` first: it is the index, one line for each file. Open only the files that a task needs, and add a line for every new one.
- `.ai/` is as public as the code: no private repository or project names, no paths of anyone's computer and no unpublished data, in notes and in commit messages.
- Session notes go in `.ai/sessions/<yyyy-mm-dd>-<topic>/`.
