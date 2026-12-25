# Which declaration uses which, in the four Lean libraries

Data for the theorem map. Everything is read from the compiled libraries, nothing is written by hand.

| File | Columns |
| --- | --- |
| `<library>-nodes.tsv` | `name`, `kind`, `module`, `page`: the declarations of `docs/declarations.tsv`, in its order, at the commit in `libraries.tsv` |
| `<library>-edges.tsv` | `from`, `to`, `where`: one row for each pair |
| `<library>-fork.tsv` | `name`, `kind`, `module` of each Physlib fork name that stands in the `to` column |
| `libraries.tsv` | commit, pinned commits, date and counts for each library |

`<library>` is the name of the repository, for example `physlib_ColdAtoms`. Tab-separated, UTF-8, one header row, no quoting.

## What an edge means

`from` uses `to` directly. `where` is

- `statement`: `to` is in the type of `from`;
- `definition`: it is in the body of a definition or instance, or in the fields of a structure or inductive type;
- `proof`: it is only in a proof.

A pair has one row, with the first of these that applies. No declaration points to itself.
`to` is a declaration of the four libraries or of the Physlib fork (`Physlib`, `PhyslibAlpha`, `QuantumInfo`).
Names from Mathlib, Lean and TauCeti are left out.

An edge is what the compiled term holds, not what the source text says. A lemma that `simp` or `linarith` found
is there although no one typed its name, and a definition is there when a proof only passes through it.

The other way round, a use that holds by definition can leave no trace: `simp only [f]` or `rw` with a lemma
proved by `rfl` may be typed in a proof and still not be in the compiled term. Then there is no edge. The counts
for each library are at the end of this file.

## Names that Lean makes

No such name is in the files. They are replaced as follows.

- Constructors, projections, recursors and the like count as their structure or inductive type.
- Equations, congruence and induction principles of a definition (`f.eq_1`, `f.congr_simp`, `f.induct`) count as the
  definition `f`. What the body of `f` mentions is not added, because `f` has its own edges.
- A `_simp_` helper counts as the lemma it was made from.
- A `_proof_` lemma made for another declaration `p` counts as `p` if `from` also uses `p`, because it came along with
  the body of `p`. Otherwise it is looked into.
- Private declarations, `_proof_` lemmas, matchers and derived instances are looked into, as deep as needed.
  Behind a hidden proof every use is `proof`. A hidden definition is read in place: its uses keep the label of the
  spot where it stands, so a theorem about a private definition has `statement` edges to what that definition uses.

## Make the files again

In a checkout of each library, `lake exe cache get` and `lake build`. Then

    python3 make_theorem_map.py path/to/physlib_QuantumOptics path/to/physlib_QuantumMechanics \
        path/to/physlib_Relativity path/to/physlib_ColdAtoms

One library alone works too, and the other rows of `libraries.tsv` stay. ColdAtoms needs the
`physlib_QuantumMechanics` files to be there. The script stops, and leaves the old files, if the nodes are not
exactly the rows of `docs/declarations.tsv` in that checkout, if an edge has an end that is not a listed name, or
if a name made by Lean is left. `TheoremMap.lean` does the reading; it is written for Lean 4.36.0.

## Uses that leave no trace

Counted on 25 December 2026 at the commits in `libraries.tsv`, by comparing with the names that Lean recorded for
each declaration's source text (`.ilean` files), for names of the four libraries.

| Library | Pairs named in the source | With an edge | Without |
| --- | --- | --- | --- |
| physlib_QuantumOptics | 1,612 | 1,604 | 8 |
| physlib_QuantumMechanics | 2,689 | 2,672 | 17 |
| physlib_Relativity | 285 | 285 | 0 |
| physlib_ColdAtoms | 18,831 | 18,787 | 44 |

Those looked at by hand are definitions and `rfl` lemmas that Lean unfolded, for example
`IsPairWave` naming the abbreviation `SquareIntegrable`.
