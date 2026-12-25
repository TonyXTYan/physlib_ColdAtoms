#!/usr/bin/env python3
"""Makes and checks the files of the theorem map, one library after another.

    python3 make_theorem_map.py REPO_DIR [REPO_DIR ...] [--out DIR] [--workspace DIR]

REPO_DIR is a checkout of physlib_<name> in which `lake build` has run. The files go to DIR, by default the
folder of this script. The library of one repo can be made again alone: the rows of the others are kept.

`--workspace` is for a Lake project that holds several of the libraries at once: Lean then runs there.

It stops with an error, and leaves the old files in place, if the compiled library does not match
`docs/declarations.tsv` of the same checkout or an edge has a bad end.
"""
import argparse
import csv
import datetime
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
COLUMNS = ["library", "commit", "commit_date", "made", "physlib_fork_commit", "physlib_QuantumMechanics_commit",
           "nodes", "theorems", "other_nodes", "edges", "statement", "definition", "proof",
           "edges_inside", "edges_to_other_libraries", "edges_to_fork", "fork_names", "nodes_without_any_edge",
           "nodes_without_edge_inside"]
# Names that Lean makes. The words after a dot can also be names that someone chose, so those count only if docs/
# doesn't list the name.
AUTO = re.compile(r"(^|\.)(_|match_\d|eq_\d|proof_\d|omega_)|_private")
AUTO_WORD = re.compile(r"\.(rec|recOn|casesOn|brecOn|below|noConfusion|noConfusionType|eq_def|injEq|sizeOf_spec|congr_simp)$")


def rows(path):
    with open(path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout.strip()


def fail(text):
    sys.exit(f"error: {text}")


def make(repo, workspace, out):
    library = repo.name
    if git(repo, "status", "--porcelain", "--untracked-files=no"):
        fail(f"{library} has changes that are not committed")
    pins = {p["name"]: p.get("rev", "") for p in json.loads((repo / "lake-manifest.json").read_text())["packages"]}
    with tempfile.TemporaryDirectory() as tmp:
        prefix = Path(tmp) / library
        subprocess.run(["lake", "env", "lean", "--run", str(HERE / "TheoremMap.lean"), str(repo), str(prefix)],
                       check=True, cwd=workspace or repo)
        names = ["nodes", "edges", "fork"]
        texts = {n: Path(f"{prefix}-{n}.tsv").read_text(encoding="utf-8") for n in names}
        nodes, edges, fork = (rows(f"{prefix}-{n}.tsv") for n in names)

    # The nodes are the declarations of docs/ at the same commit.
    docs = [(r["name"], r["kind"], r["page"]) for r in rows(repo / "docs/declarations.tsv")]
    if docs != [(r["name"], r["kind"], r["page"]) for r in nodes]:
        fail(f"{library}: the nodes are not those of docs/declarations.tsv: "
             f"{sorted(set(docs) ^ {(r['name'], r['kind'], r['page']) for r in nodes})[:5]}")
    inside = {r["name"] for r in nodes}
    if len(inside) != len(nodes):
        fail(f"{library}: a name occurs twice")

    # Every edge starts at a node and ends at a node, a name of the fork or one of another library.
    forks = {r["name"] for r in fork}
    others = {r["name"] for f in out.glob("physlib_*-nodes.tsv") if f.name != f"{library}-nodes.tsv" for r in rows(f)}
    pairs = set()
    for e in edges:
        if e["from"] not in inside:
            fail(f"{library}: unknown start {e}")
        if e["to"] not in inside | forks | others:
            fail(f"{library}: unknown end {e} (make the libraries it depends on first)")
        if e["where"] not in ("statement", "definition", "proof") or e["from"] == e["to"]:
            fail(f"{library}: bad edge {e}")
        if (e["from"], e["to"]) in pairs:
            fail(f"{library}: pair twice {e}")
        pairs.add((e["from"], e["to"]))
        if AUTO.search(e["to"]) or e["to"] not in inside | others and AUTO_WORD.search(e["to"]):
            fail(f"{library}: automatic name {e}")

    where = Counter(e["where"] for e in edges)
    linked = {x for p in pairs for x in p}
    linked_inside = {x for p in pairs if p[1] in inside for x in p}
    row = {
        "library": library, "commit": git(repo, "rev-parse", "HEAD"), "commit_date": git(repo, "log", "-1", "--format=%cI"),
        "made": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%MZ"),
        "physlib_fork_commit": pins["Physlib"], "physlib_QuantumMechanics_commit": pins.get("PhyslibQuantumMechanics", ""),
        "nodes": len(nodes), "theorems": sum(r["kind"] == "theorem" for r in nodes),
        "other_nodes": sum(r["kind"] != "theorem" for r in nodes), "edges": len(edges),
        **{w: where[w] for w in ("statement", "definition", "proof")},
        "edges_inside": sum(p[1] in inside for p in pairs),
        "edges_to_other_libraries": sum(p[1] in others - inside - forks for p in pairs),
        "edges_to_fork": sum(p[1] in forks for p in pairs), "fork_names": len(forks),
        "nodes_without_any_edge": len(inside - linked), "nodes_without_edge_inside": len(inside - linked_inside)}

    for n, text in texts.items():
        (out / f"{library}-{n}.tsv").write_text(text, encoding="utf-8")
    table = out / "libraries.tsv"
    old = [r for r in rows(table) if r["library"] != library] if table.exists() else []
    table.write_text("\t".join(COLUMNS) + "\n" + "".join(
        "\t".join(str(r.get(c, "")) for c in COLUMNS) + "\n" for r in sorted(old + [row], key=lambda r: r["library"])))
    print({k: v for k, v in row.items() if v != ""})


def main():
    a = argparse.ArgumentParser()
    a.add_argument("repos", nargs="+", type=Path)
    a.add_argument("--out", type=Path, default=HERE)
    a.add_argument("--workspace", type=Path)
    a = a.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    for repo in a.repos:
        make(repo.resolve(), a.workspace, a.out.resolve())


if __name__ == "__main__":
    main()
