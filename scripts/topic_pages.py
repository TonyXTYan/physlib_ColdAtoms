# Copyright (c) 2026 Tony Yan. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Writes the topic pages of the website: one readable page for each section of "All results" in the README.

    python3 scripts/topic_pages.py build/topics            # to look at; the reference is the public website
    python3 scripts/topic_pages.py --site build/doc        # into the website made by scripts/docs_site.py
    python3 scripts/topic_pages.py --check build/topics    # compares written pages with docs/

It needs no Lean. Everything comes from files that the library already has:

- `docs/`, written from the compiled library by scripts/AgentDocs.lean: the overview, the key results and
  the statements, as Lean prints them. CI fails if `docs/` is not what the library says.
- README.md: the list of topics, the line about each, and the order of the files.
- the Lean files: which file imports which, and the line of each proof.

A topic can have a companion, a folder with the name of the topic (`companions/<topic>/`):

- `guide.md`: text that goes above the generated part, such as a derivation. `$...$` and `$$...$$` are
  formulas, `` `name` `` links a declaration if there is one, and a line `{{file.html}}` puts in a file of
  the folder, such as a chart.
- `parts.toml`: splits a long topic into pages. Each `[[part]]` has a `title` and `from`, its first file.

A topic without a companion gets a complete page. A companion without a topic, a formula that does not
typeset and a `` {`name`} `` that is no declaration stop the build.

The looks, Academic and Modern, are in scripts/topic_pages.css alone, and the menu that chooses is docs_site.js.
Nothing here is particular to one library.
"""

import argparse
import html
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tomllib
from html.parser import HTMLParser
from urllib.parse import quote, unquote

from markdown_it import MarkdownIt

HERE = pathlib.Path(__file__).parent
LOOK = "academic"  # what a visitor sees first, as in docs_site.py
COMPANIONS = pathlib.Path("companions")
LONG = 40  # files on one page, above which the script suggests parts
NAMES = r"`[^`]+`(?:(?:,\s+and\s+|,\s+|\s+and\s+)`[^`]+`)*"  # `foo`, `bar x y`
esc = html.escape


def run(*cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True).stdout.strip()


def slug(title):
    """The anchor that GitHub gives a heading."""
    return re.sub(r"[^\w\- ]", "", title.lower()).strip().replace(" ", "-")


def plural(n, word):
    return f"{n} {word}" + ("" if n == 1 else "s")


class Decl:
    def __init__(self, name, body):
        self.name = name
        doc, _, rest = body.partition("```lean\n") if not body.startswith("```lean\n") else ("", "", body[8:])
        self.doc = doc.strip()
        self.statement = rest.split("\n```", 1)[0]
        self.kind = self.statement.split(" ", 1)[0]
        hyps = re.search(r"\nHypotheses:\n\n((?:- .*\n?)+)", rest)
        source = re.search(r"\nDefinition:\n\n```lean\n(.*?)\n```", rest, flags=re.S)
        self.definition = source[1] if source else ""
        self.hypotheses = len(hyps[1].strip().split("\n")) if hyps else 0


class File:
    """One page of `docs/`."""

    def __init__(self, lib, stem):
        self.stem = stem  # Folder/File
        self.module = f"{lib}.{stem.replace('/', '.')}"
        self.source = f"{lib}/{stem}.lean"
        text = pathlib.Path("docs", lib, stem + ".md").read_text()
        head, *decls = re.split(r"^### (?=`[^`\n]+`\n)", text, flags=re.M)
        self.title = re.match(r"# (.*)", head)[1]
        # the headings between declarations ("## A. ...") belong to no declaration
        self.decls = [Decl(d.split("`")[1], re.split(r"^## ", d.split("\n", 1)[1], flags=re.M)[0].strip())
                      for d in decls]
        # what stands above the first declaration, without the line that names the module and headings of parts
        parts = re.split(r"^## (.*)\n", head.split("\n", 1)[1], flags=re.M)
        self.sections = [("", re.sub(r"^\s*Module `.*\n", "", parts[0]).strip())]
        self.sections += [(t, b.strip()) for t, b in zip(parts[1::2], parts[2::2])]
        lean = pathlib.Path(self.source).read_text()
        self.imports = re.findall(r"^(?:public )?import " + lib + r"\.(\S+)", lean, flags=re.M)
        self.lines = proof_lines(lean)


def proof_lines(lean):
    """The line of each declaration, by its full name."""
    out, stack, comment = {}, [], 0
    for i, line in enumerate(lean.split("\n"), 1):
        was = comment
        comment += line.count("/-") - line.count("-/")
        if was or line.startswith("--"):
            continue
        if m := re.match(r"(namespace|(?:noncomputable )?section|mutual)\b\s*(\S*)", line):
            stack.append(m[2] if m[1] == "namespace" else None)
        elif re.match(r"end\b", line) and stack:
            stack.pop()
        elif m := re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|public|partial|unsafe)\s+)*"
                           r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|irreducible_def)\s+"
                           r"([^\s:({\[]+)", line):
            name = m[1]
            full = name[7:] if name.startswith("_root_.") else ".".join([s for s in stack if s] + [name])
            out.setdefault(re.sub(r"\.\{.*", "", full), i)
    return out


class Topic:
    def __init__(self, title):
        self.title, self.slug = title, slug(title)
        self.files, self.lead, self.intro, self.parts = [], "", "", []
        self.guide = None


class Pages:
    def __init__(self, out, reference):
        self.out, self.reference = pathlib.Path(out), reference
        self.lib = tomllib.loads(pathlib.Path("lakefile.toml").read_text())["lean_lib"][0]["name"]
        root = pathlib.Path("docs", self.lib)
        stems = sorted(str(p.relative_to(root).with_suffix("")) for p in root.rglob("*.md"))
        self.files = {s: File(self.lib, s) for s in stems}
        self.home = {d.name: (f, d) for f in self.files.values() for d in f.decls}
        self.short = {}
        for n in self.home:
            parts = n.split(".")
            for i in range(len(parts)):
                self.short.setdefault(".".join(parts[i:]), []).append(n)
        remote = re.sub(r"^git@github\.com:", "https://github.com/", run("git", "remote", "get-url", "origin"))
        self.repo = remote.removesuffix(".git")
        self.commit = run("git", "rev-parse", "HEAD")
        self.md = MarkdownIt("commonmark").enable("table")
        self.math, self.unresolved, self.notes = [], [], []
        self.read_topics()

    # What goes where

    def read_topics(self):
        readme = pathlib.Path("README.md").read_text()
        section = lambda t: re.search(rf"^## {t}\n(.*?)(?=^## |\Z)", readme, flags=re.M | re.S)[1]
        leads = {}
        for item in re.split(r"^- ", section("What is proved"), flags=re.M)[1:]:
            item = " ".join(item.split())
            head = re.match(r"(?:(?:and )?\*\*\[[^\]]*\]\(#[^)]*\)\.?\*\*\s*)+", item)
            for anchor in re.findall(r"\(#([^)]*)\)", head[0]) if head else []:
                leads[anchor] = item[head.end():]
        self.topics, placed = [], {}
        for part in re.split(r"^### ", section("All results"), flags=re.M)[1:]:
            t = Topic(part.split("\n", 1)[0].strip())
            intro = part.split("\n", 1)[1].split("<details>")[0].strip()
            folders = re.findall(r"`([A-Z]\w*)/`", intro)
            t.lead = leads.get(t.slug, "")
            t.intro = re.sub(r"^Files in `\w+/`\.\s*", "", intro)
            for name in re.findall(r"`([A-Z]\w*(?:/\w+)*)`", part):
                for stem in [name] + [f"{f}/{name}" for f in folders]:
                    if stem in self.files and stem not in placed:
                        placed[stem] = t
                        t.files.append(stem)
            self.topics.append(t)
        self.place_rest(placed)
        by_slug = {t.slug: t for t in self.topics}
        for d in sorted(COMPANIONS.iterdir()) if COMPANIONS.exists() else []:
            if not d.is_dir():
                continue
            if d.name not in by_slug:
                sys.exit(f"{d}: the README has no topic with this name. Topics: {', '.join(by_slug)}")
            t = by_slug[d.name]
            t.guide = d / "guide.md" if (d / "guide.md").exists() else None
            if (d / "parts.toml").exists():
                self.split(t, tomllib.loads((d / "parts.toml").read_text())["part"], d)
        self.on = {s: x.slug for t in self.topics for x in t.parts or [t] for s in x.files}
        slugs = [t.slug for t in self.topics] + [p.slug for t in self.topics for p in t.parts]
        if len(set(slugs)) < len(slugs):
            sys.exit(f"two pages with the same name: {sorted({s for s in slugs if slugs.count(s) > 1})}")

    def place_rest(self, placed):
        """A file that no row names goes before the first file that builds on it."""
        order = [s for t in self.topics for s in t.files]
        self.loose = set(self.files) - set(order)
        needs = {}

        def below(s):
            if s not in needs:
                needs[s] = set()
                for i in self.files[s].imports:
                    i = i.replace(".", "/")
                    if i in self.files:
                        needs[s] |= {i} | below(i)
            return needs[s]
        for s in sorted(self.loose):
            near = [o for o in order if o.split("/")[0] == s.split("/")[0]]
            user = next((o for o in near if s in below(o)), None)
            if user or near:
                t = placed[user or near[-1]]
                t.files.insert(t.files.index(user) if user else len(t.files), s)
                placed[s] = t
            else:
                self.notes.append(f"on no page, since the README names nothing in its folder: {s}")

    def split(self, t, parts, where):
        starts = []
        for p in parts:
            if p["from"] not in t.files:
                sys.exit(f"{where}/parts.toml: {p['from']} is not a file of this topic")
            i = t.files.index(p["from"])
            while i and t.files[i - 1] in self.loose:  # what a file builds on stays with it
                i -= 1
            starts.append(i)
        if starts != sorted(set(starts)) or starts[0] != 0:
            sys.exit(f"{where}/parts.toml: parts must follow the order of the README and start at {t.files[0]}")
        for p, a, b in zip(parts, starts, starts[1:] + [len(t.files)]):
            sub = Topic(p["title"])
            sub.files = t.files[a:b]
            t.parts.append(sub)

    # Names and text

    def find(self, name, file=None):
        """The declaration that a text means by a short name."""
        hits = self.short.get(name, [])
        if file and not hits and "." in name:  # a namespace that the text got wrong, in the file itself
            hits = [h for h in self.short.get(name.rsplit(".", 1)[1], []) if self.home[h][0] is file]
        if file and len(hits) > 1:
            own = [h for h in hits if self.home[h][0] is file]
            above = [i.replace(".", "/") for i in file.imports]
            hits = own or [h for h in hits if self.home[h][0].stem in above] or hits
        if len(hits) > 1:  # `Trap.foo` and `foo`: the text means the shorter one
            least = min(h.count(".") for h in hits)
            hits = [h for h in hits if h.count(".") == least]
        return hits[0] if len(hits) == 1 else None

    def ref(self, name):
        f = self.home[name][0]
        return f"{self.reference}{f.module.replace('.', '/')}.html#{quote(name)}"

    def proof(self, name):
        f = self.home[name][0]
        line = f.lines.get(name)
        return f"{self.repo}/blob/{self.commit}/{quote(f.source)}" + (f"#L{line}" if line else "")

    def shown(self, name):
        return name.removeprefix(self.lib + ".")

    def text(self, md, file=None, inline=False, top=4):
        """Markdown to HTML, with the declarations it names linked."""
        out = self.md.renderInline(md) if inline else self.md.render(md)
        out = re.sub(r"<(/?)h([1-6])>", lambda m: f"<{m[1]}h{min(6, int(m[2]) + top - 1)}>", out)
        out = re.sub(r'<a href="#([^"]*)">', lambda m: f'<a href="{m[1]}.html">'
                     if m[1] in {t.slug for t in self.topics} else m[0], out)

        def one(m):
            name = html.unescape(m[1])
            stem = name.removeprefix(self.lib + ".").replace(".", "/")
            if stem in self.on:
                return f'<a href="{self.on[stem]}.html#{stem.replace("/", ".")}">{m[0]}</a>'
            n = self.find(name, file)
            if not n and file and (near := f"{file.stem.split('/')[0]}/{name}") in self.on:
                return f'<a href="{self.on[near]}.html#{near.replace("/", ".")}">{m[0]}</a>'
            return f'<a href="{esc(self.ref(n))}">{m[0]}</a>' if n else m[0]
        out = re.sub(r"<code>([^<\s]*)</code>(?!</a>)", one, out)
        return re.sub(r"<table>.*?</table>", lambda m: f'<div class="wide">{m[0]}</div>', out, flags=re.S)

    # The generated part

    def results(self, body, file):
        """The list under "Key results": each item says something in words and names what proves it."""
        out, item, items = [], None, []
        for line in body.split("\n") + ["."]:
            if re.match(r"[*-] ", line):
                item = [line[2:]]
                items.append(item)
            elif item is not None and (line.startswith(" ") or not line or item[-1]):
                item.append(line.strip()) if line != "." else None
            else:
                item = None
                items.append(line)
        for it in items:
            if isinstance(it, str):
                if it != ".":
                    out.append(("p", it))
                continue
            text = "\n".join(it).strip()
            # "`a` : this; `b` : that" are two results
            for piece in re.split(rf"[;.]\s+(?={NAMES}\s*:\s)", text):
                m = re.match(rf"({NAMES})\s*:\s+(.*)", piece, flags=re.S)
                names, words = (re.findall(r"`([^`]+)`", m[1]), m[2]) if m else ([], piece)
                out.append(("li", names, words.strip()))
        page, plain = [], []
        for x in out:
            if x[0] == "p":
                plain.append(x[1])
                continue
            if plain:
                page.append(("p", "\n".join(plain)))
                plain = []
            page.append(x)
        if plain:
            page.append(("p", "\n".join(plain)))
        res, used = "", []
        for x in page:
            if x[0] == "p":
                res += self.text(x[1], file)
                continue
            _, names, words = x
            found = []
            for n in names:
                hit = self.find(n.split()[0], file)
                if hit:
                    found.append(hit)
                else:
                    self.unresolved.append((file.stem, n))
            # names further on in the text, if this file proves them
            for n in re.findall(r"`([^`\s]+)`", words):
                hit = self.find(n, file)
                if hit and self.home[hit][0] is file and hit not in found:
                    found.append(hit)
            used += found
            words = re.sub(r"^(\**)([a-z])", lambda m: m[1] + m[2].upper(), words)
            if not re.search(r"[.:!?][*)]*$", words):
                words += "."
            res += f'<div class="result">{self.text(words, file)}{self.fold(found)}</div>\n'
        return res, used

    def fold(self, names):
        if not names:
            return ""
        heads = ", ".join(f"<code>{esc(self.shown(n).rsplit('.', 1)[-1])}</code>" for n in names)
        return f"<details><summary>Lean: {heads}</summary>{''.join(map(self.statement, names))}</details>"

    def statement(self, n):
        file, d = self.home[n]
        doc = self.text(d.doc, file, top=5) if d.doc else \
            '<p class="none">The source has no description of this one in words.</p>'
        hyps = f"{plural(d.hypotheses, 'hypothesis').replace('hypothesiss', 'hypotheses')} · " if d.hypotheses else ""
        made = f"<p>Definition:</p><pre><code>{esc(d.definition)}</code></pre>" if d.definition else ""
        return (f'<div class="statement" data-name="{esc(n)}">{doc}<pre><code>{esc(self.brief(d.statement))}</code></pre>{made}'
                f'<p class="links">{hyps}<a href="{esc(self.ref(n))}">reference</a> · '
                f'<a href="{esc(self.proof(n))}">proof</a></p></div>')

    def brief(self, statement):
        """Names without the name of the library, which all of them start with."""
        return re.sub(rf"(?<![\w.]){self.lib}\.(?=\w)", "", statement)

    def rest(self, file, used):
        """What the file holds beside its key results."""
        left = [d for d in file.decls if d.name not in used]
        if not left:
            return ""
        said = [d for d in left if d.doc]
        bare = [d for d in left if not d.doc]
        link = lambda d: f'<a href="{esc(self.ref(d.name))}"><code>{esc(self.shown(d.name))}</code></a>'
        out = ""
        if said:
            out += "<ul>" + "".join(
                f"<li>{link(d)}{'' if d.kind in ('theorem', 'lemma') else f' ({d.kind})'}: "
                f"{self.text(first_sentence(d.doc), file, inline=True)}</li>" for d in said) + "</ul>"
        if bare:
            out += (f"<p>{plural(len(bare), 'statement')} with no description in words in the source: "
                    + ", ".join(map(link, bare)) + ".</p>")
        return (f"<details class=\"rest\"><summary>{len(left)} more in this file"
                f"{f', {len(bare)} of them without a description' if bare else ''}</summary>{out}</details>")

    def section(self, stem):
        f = self.files[stem]
        out, used = "", []
        for title, body in f.sections:
            if not body:
                continue
            if title == "Key results":
                res, used = self.results(body, f)
                out += f"<h4>Key results</h4>{res}"
            elif title in ("", "Overview"):
                out += self.text(body, f)
            else:
                out += f"<h4>{self.text(title, f, inline=True)}</h4>{self.text(body, f)}"
        if not out:
            out = '<p class="none">This file has no overview.</p>'
        page = f"{self.reference}{f.module.replace('.', '/')}.html"
        return (f'<section id="{f.stem.replace("/", ".")}"><h3>{self.text(f.title, f, inline=True)}</h3>{out}'
                f'{self.rest(f, used)}<p class="links"><code>{esc(stem)}</code> · '
                f'<a href="{esc(page)}">reference</a> · '
                f'<a href="{esc(self.repo)}/blob/{self.commit}/{quote(f.source)}">Lean file</a></p></section>\n')

    # The companion

    def companion(self, t):
        source = t.guide.read_text()
        kept = []

        def keep(s):
            kept.append(s)
            return f"\ue000{len(kept) - 1}\ue001"

        def put_in(m, depth=0):
            path = (t.guide.parent / m[1]).resolve()
            if path.parent != t.guide.parent.resolve() or not path.is_file():
                sys.exit(f"{t.guide}: no file {m[1]} in its folder")
            return re.sub(r"\{\{([\w.-]+)\}\}", put_in, path.read_text())

        def named(m):
            n = self.find(m[1])
            if not n:
                sys.exit(f"{t.guide}: {m[1]} is no declaration, or not only one")
            return keep(f'<a href="{esc(self.ref(n))}"><code>{esc(m[1])}</code></a>')

        def formula(m):
            if m[0].startswith("`"):
                return m[0]
            self.math.append((str(t.guide), (m[1] or m[2]).strip(), m[1] is not None))
            return f"\ue002{len(self.math) - 1}\ue003"
        source = re.sub(r"^\{\{([\w.-]+)\}\}$", lambda m: keep(put_in(m)), source, flags=re.M)
        source = re.sub(r"\{`([^`]+)`\}", named, source)
        source = re.sub(r"`[^`]*`|\$\$(.+?)\$\$|\$([^$\n]+?)\$", formula, source, flags=re.S)
        out = self.text(source, top=2)
        out = re.sub("<p>\ue000(\\d+)\ue001</p>|\ue000(\\d+)\ue001", lambda m: kept[int(m[1] or m[2])], out)
        return f'<div class="guide">{out}</div>'

    def typeset(self, pages):
        """Puts in the formulas, made by KaTeX, so that a page needs no script to show them."""
        if not self.math:
            return pages, None
        katex = pathlib.Path(os.environ.get("KATEX", "node_modules/katex")).resolve()
        if not katex.exists():
            sys.exit("A companion has formulas: `npm install katex@0.16.11`, or set KATEX to its folder.")
        js = """const k = require(process.argv[1]), all = JSON.parse(require('fs').readFileSync(0));
        process.stdout.write(JSON.stringify(all.map(([where, tex, display]) => {
          try { return k.renderToString(tex, {displayMode: display, throwOnError: true, strict: 'error'}) }
          catch (e) { console.error(where + ': ' + e.message); process.exit(1) } })))"""
        done = subprocess.run(["node", "-e", js, str(katex)], input=json.dumps(self.math), text=True,
                              stdout=subprocess.PIPE)
        if done.returncode:
            sys.exit(1)
        done = json.loads(done.stdout)
        wrap = lambda i: f'<span class="formula">{done[i]}</span>' if self.math[i][2] else done[i]
        return {n: re.sub("\ue002(\\d+)\ue003", lambda m: wrap(int(m[1])), p) for n, p in pages.items()}, katex

    # Pages

    def shell(self, title, body, about, math=False):
        katex = '<link rel="stylesheet" href="katex/katex.min.css">\n' if math else ""
        name = self.repo.rsplit("/", 1)[1]
        return (f'<!DOCTYPE html>\n<html lang="en" data-look="{LOOK}">\n<head>\n<meta charset="utf-8">\n'
                f'<script src="view.js"></script>\n<title>{esc(title)} · {name}</title>\n'
                f'<meta name="description" content="{esc(about)}">\n'
                f'<meta name="viewport" content="width=device-width, initial-scale=1">\n{katex}'
                f'<link rel="stylesheet" href="style.css">\n</head>\n<body>\n<nav><a href="index.html">Topics</a>'
                f'<a href="{esc(self.reference)}">Reference</a><a href="{esc(self.repo)}">Source</a></nav>\n'
                f'<main>\n{body}\n<footer><p>Made by a script from commit <a href="{self.repo}/tree/{self.commit}">'
                f"{self.commit[:7]}</a>. The statements are printed by Lean from the compiled library, without the "
                f"prefix <code>{self.lib}</code>, and they are what is proved. The words come from the comments in the "
                f"Lean files and are a summary.</p></footer>\n</main>\n</body>\n</html>\n")

    def count(self, files):
        ds = [d for s in files for d in self.files[s].decls]
        n = sum(d.kind in ("theorem", "lemma") for d in ds)
        return f"{plural(n, 'theorem')} in {plural(len(files), 'file')}"

    def contents(self, files):
        return "<ol class=\"contents\">" + "".join(
            f'<li><a href="#{s.replace("/", ".")}">{self.md.renderInline(self.files[s].title)}</a></li>'
            for s in files) + "</ol>"

    def page(self, t, parent=None):
        up = f'<p class="up"><a href="{parent.slug}.html">{esc(parent.title)}</a></p>' if parent else ""
        lead = f'<p class="lead">{self.text(t.lead, inline=True)}</p>' if t.lead else ""
        body = f"{up}<h1>{esc(t.title)}</h1>\n{lead}{self.text(t.intro)}"
        if t.guide:
            body += self.companion(t)
        if t.parts:
            body += f'<h2>What Lean has proved</h2><p>{self.count(t.files)}, on {plural(len(t.parts), "page")}.</p>'
            for p in t.parts:
                titles = "".join(f'<li><a href="{p.slug}.html#{s.replace("/", ".")}">'
                                 f"{self.md.renderInline(self.files[s].title)}</a></li>" for s in p.files)
                body += (f'<div class="part"><h3><a href="{p.slug}.html">{esc(p.title)}</a></h3>'
                         f"<details><summary>{self.count(p.files)}</summary><ol>{titles}</ol></details></div>\n")
        else:
            if len(t.files) > LONG:
                self.notes.append(f"{t.title}: {len(t.files)} files on one page; a parts.toml would split it")
            body += (f"<h2>What Lean has proved</h2><p>{self.count(t.files)}. Open a line that starts with "
                     f"<b>Lean</b> for the exact statement.</p>{self.contents(t.files)}\n"
                     + "".join(map(self.section, t.files)))
            if parent:
                i = parent.parts.index(t)
                body += '<p class="next">' + (
                    f'Next: <a href="{parent.parts[i + 1].slug}.html">{esc(parent.parts[i + 1].title)}</a>'
                    if i + 1 < len(parent.parts) else f'Back to <a href="{parent.slug}.html">{esc(parent.title)}</a>') + "</p>"
        about = re.sub(r"<[^>]*>", "", self.md.renderInline(t.lead)) or f"{t.title}: {self.count(t.files)}"
        return self.shell(t.title, body, html.unescape(about), bool(t.guide))

    def index(self):
        body = "<h1>Topics</h1>\n"
        for t in self.topics:
            extra = ", with a guide" if t.guide else ""
            body += (f'<div class="part"><h2><a href="{t.slug}.html">{esc(t.title)}</a></h2>'
                     f"<p>{self.text(t.lead, inline=True)}</p><p class=\"links\">{self.count(t.files)}{extra}</p></div>\n")
        return self.shell("Topics", body, "What the library proves, by topic")

    def write(self):
        if self.out.exists() and any(self.out.iterdir()) and not (self.out / "style.css").exists():
            sys.exit(f"{self.out} holds something else, so it is left alone")
        pages = {"index": self.index()}
        for t in self.topics:
            pages[t.slug] = self.page(t)
            for p in t.parts:
                pages[p.slug] = self.page(p, t)
        pages, katex = self.typeset(pages)
        if self.out.exists():
            shutil.rmtree(self.out)
        self.out.mkdir(parents=True)
        if katex:
            shutil.copytree(katex / "dist" / "fonts", self.out / "katex" / "fonts",
                            ignore=lambda _, names: [n for n in names if not n.endswith(".woff2")])
            shutil.copy(katex / "dist" / "katex.min.css", self.out / "katex")
        for name, text in pages.items():
            (self.out / f"{name}.html").write_text(text)
        shutil.copy(HERE / "topic_pages.css", self.out / "style.css")
        shutil.copy(HERE / "docs_site.js", self.out / "view.js")
        for stem, n in self.unresolved:
            print(f"key result that names no declaration of the library: {n} in {stem}")
        lost = sum(n not in f.lines for n, (f, _) in self.home.items())
        if lost:  # Lean made these from another declaration, as `simps` does
            self.notes.append(f"{lost} of {len(self.home)} declarations have no line of their own in the source")
        print(*self.notes, sep="\n", end="\n" if self.notes else "")
        print(f"{len(pages)} pages for {len(self.topics)} topics; {len(self.loose)} files are in no row of the README")

    # Checks

    def check(self, site=None):
        """Every statement on a page is the one in `docs/`, no file is missing, and no link leads nowhere."""
        bad, seen, sections, links = [], {}, [], 0
        pages = {p.name: p.read_text() for p in sorted(self.out.glob("*.html"))}
        ids = {n: set(map(html.unescape, re.findall(r'\bid="([^"]*)"', t))) for n, t in pages.items()}
        for page, text in pages.items():
            if re.search("[\ue000-\ue003]", text):
                bad.append(f"{page}: a part was not put in")
            reader = Statements()
            reader.feed(text)
            for name, blocks, says in reader.found:
                d = self.home.get(name)
                wanted = [x for x in (self.brief(d[1].statement), d[1].definition) if x] if d else None
                if not d or blocks[-len(wanted):] != wanted:  # a description can hold code blocks too
                    bad.append(f"{page}: the statement of {name} is not the one in docs/")
                if d and says != bool(d[1].doc):
                    bad.append(f"{page}: {name} is wrong about having a description")
                seen[name] = seen.get(name, 0) + 1
            sections += re.findall(r'<section id="([^"]*)"', text)
            for href in map(html.unescape, re.findall(r'<a [^>]*?href="([^"]*)"', text)):
                links += 1
                path, _, frag = href.partition("#")
                if re.match(r"https?:", href) or site is None and path.startswith("../"):
                    continue
                if path.startswith("../"):
                    target = (self.out / path).resolve()
                    target = target / "index.html" if target.is_dir() else target
                    if target not in ids:
                        ids[target] = set(map(html.unescape, re.findall(r'\bid="([^"]*)"', target.read_text()))) \
                            if target.exists() else None
                    known = ids[target]
                else:
                    known = ids.get(path or page)
                if known is None or frag and unquote(frag) not in known:
                    bad.append(f"{page}: broken link {href}")
        every = sorted(s.replace("/", ".") for s in self.files)
        if sorted(sections) != every:
            bad.append(f"files missing or twice: {sorted(set(sections) ^ set(every))}")
        print(*bad[:40], sep="\n", end="\n" if bad else "")
        print(f"{len(pages)} pages, {len(sections)} files, {sum(seen.values())} statements as in docs/ "
              f"({len(seen)} different), {links} links, {len(bad)} faults")
        if bad:
            sys.exit(1)

    def link_from_front(self, doc):
        """The front page of the website sends readers to the topics."""
        page = doc / "index.html"
        text, n = re.subn(r'(?=<p class="lead">)', '<p class="topics"><b><a href="./topics/index.html">Read by topic'
                          "</a></b>: what is proved, in words, with the statements to open.</p>", page.read_text(), count=1)
        if not n:
            sys.exit("the front page has no place for the link to the topics")
        page.write_text(text)


class Statements(HTMLParser):
    """Reads the statements back from a page: name, code blocks, and whether words stand above them."""

    def __init__(self):
        super().__init__()
        self.found, self.name, self.blocks, self.inside, self.says = [], None, [], False, True

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "data-name" in attrs:
            self.name, self.blocks, self.says = attrs["data-name"], [], True
        elif self.name and attrs.get("class") == "none":
            self.says = False
        elif self.name and tag == "pre":
            self.blocks.append("")
            self.inside = True
        elif self.name and attrs.get("class") == "links":
            self.found.append((self.name, self.blocks, self.says))
            self.name = None

    def handle_data(self, data):
        if self.inside:
            self.blocks[-1] += data

    def handle_endtag(self, tag):
        if tag == "pre":
            self.inside = False


def first_sentence(doc):
    para = " ".join(doc.split("\n\n")[0].split())
    return para.split(". ")[0] + "." if ". " in para else para


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("out", nargs="?", help="folder to write to; it is emptied first")
    ap.add_argument("--site", type=pathlib.Path, help="the finished website; the pages go to its folder topics/")
    ap.add_argument("--check", action="store_true", help="only check pages that are there")
    a = ap.parse_args()
    if bool(a.out) == bool(a.site):
        ap.error("give a folder or --site, not both")
    name = run("git", "remote", "get-url", "origin").removesuffix(".git").rsplit("/", 1)[1]
    pages = Pages(a.site / "topics" if a.site else a.out,
                  "../" if a.site else f"https://tonyxtyan.github.io/{name}/")
    if not a.check:
        pages.write()
        if a.site:
            pages.link_from_front(a.site)
    pages.check(a.site)


if __name__ == "__main__":
    main()
