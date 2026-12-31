# Pages by topic on the website (trial)

Date: 26 Dec 2026. Status: built, waits for Tony's decision.

- `scripts/topic_pages.py` writes a page for each section of "All results" in the README, from `docs/`, the README and the import lines of the Lean files. No AI and no Lean run in the build, and the same commit gives the same pages.
- A folder in `companions/` with the name of a topic adds what cannot be generated: `guide.md` for text, derivations and formulas, and `parts.toml` to split a long topic. The first guide is on the ideal Bose gas.
- The looks, Academic and Modern, sit in `scripts/topic_pages.css` alone and match those of the reference in `scripts/docs_site.css`. `scripts/docs_site.js` is the menu that chooses, on every page.
- Built for this library only. The script holds nothing particular to it, so the other `physlib_*` libraries can take the same file once their Lean files have overviews and key results.
