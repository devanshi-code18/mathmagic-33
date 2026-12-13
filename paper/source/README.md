# Math Magic #33 submission package: source and data pipeline

Rebuild:
1. Data: download the solver bundles (artifacts 1918792225635153 = M1 ranking tables, 2251546959041969 = M3 winner tables) into /tmp/mm/a<ID>/, clone them to /tmp/mm/m1 and /tmp/mm/m3, then `python3 build_data.py` (writes values.json; 706 exact values, 118 Friedman entries).
2. Registry: `python3 mk_verified.py` writes verified.json (Lean-verified theorems, verified table ranges, kernel cells, figures). Edit verified.json for each new verified item.
3. `python3 gen_paper.py` writes gen_*.tex, paper_meta.tex and email_to_friedman_v2.txt.
4. `pdflatex paper.tex` three times (TinyTeX). Figures fig3_*.pdf come from the visuals session's out_verified renders.
Theorem texts: thmlib/*.tex; plain-words texts: plainlib/*.tex.
The working-notes LaTeX source (notes.tex) was lost with the old node; the notes PDF artifact 29754438154239853 is the record.
