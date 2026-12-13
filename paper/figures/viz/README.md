# Math Magic #33 figures, set 3 (Math Magic house style)

Style: Erich Friedman's site. White background, flat bright fills sampled from his diagram GIFs (#FF6666, #FFCC66,
#FFFF66, #CCFF66, #67CBE4, #E0A5E0), thin black outlines, serif text, red probabilities, and his table colours
(FFFFDD headers; DDFFFF / DDDDFF / DDDDDD for new / one-way / bounds-only cells). All of it lives in `theme.py`.

Files in `out/` (vector PDF + PNG), numbered as in the paper draft:
- Fig 0 `fig0_signature_river`: first-page figure, a probability river over one 9-game tournament (claim-free; same example as the video).
- Fig 1 `fig1a_hexagon` (hexagon of orders, game cuts, the chase-the-runner-up rule) and `fig1b_tree_N3` (3-game tree, 28/81).
- Fig 2 `fig2_success_vs_N`: P(K,N) vs N, K = 2..8, ceilings (4/3)^N/K! and g(K) marked.
- Fig 3 `fig3_heatmap`: results tables in the 0220.html layout (players across, games down).
- Fig 4 `fig4_liar_sorting`: staircase of upsets (at least K e + S(K); Lean-verified lower bound).
- `mm33_tables_snippet.html`: the extended tables as HTML in his exact markup (paste-ready); `mm33_tables_preview.html` to view.
- Fig 5 (exponent): held.

## Lean-only rule
Every figure and the HTML read `data/exact.json` + `data/liar.json` filtered by a ranges file.
- `./make_all.sh` uses `ranges.json` (all computed values: preview).
- `./make_all.sh ranges_verified.json` draws only the Lean-verified subset (currently: no table values; liar lower bound).
`out_verified/` holds that render. When a Lean theorem lands, add its range to `ranges_verified.json` and re-run.
`captions.md` has neutral captions with optional [once verified] sentences. `data/exact_values.csv` lists every value
with its sources.
