import json, re, os
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60
V = json.load(open('verified.json'))
vals = json.load(open('values.json'))
T = {(v['obj'], v['K'], v['N']): F(v['num'], v['den']) for v in vals}
FR = {(v['obj'], v['K'], v['N']) for v in vals if v['friedman']}
CANON = ['atmost', 'dp', 'vb', 'friedman', 'friedmanR', 'friedmanW', 'strategies', 'ext', 'vbattained', 'ubcert', 'vbobstruct', 'tables', 'k2', 'bound', 'gvalues', 'gposet', 'gbounds', 'gpendant', 'gpendantcor', 'gband',
         'last', 'lastR', 'knockout', 'k3', 'k3exact', 'k3zero', 'k3mono', 'w3one', 'w3guess', 'w3thm4', 'w3switch', 'w3nofinite', 'w3duel', 'w3thm9', 'w3prop6', 'w3break', 'relaxed', 'k3liar',
         'liarlower', 'liarS', 'liarK3', 'liarK4', 'liarK567', 'liarUpper', 'liarOne', 'liarTwo', 'liarW3', 'highp', 'nearhalf', 'explower', 'expupperW', 'explimitW', 'expupperR', 'explimitR', 'k3err', 'lek3', 'leK', 'k3exp', 'uniform', 'pdep', 'minmargin', 'locality']
thms = sorted(V['theorems'], key=lambda t: CANON.index(t['id']) if t['id'] in CANON else 99)
ids = [t['id'] for t in thms]
has = lambda i: i in ids
CHECK = {'kernel': 'kernel-checked', 'native': r'verified with compiled evaluation (\texttt{native\_decide})'}
def tt(s): return r'\nolinkurl{' + s + '}'

meta = r"\newcommand{\PAPERVERSION}{%s}" % V['version'] + "\n"
meta += r"\newcommand{\PROJECTNOTE}{%s}" % ((' (project: ' + V['lean_project'] + ')') if V.get('lean_project') else '') + "\n"
open('paper_meta.tex', 'w').write(meta)

# ---------- theorems
def norm_block(txt, tid):
    txt = re.sub(r'\\begin\{(proposition)\}', r'\\begin{theorem}', txt)
    txt = re.sub(r'\\end\{(proposition)\}', r'\\end{theorem}', txt)
    if r'\label{thm:%s}' % tid not in txt:
        e = max(txt.rfind(r'\end{theorem}'), txt.rfind(r'\end{lemma}'), txt.rfind(r'\end{corollary}'))
        k = txt.rindex(r'\label{', 0, e)
        k2 = txt.index('}', k) + 1
        txt = txt[:k2] + r'\label{thm:%s}' % tid + txt[k2:]
    return txt
out = []
out_open = []
for t in thms:
    src = t.get('tex') or f"thmlib/{t['id']}.tex"
    block = norm_block(open(src).read(), t['id'])
    if t.get('lean_text'):
        lean = r"\par\noindent{\small\sloppy\textsf{Lean:} " + t['lean_text'] + r"}\par"
    else:
        lean = r"\par\noindent{\small\sloppy\textsf{Lean:} %s in %s; axioms: %s; %s.%s}\par" % (
            tt(t['lean']), tt(t['file']), tt(t['axioms']), CHECK[t['check']], (' ' + t['note']) if t.get('note') else '')
    e = max(block.rfind(r'\end{theorem}'), block.rfind(r'\end{lemma}'), block.rfind(r'\end{corollary}'))
    if t.get('lean_after_first'):
        e = block.find(r'\end{theorem}')
    k = block.index('}', e) + 1
    block = block[:k] + "\n" + lean + "\n" + block[k:]
    (out_open if t.get('place') == 'open' else out).append(block)
open('gen_theorems_open.tex', 'w').write("\n\n".join(out_open) + "\n")
open('gen_theorems.tex', 'w').write("\n\n".join(out) if out else r"\noindent No theorem is verified in this draft yet." + "\n")

# ---------- plain words
order = ['friedmanR', 'k2', 'bound', 'k3', 'last', 'w3guess', 'w3thm4', 'knockout', 'liarlower', 'exp']
pl = []
for i in order:
    if i == 'exp':
        if has('explower'):
            e = open('plainlib/exp.tex').read()
            if has('expupperW'): e += "\n" + open('plainlib/expupperW_extra.tex').read()
            if has('expupperR'): e += "\n" + open('plainlib/expupperR_extra.tex').read()
            if has('k3err'): e += "\n" + open('plainlib/k3err_extra.tex').read()
            if has('lek3'): e += "\n" + open('plainlib/lek3_extra.tex').read()
            if has('leK'): e += "\n" + open('plainlib/leK_extra.tex').read()
            pl.append(e)
        continue
    if has(i):
        s = open(f'plainlib/{i}.tex').read()
        if i == 'bound' and has('gvalues'):
            s += "\n" + open('plainlib/gvalues_plain.tex').read()
        if i == 'bound' and has('vbattained'):
            s += "\n" + open('plainlib/vbattained_extra.tex').read()
        if i == 'bound' and has('vbobstruct'):
            s += "\n" + open('plainlib/vbobstruct_extra.tex').read()
        if i == 'bound' and has('gposet'):
            s += "\n" + open('plainlib/gstruct.tex').read()
        if i == 'bound' and has('gpendant'):
            s += "\n" + open('plainlib/gpendant_extra.tex').read()
        if i == 'bound' and has('gband'):
            s += "\n" + open('plainlib/gband_extra.tex').read()
        if i == 'w3thm4':
            for extra in ('w3switch', 'w3nofinite', 'w3duel', 'w3thm9', 'w3break'):
                if has(extra): s += "\n" + open(f'plainlib/{extra}.tex').read()
        if i == 'k3':
            for extra in ('k3zero', 'k3exact', 'k3mono'):
                if has(extra): s += "\n" + open(f'plainlib/{extra}.tex').read()
        if i == 'liarlower' and has('liarS'):
            s += "\n" + open('plainlib/liarS_extra.tex').read()
        if i == 'liarlower' and has('liarK567'):
            s += "\n" + open('plainlib/liarK37_extra.tex').read()
        if i == 'liarlower' and has('liarUpper'):
            s += "\n" + open('plainlib/liarUpper_extra.tex').read()
        if i == 'liarlower' and has('liarOne'):
            s += "\n" + open('plainlib/liarOne_extra.tex').read()
        if i == 'liarlower' and has('liarW3'):
            s += "\n" + open('plainlib/liarW3_extra.tex').read()
        if i == 'liarlower' and has('highp'):
            s += "\n" + open('plainlib/highp_extra.tex').read()
        if i == 'liarlower' and has('nearhalf'):
            s += "\n" + open('plainlib/nearhalf_extra.tex').read()
        pl.append(s)
open('gen_plain.tex', 'w').write("\n".join(pl) if pl else r"\noindent No result is verified in this draft yet." + "\n")

# ---------- tables
def dec(x, d): return f"{Decimal(x.numerator) / Decimal(x.denominator):.{d}f}"
def brk(s, n=12): return r'\allowbreak{}'.join(s[i:i+n] for i in range(0, len(s), n))
def rng(obj, K):
    r = V['tables'][obj].get(str(K))
    base = [] if not r else list(range(r[0], r[1] + 1))
    extra = V.get('tables_extra', {}).get(obj, {}).get(str(K), [])
    return [N for N in sorted(set(base) | set(extra)) if (obj, K, N) in T]
def kmark(obj, K, N):
    kc = V.get('kernel_cells', {}).get(obj, {})
    return '' if N <= kc.get(str(K), -1) else r'\textsuperscript{$\dagger$}'
def block(obj, K, nmax=20):
    rows = []
    for N in rng(obj, K):
        if N > nmax: break
        x = T[(obj, K, N)]
        rows.append(f"{N} & ${x.numerator}/{x.denominator}${kmark(obj, K, N)} & {dec(x, 6)} & {r'\textbf{F}' if (obj, K, N) in FR else ''}\\\\")
    return (r"\begin{tabular}{r@{\hspace{4pt}}l@{\hspace{4pt}}l@{\hspace{2pt}}c}\toprule \multicolumn{4}{c}{$K=%d$}\\ \midrule $N$ & exact & decimal & \\ \midrule" % K) + "\n" + "\n".join(rows) + "\n\\bottomrule\\end{tabular}"
tabs = []
for obj, name, sym in (('R', 'ranking', r'\PR'), ('W', 'winner', r'\PW')):
    Ks = [K for K in range(2, 11) if rng(obj, K)]
    for a in range(0, len(Ks), 2):
        pair = Ks[a:a+2]
        first = (a == 0)
        if first:
            extra = (r", \ref{thm:k2}, \ref{thm:k3exact}" + (r", \ref{thm:vbattained}" if has('vbattained') else "") + (r", \ref{thm:ubcert}" if has('ubcert') else "")) if (obj == 'R' and has('k3exact')) else (r", \ref{thm:k2}" if has('k2') else "")
            cap = (r"Verified optimal %s probability $%s(K,N)$ at $p=2/3$, shown for $N\le20$ (Theorems~\ref{thm:friedman%s}, \ref{thm:ext}%s). Unmarked: kernel-checked (for $K=2$, the closed form of Theorem~\ref{thm:k2}, evaluated exactly); $^\dagger$: compiled evaluation. \textbf{F}: entry of Friedman's table. Larger $N$: Appendix~\ref{app:tables}."
                   % (name, sym, obj, extra))
            lab = r"\label{tab:ext%s}" % obj + (r"\label{tab:k3R}" if obj == 'R' else '')
        else:
            cap = r"Verified optimal %s probability $%s(K,N)$ at $p=2/3$, continued (marks as in Table~\ref{tab:ext%s})." % (name, sym, obj)
            lab = ''
        tabs.append(r"\begin{table}[htbp]\centering\scriptsize" + "\n" + r"\hfill".join(block(obj, K) for K in pair) +
                    "\n" + r"\caption{%s}%s\end{table}" % (cap, lab))
grids = []
for g in V.get('grids', []):
    Ks = list(range(g['K'][0], g['K'][1] + 1)); Ns = list(range(g['N'][0], g['N'][1] + 1))
    rows = []
    for N in Ns:
        cells = []
        for K in Ks:
            x = T[(g['obj'], K, N)]
            cells.append(r"\makecell{$%d/%d$\\{\tiny %s\%%}}" % (x.numerator, x.denominator, f"{Decimal(x.numerator) * 100 / Decimal(x.denominator):.2f}"))
        rows.append(f"{N} & " + " & ".join(cells) + r"\\")
    grids.append(r"\begin{table}[htbp]\centering\scriptsize\setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.15}" + "\n" +
                 r"\begin{tabular}{r" + "c" * len(Ks) + r"}\toprule $N\backslash K$ & " + " & ".join(map(str, Ks)) + r"\\ \midrule" + "\n" +
                 "\n".join(rows) + "\n" + r"\bottomrule\end{tabular}" + "\n" + r"\caption{%s}\label{%s}\end{table}" % (g['caption'], g['label']))
body = "\n".join(grids + tabs)
open('gen_tables.tex', 'w').write(body if body else r"\noindent No table range is verified in this draft yet." + "\n")
app = []
for obj, name in (('R', 'ranking'), ('W', 'winner')):
    for K in range(2, 11):
        Ns = rng(obj, K)
        if not Ns or Ns[-1] <= 20: continue
        r0 = V['tables'][obj].get(str(K)); ex = [N for N in Ns if not (r0 and r0[0] <= N <= r0[1])]
        if ex:
            app.append(r"\subsection*{%s, $K=%d$, $N=%d..%d$ and $N=%s$}" % (name.capitalize(), K, r0[0], r0[1], ",".join(map(str, ex))))
        else:
            app.append(r"\subsection*{%s, $K=%d$, $N=%d..%d$}" % (name.capitalize(), K, Ns[0], Ns[-1]))
        app.append(r"{\scriptsize\begin{longtable}{r p{0.70\textwidth} l}\toprule $N$ & exact value & decimal\\ \midrule\endhead")
        for N in Ns:
            x = T[(obj, K, N)]
            app.append(f"{N} & ${brk(str(x.numerator))}\\,/\\,\\allowbreak{{}}{brk(str(x.denominator))}${kmark(obj, K, N)} & {dec(x, 12)}\\\\")
        app.append(r"\bottomrule\end{longtable}}")
open('gen_appendix.tex', 'w').write((r"\appendix\section{Full verified tables}\label{app:tables}" + "\n" + r"Every value below is verified optimal. Unmarked: kernel-checked (Theorems~\ref{thm:k2} and~\ref{thm:k3exact}; for $K=2$, the closed form of Theorem~\ref{thm:k2}, evaluated exactly); \textsuperscript{$\dagger$}: compiled evaluation (Theorem~\ref{thm:ext})." + "\n" + "\n".join(app)) if app else "")

# ---------- abstract
ab = [r"$K$ players of strictly ordered ability play $N$ games, one at a time, each pairing chosen after seeing all earlier results; the better player wins each game with probability $p$ (Friedman's case is $p=2/3$). After the last game we must name the full order (ranking) or the best player (winner)."]
vid = {t['id'] for t in thms if not t.get('pending')}
cl = []
if 'friedman' in vid or V.get('friedman_all'): cl.append(r"all 118 entries of Friedman's two tables are optimal")
elif 'friedmanR' in vid: cl.append(r"all 40 entries of Friedman's ranking table" + (r" and his winner entries for up to four players" if 'friedmanW' in vid else "") + " are optimal")
if 'k2' in vid: cl.append(r"for two players, best-of-$N$ is optimal for every $N$ and $p$")
if 'bound' in vid:
    c = r"for every $K$ the ranking success is at most $(2p)^N/K!$, that is $(4/3)^N/K!$ at $p=2/3$, with equality exactly when $N\le g(K)$, the largest number of games that never compare two players already ordered by earlier results"
    if 'gvalues' in vid: c += r", and $g(K)=1,2,4,6,9,11,14,18,21,24,28,31$ for $K=2,\dots,13$"
    cl.append(c)
if 'k3' in vid:
    cl.append(r"for three players the rule ``play the game that separates the most likely order from its closest rival'' is optimal for every $N$ and every $p>\frac12$"
              + (r", with an exact formula for every $N$ (for example $29792/59049\approx50.5\%$ with 9 games)" if 'k3exact' in vid else "")
              + (r", and every extra game strictly helps, for ranking and for the winner" if 'k3mono' in vid else ""))
if 'last' in vid or 'knockout' in vid:
    parts = []
    if 'last' in vid: parts.append(r"with one game left the best winner game is between the two players most likely to be best")
    if 'knockout' in vid: parts.append(r"a knockout first round costs exactly a factor $p$")
    cl.append(", and ".join(parts))
if 'liarlower' in vid:
    c = r"ranking $K$ players when an adversary may flip up to $e$ results takes at least $Ke+S(K)$ games, where $S(K)$ is the minimum number of comparisons for sorting"
    if {'liarK3', 'liarK4', 'liarK567', 'liarS'} <= vid: c += r", with equality for $K=3,\dots,8$"
    elif {'liarK3', 'liarK4'} <= vid: c += r", with equality for $K=3,4$"
    elif 'liarK3' in vid: c += r", with equality for $K=3$"
    cl.append(c)
if 'explimitR' in vid and 'explimitW' in vid:
    cl.append(r"for every $K$ and $p$ the optimal error decays at exactly the rate $e^{-N\C_{1/K}(p)}$, where $\C_a(p)=-\log(p^aq^{1-a}+p^{1-a}q^a)$, for ranking and for the winner, and simple explicit strategies that do not depend on $N$ or $p$ achieve it")
elif 'explower' in vid:
    cl.append(r"no schedule can make the error shrink faster than $e^{-N\C_{1/K}(p)}$ up to a subexponential factor, where $\C_a(p)=-\log(p^aq^{1-a}+p^{1-a}q^a)$")
if cl:
    ab.append(r"We prove, with every statement checked in the Lean proof assistant: " + "; ".join(cl) + ". Where a proof relies on a large finite computation evaluated by compiled code, we say so.")
else:
    ab.append(r"This draft states only results verified in the Lean proof assistant; none is confirmed yet, and results are added as their formal proofs are checked.")
open('gen_abstract.tex', 'w').write(" ".join(ab) + "\n")

# ---------- email
verified_ids = vid
L = []
if 'friedman' in verified_ids or V.get('friedman_all'): L.append("all 118 entries of your two tables are optimal.")
elif 'friedmanR' in verified_ids: L.append("all 40 entries of your ranking table are optimal.")
if 'k2' in verified_ids: L.append("2 players: best of N is optimal for every N and p.")
if 'bound' in verified_ids and 'gvalues' in verified_ids: L.append("ranking: success is at most (2p)^N/K!, attained exactly up to g(K) games (the most games that never compare two players already ordered by earlier results), g = 1, 2, 4, 6, 9, 11, 14, 18, 21, 24, 28, 31, 35, 39, 43, 47 for K = 2..17.")
elif 'bound' in verified_ids: L.append("ranking: success is at most (2p)^N/K!, with equality exactly up to g(K) games (the most games that can all stay informative).")
if 'k3' in verified_ids and 'k3exact' in verified_ids: L.append("3-player ranking is fully solved: one simple rule is optimal for every N and every p, with exact values for every N (one polynomial in p), e.g. 29792/59049 (about 50.5%) with 9 games.")
elif 'k3' in verified_ids: L.append("3-player ranking is fully solved: one simple rule is optimal for every N and every p.")
if 'k3mono' in verified_ids: L.append("for 3 players every extra game strictly helps, for ranking and for the winner.")
if 'liarlower' in verified_ids:
    if {'liarK3', 'liarK4', 'liarK567', 'liarS'} <= verified_ids:
        L.append("sorting K players against e upsets needs exactly K*e + S(K) games for K = 3..8 (3e+3, 4e+5, 5e+7, 6e+10, 7e+13, 8e+16) and at least K*e + S(K) for every K.")
    else:
        L.append("sorting K players against e upsets needs at least K*e + S(K) games.")
if 'explimitR' in verified_ids and 'explimitW' in verified_ids:
    L.append("error rate: for every K and p the optimal error decays at exactly the rate C_{1/K}(p) = -log(p^{1/K} q^{1-1/K} + p^{1-1/K} q^{1/K}), for both ranking and picking the winner, and simple explicit strategies achieve it.")
elif 'explower' in verified_ids:
    L.append("no schedule's error can shrink faster than exp(-N*C_{1/K}(p)) up to a subexponential factor, with C_a(p) = -log(p^a q^(1-a) + p^(1-a) q^a).")
email = ["to: erichfriedman68@gmail.com", "subject: math magic #33 (noisy tournaments): verified results", "", "hi erich,", "",
         "i worked on unsolved problem #33 (feb 2020, optimal noisy tournaments) with computer search, wrote up the proofs and checked every result in the lean proof assistant."]
email += L if L else ["[verified results go here]"]
email += ["pdf with the statements, proofs, lean references" + (" and verified tables" if (any(V['tables'][o] for o in 'RW') or V.get('grids')) else "") + ": [link or attachment]", "", "devanshi jain"]
open('email_to_friedman_v2.txt', 'w').write("\n".join(email) + "\n")

# ---------- figures (verified data only)
figs = {'front': [], 'model': [], 'plain': [], 'tables': []}
for f in V.get('figures', []):
    opt = r"width=%s\textwidth" % f.get('width', '0.95') + ((",trim=%s,clip" % f['trim']) if f.get('trim') else '')
    pos = 'h' if f.get('place') == 'front' else 'htbp'
    figs[f.get('place', 'model')].append(r"\begin{figure}[%s]\centering\includegraphics[%s]{%s}\caption{%s}\label{%s}\end{figure}" % (pos, opt, f['file'], f['caption'], f['label']))
for k, v in figs.items():
    open('gen_figures_%s.tex' % k, 'w').write("\n".join(v) + "\n")
print('theorems:', ids, '| table Ks:', {o: [K for K in range(2, 11) if rng(o, K)] for o in 'RW'})
