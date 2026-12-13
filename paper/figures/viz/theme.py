"""Math Magic house style (Erich Friedman's site): white/pastel backgrounds, flat bright fills, thin black outlines,
serif text, red for probabilities. Palette sampled from his diagram GIFs (0520, 0716) and his table cell colours (0220)."""
import matplotlib, matplotlib.pyplot as plt, numpy as np
import matplotlib.patheffects as pe
BG = '#ffffff'; PANEL = '#ffffff'
FG = '#000000'; INK = '#000000'; MUTED = '#555555'; DIM = '#999999'; GRID = '#e2e2e2'; WHITE = '#000000'   # 'WHITE' = highlight ink
CHIPTEXT = '#000000'; RED = '#cc0000'
# flat fills from his GIFs
FR = {'red': '#FF6666', 'orange': '#FFCC66', 'yellow': '#FFFF66', 'lime': '#CCFF66', 'sky': '#67CBE4', 'orchid': '#E0A5E0',
      'amber': '#F1AD30', 'green': '#A4E276'}
# his table cell colours
CELL = {'head': '#FFFFDD', 'green': '#EEFFEE', 'peach': '#FFDDCC', 'lavender': '#CBC3E3', 'grey': '#DDDDDD',
        'mint': '#DDFFDD', 'blue': '#DDDDFF', 'cream': '#FFEECC', 'pink': '#FFDDFF', 'cyan': '#DDFFFF'}
ORDER_COL = {'ABC': FR['red'], 'ACB': FR['orange'], 'CAB': FR['yellow'], 'CBA': FR['lime'], 'BCA': FR['sky'], 'BAC': FR['orchid']}
# line colours for K (bright but readable on white)
K_COL = {2: '#e8423f', 3: '#f39c12', 4: '#c9a400', 5: '#3fae49', 6: '#2f8fd8', 7: '#8e5cc4', 8: '#d9468f', 9: '#1fa99a', 10: '#7a5230'}
HILITE = '#000000'
CMAP = None
def setup(base=11):
    plt.rcParams.update({
        'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': base, 'axes.labelsize': base + 1,
        'axes.titlesize': base + 2, 'axes.titleweight': 'bold', 'xtick.labelsize': base, 'ytick.labelsize': base,
        'legend.fontsize': base - 0.5, 'axes.spines.top': False, 'axes.spines.right': False, 'axes.edgecolor': INK,
        'axes.labelcolor': INK, 'xtick.color': INK, 'ytick.color': INK, 'text.color': INK, 'axes.linewidth': 0.8,
        'figure.facecolor': BG, 'axes.facecolor': BG, 'savefig.facecolor': BG, 'pdf.fonttype': 42, 'ps.fonttype': 42,
        'legend.frameon': False, 'axes.titlelocation': 'left', 'axes.titlecolor': INK})
def glow_line(ax, x, y, color, lw=2.0, n=0, spread=0, alpha=0, **kw):   # flat: no glow
    return ax.plot(x, y, color=color, lw=lw, solid_capstyle='butt', **kw)
def glow_dot(ax, x, y, color, s=40, n=0, z=5):                           # flat disc, thin black outline
    ax.scatter([x], [y], s=s, color=color, edgecolor=INK, lw=0.7, zorder=z + 1, clip_on=False)
def text_halo(color=BG, w=3):
    return [pe.withStroke(linewidth=w, foreground='white')]
