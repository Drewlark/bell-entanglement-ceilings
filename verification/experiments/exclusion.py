"""Derived bounds from the verified Bell-experiment table (bell_experiments.json).

Recomputes every number in notes/NOTE_bell_experiments.md that is marked "computed (script)":
  1. CHSH S from the published coincidence tables, with an i.i.d. binomial standard error
     (the cosmic tests report no error bar; this estimate is ours).
  2. Noisy access: the per-source bias beta a law needs, beta >= ((S-2)/2)^(1/K)
     (Lean: noisy_access_chsh_le, two_sided_noisy_access_le), and the general-channel
     variant from 2 + 4e(1-e) = S (symmetric erasure channels, checked here by brute force).
  3. Projections: what a test at Storz's S and at S = 2 sqrt 2 would force for K up to 256.
  4. Delta Z: setting-pair frequency ratios (how much Z may vary across the measured pairs), and whether the rotor
     class can vary Z across the four pairs at each experiment's own angles.
  5. Epsilon: per-light-year decay allowed by the cosmic tests, S(d) = 2 sqrt2 (1 - eps)^d.
  6. The figure exclusion_noisy_access.png.

Run:  python3 exclusion.py        (about 2 s; needs numpy and matplotlib)
"""
import itertools
import json
import math
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = json.load(open(os.path.join(HERE, "bell_experiments.json"), encoding="utf-8"))
EXP = {e["id"]: e for e in DATA["bipartite"]}
TSIRELSON = 2 * math.sqrt(2)
Z_FLOOR = DATA["model_inputs"]["Z_ratio_floor_symmetric"]
PAIRS = ("a1b1", "a1b2", "a2b1", "a2b2")


def hr(title):
    print("\n" + "=" * 100 + "\n" + title + "\n" + "=" * 100)


# ---------------------------------------------------------------- 1. S from coincidence tables
def chsh_from_table(tab, sign):
    """Return (S, iid sigma, per-pair trial counts). sign: dict pair -> +1/-1 coefficient."""
    s, var, n = 0.0, 0.0, {}
    for p in PAIRS:
        npp, npm, nmp, nmm = tab[p]
        N = npp + npm + nmp + nmm
        E = (npp + nmm - npm - nmp) / N
        s += sign[p] * E
        var += (1 - E * E) / N
        n[p] = N
    return abs(s), math.sqrt(var), n


SIGN_ABS = {"a1b1": 1, "a1b2": 1, "a2b1": 1, "a2b2": -1}       # S = |E11 + E12 + E21 - E22|
SIGN_STORZ = {"a1b1": 1, "a1b2": -1, "a2b1": 1, "a2b2": 1}     # S = E00 - E01 + E10 + E11

hr("1. CHSH S recomputed from published coincidence tables (i.i.d. sigma is ours, not the authors')")
S_TABLE = {}
for eid, run, sign in [("handsteiner2017", "run 1", SIGN_ABS), ("handsteiner2017", "run 2", SIGN_ABS),
                       ("rauch2018", "pair 1", SIGN_ABS), ("rauch2018", "pair 2", SIGN_ABS),
                       ("storz2023", "final", SIGN_STORZ)]:
    S, sig, n = chsh_from_table(EXP[eid]["coincidences"][run], sign)
    reported = [v for v in EXP[eid]["statistic"]["values"]]
    rep = reported[0]["value"] if eid == "storz2023" else [v["value"] for v in reported if v["label"] == run][0]
    S_TABLE[(eid, run)] = (S, sig, n)
    print(f"{EXP[eid]['label']:<18} {run:<7} N = {sum(n.values()):>9,}  S = {S:.4f}  (reported {rep})"
          f"  iid sigma = {sig:.4f}  S - 3 sigma = {S - 3 * sig:.4f}")
assert abs(S_TABLE[("storz2023", "final")][0] - 2.0747) < 5e-5
assert abs(S_TABLE[("rauch2018", "pair 1")][0] - 2.6457) < 5e-5
assert abs(S_TABLE[("handsteiner2017", "run 1")][0] - 2.425) < 5e-4
print("Storz iid sigma vs reported 0.0033:", f"{S_TABLE[('storz2023', 'final')][1]:.4f}")


# ---------------------------------------------------------------- 2. noisy access
def beta_bsc(S, K):
    """Smallest equal per-source bias allowing CHSH value S through K XORed fresh sources (BSC)."""
    if S <= 2 or K < 1:
        return None
    return ((S - 2) / 2) ** (1.0 / K)


def beta_general(S, K):
    """Same with general private channels (erasure worst case), symmetric sides: 2 + 4e(1-e) = S."""
    if S <= 2 or K < 1 or S > 3:
        return None
    e = (1 - math.sqrt(3 - S)) / 2
    return e ** (1.0 / K)


def erasure_two_sided_max(e):
    """Brute force: max CHSH over deterministic local strategies when each side sees the other's
    setting through a private erasure channel that reveals it with probability e."""
    seen_vals = (0, 1, 2)                                   # 2 = erased
    strats = list(itertools.product((1, -1), repeat=6))     # outcome for (own setting, seen value)
    def p_seen(true, seen):
        return e if seen == true else ((1 - e) if seen == 2 else 0.0)
    # precompute averaged outcome u[strategy][own][other true setting]
    avg = np.array([[[sum(p_seen(t, s) * st[3 * own + s] for s in seen_vals) for t in (0, 1)]
                     for own in (0, 1)] for st in strats])
    best = -9.0
    for ua in avg:
        # CHSH sign -1 at (1,1); Bob's averaged outcome vb[own y][Alice's x]
        tot = np.einsum("xy,sxy->s", np.array([[1, 1], [1, -1]]) * ua, avg.transpose(0, 2, 1))
        best = max(best, tot.max())
    return best


hr("2. Noisy access: required per-source bias beta (central S, S - 2 sigma, S - 3 sigma)")
print("Class: the law predicts each fresh source of the far setting with bias beta, errors private and")
print("independent across sources. BSC bound S <= 2 + 2 beta^K is Lean; general channels are numerical.\n")
rows = []
def add_row(label, S, sigma, K, Kdev, sigma_src):
    r = {"label": label, "S": S, "sigma": sigma, "K": K, "Kdev": Kdev, "sigma_src": sigma_src,
         "c": beta_bsc(S, K),
         "m2": beta_bsc(S - 2 * sigma, K) if sigma is not None else None,
         "m3": beta_bsc(S - 3 * sigma, K) if sigma is not None else None,
         "gen": beta_general(S, K),
         "dev_c": beta_bsc(S, Kdev) if Kdev != K else None,
         "dev_m2": beta_bsc(S - 2 * sigma, Kdev) if (Kdev != K and sigma is not None) else None}
    rows.append(r)
    return r

s_storz = S_TABLE[("storz2023", "final")]
add_row("Storz 2023", 2.0747, 0.0033, 8, 8, "reported")
add_row("Hensen 2015", 2.42, 0.20, 32, 1, "reported")
add_row("Hensen 2016 (run 2)", 2.35, 0.18, 32, 1, "reported")
add_row("Hensen 2015+2016 combined", 2.38, 0.136, 32, 1, "reported")
add_row("Rauch 2018 pair 1", 2.6457, S_TABLE[("rauch2018", "pair 1")][1], 1, 1, "iid (ours)")
add_row("Rauch 2018 pair 2", 2.6281, S_TABLE[("rauch2018", "pair 2")][1], 1, 1, "iid (ours)")
add_row("Handsteiner 2017 run 2", 2.502, S_TABLE[("handsteiner2017", "run 2")][1], 1, 1, "iid (ours)")
add_row("Handsteiner 2017 run 1", 2.425, S_TABLE[("handsteiner2017", "run 1")][1], 1, 1, "iid (ours)")
add_row("Rosenfeld 2017", 2.221, 0.033, 1, 1, "reported")
f = lambda x: "  --  " if x is None else f"{x:.3f}"
print(f"{'experiment':<28}{'S':>8}{'sigma':>8} {'(src)':<11}{'K':>4}{'b(S)':>8}{'b(-2s)':>8}{'b(-3s)':>8}"
      f"{'gen.ch':>8}{'Kdev':>6}{'b_dev(S)':>10}{'b_dev(-2s)':>11}")
for r in rows:
    print(f"{r['label']:<28}{r['S']:>8.4f}{r['sigma']:>8.4f} {r['sigma_src']:<11}{r['K']:>4}{f(r['c']):>8}"
          f"{f(r['m2']):>8}{f(r['m3']):>8}{f(r['gen']):>8}{r['Kdev']:>6}{f(r['dev_c']):>10}{f(r['dev_m2']):>11}")
print("\nNo noisy-access bound (no S reported): Giustina 2015 (K = 4), Shalm 2015 (K = 6), Li 2018 (K = 1).")
print("No noisy-access bound (K_fresh = 0, settings not fresh): BIG Bell Test 2018, e.g. ETHZ S = 2.3066.")
print("Success probability (1 + beta)/2 at the Storz bound:", f"{(1 + rows[0]['c']) / 2:.3f}",
      " | at the Hensen-combined central bound:", f"{(1 + rows[3]['c']) / 2:.3f}")

e_storz = (1 - math.sqrt(3 - 2.0747)) / 2
bf = erasure_two_sided_max(e_storz)
print(f"\nErasure-channel check at e = {e_storz:.5f}: brute-force max S = {bf:.6f}, 2 + 4e(1-e) = "
      f"{2 + 4 * e_storz * (1 - e_storz):.6f}")
assert abs(bf - (2 + 4 * e_storz * (1 - e_storz))) < 1e-9
for e in (0.05, 0.2, 0.4):
    assert abs(erasure_two_sided_max(e) - (2 + 4 * e * (1 - e))) < 1e-9
print("Erasure formula 2 + 4e(1-e) confirmed by brute force at e = 0.05, 0.2, 0.4 and at Storz's e.")

# RNG certification on the same scale (excess predictability eps: P(guess) <= (1 + eps)/2)
qes = EXP["storz2023"]["settings"]["qes_excess_predictability"]
print(f"\nStorz per-QES certified excess predictability: {min(qes['A'] + qes['B']):.3f} - "
      f"{max(qes['A'] + qes['B']):.3f}; products of rounded table entries "
      f"{math.prod(qes['A']):.3e} (A), {math.prod(qes['B']):.3e} (B); stated {qes['stated_products']['A']:.3e}, "
      f"{qes['stated_products']['B']:.3e}")

hr("3. Projections: beta forced by a test with K fresh XORed sources")
Ks = [1, 2, 4, 8, 16, 32, 64, 128, 256]
print(f"{'K':>5}" + "".join(f"{k:>8}" for k in Ks))
for name, S in [("S = 2.0747 (Storz), BSC", 2.0747), ("S = 2.0747, general channels", None),
                ("S = 2 sqrt 2, BSC", TSIRELSON)]:
    vals = [beta_bsc(S, k) if S else beta_general(2.0747, k) for k in Ks]
    print(f"{name}\n{'':>5}" + "".join(f"{v:>8.4f}" for v in vals))
print("\nExisting S with more fresh raw bits per setting (same RNG type, longer XOR):")
for lab, S, sig, K in [("Rosenfeld 2017 S at K = 13 (time budget stated in the paper)", 2.221, 0.033, 13),
                       ("Storz 2023 S at K = 32", 2.0747, 0.0033, 32),
                       ("Storz 2023 S at K = 128", 2.0747, 0.0033, 128)]:
    print(f"  {lab:<62} beta >= {beta_bsc(S, K):.3f} (central), {beta_bsc(S - 3 * sig, K):.3f} (S - 3 sigma)")


# ---------------------------------------------------------------- 4. Delta Z
def pair_counts(e):
    spc = e.get("setting_pair_counts")
    if spc is None:
        return None
    if "counts" in spc:
        return spc["counts"]
    if "outcome_table_rows" in spc:
        return {p: sum(spc["outcome_table_rows"][p]) for p in PAIRS}
    if spc.get("from") == "coincidences.final":
        return {p: sum(e["coincidences"]["final"][p]) for p in PAIRS}
    return None


hr("4. Delta Z: setting-pair frequencies (assumption: P(x, y) proportional to Z(x, y))")
print(f"Symmetric positive-weight models on a 16-angle grid need Z_min/Z_max <= {Z_FLOOR}; that floor is over\n"
      f"continuous angles, not over the four pairs an experiment measures (see the angle check below).\n")
print(f"{'experiment / trial set':<44}{'N':>15}{'max|f-1/4|':>12}{'ratio':>9}{'3s low':>9}"
      f"{'1-ratio(3s)':>12}")
dz = {}
def dz_row(label, c):
    vals = np.array([c[p] for p in PAIRS], dtype=float)
    N = vals.sum()
    fr = vals / N
    r = vals.min() / vals.max()
    sig = r * math.sqrt(1 / vals.min() + 1 / vals.max())
    low = r - 3 * sig
    var3 = 1 - low
    dz[label] = dict(N=N, dev=np.abs(fr - 0.25).max(), r=r, low=low, var3=var3)
    print(f"{label:<44}{int(N):>15,}{np.abs(fr - 0.25).max():>12.2e}{r:>9.5f}{low:>9.5f}{var3:>12.2e}")

for eid in ["giustina2015", "shalm2015", "storz2023", "li2018", "hensen2015", "hensen2016", "bigbell2018"]:
    c = pair_counts(EXP[eid])
    dz_row("BIG Bell Test 2018, NIST (human-bit trials)" if eid == "bigbell2018" else f"{EXP[eid]['label']} ({'Bell trials' if eid.startswith('hensen') else 'trials'})", c)
    allrec = EXP[eid]["setting_pair_counts"].get("all_recorded")
    if allrec:
        dz_row(f"{EXP[eid]['label']} (all recorded settings)", allrec)
for eid, run in [("rauch2018", "pair 1"), ("handsteiner2017", "run 1")]:
    dz_row(f"{EXP[eid]['label']} {run} (coincidences)", S_TABLE[(eid, run)][2])
print("\n1-ratio(3s): the largest variation of Z across the measured pairs that the log allows at 3 sigma.")

# In the rotor class Z(x, y) = sum_theta w(theta - x) w(theta - y) with w(theta + pi) = w(theta): Z depends only on
# Delta = x - y (rotor, i.e. Bloch-sphere, angle), is even, and has period pi. Fold each measured pair's Delta into
# [0, 90] degrees; if the four folded values coincide, Z is identical across the pairs and the log cannot see it.
# Angles are verified from the sources (polariser angles are doubled to rotor angles).
ANGLES = {
    "Storz 2023": dict(kind="rotor", a=[0.0, 90.0], b=[-45.0, 45.0],
                       src="SI: final Bell test at fixed offset angle theta = -pi/4 (canonical CHSH)"),
    "Rosenfeld 2017": dict(kind="rotor", a=[0.0, 90.0], b=[-45.0, 45.0],
                           src="main text: alpha = 0, alpha' = 90, beta = -45, beta' = 45 degrees"),
    "Giustina 2015": dict(kind="polariser", a=[94.4, 62.4], b=[-6.5, 25.5],
                          src="main text: a1 = 94.4, a2 = 62.4, b1 = -6.5, b2 = 25.5 degrees; non-maximally entangled"),
    "Li 2018": dict(kind="polariser", a=[-83.5, -119.38], b=[6.5, -29.38],
                    src="supplement: A1 = -83.5, A2 = -119.38, B1 = 6.5, B2 = -29.38 degrees; non-maximally entangled"),
}
def folded(d):
    d = d % 180.0
    return min(d, 180.0 - d)
print("\nRotor-class check at each experiment's own angles (folded |Delta| in degrees for the four pairs):")
for lab, a in ANGLES.items():
    k = 2.0 if a["kind"] == "polariser" else 1.0
    fold = [round(folded(k * (x - y)), 2) for x in a["a"] for y in a["b"]]
    blind = len(set(fold)) == 1
    print(f"  {lab:<16} {fold}  ->  {'identical: Z invisible in the setting log' if blind else 'distinct'}   ({a['src']})")
print("Distinct values occur only in the Eberhard-type tests, which use non-maximally entangled states; the rotor class\n"
      "targets cos(Delta) for a maximally entangled pair, so its Z prediction at those angles and states is not computed.")


# ---------------------------------------------------------------- 5. epsilon
hr("5. Epsilon: per-light-year decay for transport-type models, S(d) = 2 sqrt2 (1 - eps)^d")
LY = DATA["model_inputs"]["light_year_m"]
LP = DATA["model_inputs"]["planck_length_m"]
eps_rows = []
for eid, run in [("rauch2018", "pair 1"), ("rauch2018", "pair 2"), ("handsteiner2017", "run 2"),
                 ("handsteiner2017", "run 1")]:
    S, sig, _ = S_TABLE[(eid, run)]
    sets = EXP[eid]["settings"]
    if "lookback_gyr" in sets:
        d = min(sets["lookback_gyr"][run].values()) * 1e9
    else:
        d = min(sets["lookback_years"][run])
    eps_c = -math.log1p(S / TSIRELSON - 1) / d
    eps_3 = -math.log1p((S - 3 * sig) / TSIRELSON - 1) / d
    eps_rows.append((EXP[eid]["label"], run, S, d, eps_c, eps_3))
    print(f"{EXP[eid]['label']:<18}{run:<8} S = {S:.4f}  d >= {d:.4g} ly  eps <= {eps_c:.3e} /ly (central), "
          f"{eps_3:.3e} /ly (S - 3 sigma iid)")
steps_per_ly = LY / LP
print(f"Planck steps per light-year: {steps_per_ly:.3e}; Rauch pair 1 central bound per Planck step: "
      f"{eps_rows[0][4] / steps_per_ly:.2e}")
mixed = -math.log(2.63 / TSIRELSON) / 7.78e9
print(f"(For comparison: S = 2.63 with d = 7.78 Gly, which mixes pair 2's S with pair 1's distance, gives "
      f"{mixed:.2e} /ly, a weaker bound than pair 1's own.)")


# ---------------------------------------------------------------- 5b. multipartite
hr("5b. Multipartite tests: normalised Bell value against two noise models of the reported fidelity")
print("ratio = value / quantum maximum; dephasing: 2F - 1; white noise: (2^n F - 1)/(2^n - 1)\n")
print(f"{'test':<16}{'n':>3} {'inequality':<44}{'value':>12}{'ratio':>8}{'above LB':>10}"
      f"{'F':>7}{'2F-1':>8}{'white':>8}  closer")
for m in DATA["multipartite"]:
    F = m["fidelity"]["value"]
    for t in m["tests"]:
        n = t.get("n", m["n"])
        ratio = t["value"] / t["quantum_max"]
        above = t["value"] / t["local_bound"] - 1
        val = f"{t['value']}" + (f"±{t['sigma']}" if t["sigma"] is not None else "")
        if m["id"] == "barreiro2013" and n != 6:
            print(f"{m['label']:<16}{n:>3} {t['inequality'][:43]:<44}{val:>12}{ratio:>8.3f}{above:>9.1%}"
                  f"{'(no F for this n)':>23}")
            continue
        deph, white = 2 * F - 1, (2 ** n * F - 1) / (2 ** n - 1)
        closer = "white noise" if abs(ratio - white) < abs(ratio - deph) else "dephasing"
        if m["id"] == "zhao2003":
            closer += " (F not independent of value)"
        print(f"{m['label']:<16}{n:>3} {t['inequality'][:43]:<44}{val:>12}{ratio:>8.3f}{above:>9.1%}"
              f"{F:>7.3f}{deph:>8.3f}{white:>8.3f}  {closer}"
              + (f"; implied P = 2F - ratio = {2 * F - ratio:.3f}" if n == 3 else ""))

# n = 3: at optimal settings the Mermin and Svetlichny operators only couple |000> and |111>, so on one state
# the normalised value is 2 Re rho_{000,111} = 2F - P, with P the population of |000> and |111>.
PX = np.array([[0, 1], [1, 0]], complex)
PY = np.array([[0, -1j], [1j, 0]], complex)
def kron3(a, b, c):
    return np.kron(np.kron(a, b), c)
def eq(p):
    return math.cos(p) * PX + math.sin(p) * PY
mermin = kron3(PX, PX, PX) - kron3(PX, PY, PY) - kron3(PY, PX, PY) - kron3(PY, PY, PX)
sv_sign = {(0, 0, 0): 1, (0, 0, 1): 1, (0, 1, 0): 1, (0, 1, 1): -1,
           (1, 0, 0): 1, (1, 0, 1): -1, (1, 1, 0): -1, (1, 1, 1): -1}
a_, b_, c_ = (0, math.pi / 2), (0, math.pi / 2), (7 * math.pi / 4, math.pi / 4)
svet = sum(v * kron3(eq(a_[i]), eq(b_[j]), eq(c_[k])) for (i, j, k), v in sv_sign.items())
for name, op, qmax in [("Mermin", mermin, 4.0), ("Svetlichny", svet, 4 * math.sqrt(2))]:
    off = op.copy()
    off[0, 7] = off[7, 0] = 0
    assert abs(abs(op[0, 7]) - qmax) < 1e-12 and np.abs(off).max() < 1e-12
print("\nChecked: at optimal settings the n = 3 Mermin and Svetlichny operators equal "
      "(quantum max) x (|000><111| + h.c.) (other entries < 1e-12),\nso value / quantum max = 2 Re rho_{000,111} = 2F - P on the measured state.")


# ---------------------------------------------------------------- 6. figure
hr("6. Figure")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

INK, INK2, GRID, AXIS, BLUE = "#191919", "#666666", "#e7e7e7", "#c2c2c2", "#257de0"
plt.rcParams.update({"font.family": "sans-serif",
                     "font.sans-serif": ["Helvetica Neue", "Helvetica", "Arial", "DejaVu Sans"],
                     "font.size": 9.5, "text.color": INK, "mathtext.fontset": "dejavusans", "axes.labelcolor": INK2,
                     "xtick.color": INK2, "ytick.color": INK2})
fig, ax = plt.subplots(figsize=(8.6, 5.6), dpi=200)
fig.subplots_adjust(left=0.09, right=0.97, top=0.86, bottom=0.21)
ax.set_xscale("log", base=2)
ax.set_xlim(0.085, 330)
ax.set_ylim(0, 1.0)
ax.set_xticks([1, 2, 4, 8, 16, 32, 64, 128, 256])
ax.set_xticklabels(["1", "2", "4", "8", "16", "32", "64", "128", "256"])
ax.minorticks_off()
ax.set_yticks(np.arange(0, 1.01, 0.2))
ax.grid(True, color=GRID, lw=0.8, zorder=0)
for side in ("top", "right"):
    ax.spines[side].set_visible(False)
for side in ("left", "bottom"):
    ax.spines[side].set_color(AXIS)
ax.spines["bottom"].set_bounds(1, 256)
ax.spines["left"].set_visible(False)
ax.tick_params(length=0)
ax.set_xlabel("K, fresh sources XORed into each setting (log scale)")
ax.set_ylabel("β, per-source prediction bias")

# projections
Kc = np.logspace(0, 8, 400, base=2)
for S, ls, lab in [(2.0747, (0, (6, 4)), "a test at Storz's S = 2.0747, any K"),
                   (TSIRELSON, (0, (1.5, 2.5)), "a test at S = 2√2, any K")]:
    ax.plot(Kc, ((S - 2) / 2) ** (1 / Kc), color=INK2, lw=1.5, ls=ls, zorder=2, label=lab)

# excluded regions (wash) and markers
points = [  # label, K, central, -2 sigma (reported sigma only), text placement
    ("Storz 2023", 8, rows[0]["c"], rows[0]["m2"], (9.4, 0.55, "left")),
    ("Hensen 2015 + 2016", 32, rows[3]["c"], rows[3]["m2"], (37, 0.76, "left")),
    ("Rauch 2018", 1, rows[4]["c"], None, (0.86, rows[4]["c"], "right")),
    ("Handsteiner 2017", 1, rows[6]["c"], None, (0.86, rows[6]["c"], "right")),
    ("Rosenfeld 2017", 1, rows[8]["c"], rows[8]["m2"], (0.86, rows[8]["c"], "right")),
]
top = {}
for _, K, c, _, _ in points:
    top[K] = max(top.get(K, 0), c)
for K, c in top.items():
    ax.fill_between([K / 1.07, K * 1.07], 0, c, color=BLUE, alpha=0.13, lw=0, zorder=1)
for lab, K, c, m2, (tx, ty, ha) in points:
    if m2 is not None:
        ax.plot([K, K], [m2, c], color=BLUE, lw=1.5, solid_capstyle="round", zorder=3)
        ax.plot([K / 1.05, K * 1.05], [m2, m2], color=BLUE, lw=1.5, solid_capstyle="round", zorder=3)
    ax.plot([K], [c], "o", ms=7.5, mfc=BLUE, mec="white", mew=1.6, zorder=4)
    txt = f"{lab}\nβ ≥ {c:.3f}" if K > 1 else f"{lab}  β ≥ {c:.3f}"
    ax.text(tx, ty, txt, ha=ha, va="center", fontsize=8.8, color=INK, zorder=5,
            bbox=dict(fc="white", ec="none", pad=1.0))
# Hensen read with devices instead of raw bits
hd = rows[3]["dev_c"]
ax.plot([1], [hd], "o", ms=7.5, mfc="white", mec=BLUE, mew=1.6, zorder=4)
ax.text(0.86, hd, f"Hensen (K = devices)  β ≥ {hd:.3f}", ha="right", va="center", fontsize=8.8, color=INK,
        zorder=5, bbox=dict(fc="white", ec="none", pad=1.0))

fig.text(0.09, 0.955, "Noisy-access laws: per-source bias β already excluded by Bell tests",
         fontsize=12, weight="semibold", color=INK)
fig.text(0.09, 0.915, r"Shaded: β excluded at each experiment's K ($S \leq 2 + 2\beta^{K}$, central S). "
         "Dashed: β excluded by a future test with K fresh XORed sources.", fontsize=9, color=INK2)
handles = [Line2D([], [], marker="o", ls="", ms=7.5, mfc=BLUE, mec="white", mew=1.6,
                  label="bound at the reported central S"),
           Line2D([], [], color=BLUE, lw=1.5, label="bound at S − 2σ (reported σ)"),
           Line2D([], [], marker="o", ls="", ms=7.5, mfc="white", mec=BLUE, mew=1.6,
                  label="Hensen with K counted as devices (1)"),
           Patch(fc=BLUE, alpha=0.13, label="excluded region"),
           Line2D([], [], color=INK2, lw=1.5, ls=(0, (6, 4)), label="future test at S = 2.0747"),
           Line2D([], [], color=INK2, lw=1.5, ls=(0, (1.5, 2.5)), label="future test at S = 2√2")]
fig.legend(handles=handles, loc="lower center", ncol=3, frameon=False, fontsize=8.6,
           bbox_to_anchor=(0.53, 0.015), handlelength=2.2, columnspacing=1.6)
out = os.path.join(HERE, "exclusion_noisy_access.png")
fig.savefig(out, facecolor="white")
print("wrote", out)
