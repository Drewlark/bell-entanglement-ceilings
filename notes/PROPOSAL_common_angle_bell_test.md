# Proposal: a Bell test that logs every setting pair

## What it tests

A class of superdeterministic laws in which the whole history, settings included, is weighted by positive local weights that are the same at both labs (the symmetric positive class of `NOTE_spacetime_action.md`). In such a law the frequency of each setting pair is proportional to a normaliser $Z(x, y)$. A flat normaliser across every pair limits the class to $S \le 2$, so to violate Bell's inequality it must vary somewhere.

Every existing test uses two settings per side and logs four pairs. The class can keep those four pairs flat to $10^{-8}$ by moving its variation into pairs no such test logs: equal settings on both sides, and pairs of one side's own settings (`NOTE_bell_experiments.md`, Section 3; `verification/spacetime_action/eberhard_delta_z.py`). This test logs those pairs.

## Design

1. **One setting set for both labs.** Each lab draws its setting uniformly and freshly from the same set of $N$ angles. $N = 4$ is enough: the four canonical CHSH angles, shared by both sides. Equal-setting pairs are then logged, and because the class gives both labs the same weights, one side's own pairs appear as cross-side ones.
2. **A maximally entangled pair in every trial**, on a heralded or deterministic platform (superconducting circuits, NV centres, trapped atoms). This closes the escape in which the normaliser varies only on the trials that carry a pair.
3. **Locality and detection loopholes closed.** Otherwise an ordinary local model explains the violation without any normaliser variation.

## Predictions

- **Quantum mechanics**, and any law whose settings are independent of the hidden state: the $N^2$ setting-pair frequencies are flat up to sampling error.
- **The symmetric positive class**, assuming the global measure samples the settings: to reproduce the full table on every pair, the setting-pair frequencies must vary by at least $\Delta Z$ (computed (script), `verification/spacetime_action/allpairs_sdp.py`). The table is a maximally entangled pair with visibility $V$ (white noise) on the four shared canonical angles, and $S = 2\sqrt2\,V$. At $V = 1$ the value is exact; below it, a certified lower bound.

| $S$ | $2\sqrt2$ | 2.6 | 2.4 | 2.2 | 2.0747 |
|---|---|---|---|---|---|
| $V$ | 1 | 0.919 | 0.849 | 0.778 | 0.734 |
| least $\Delta Z$ | 9.17% (exact) | 4.89% | 2.15% | 0.52% | 0.071% |
| trials needed, $N = 4$ | $9.5\times10^4$ | $3.4\times10^5$ | $1.7\times10^6$ | $2.9\times10^7$ | $1.6\times10^9$ |

"Trials needed" is for a 5σ separation of the rarest and most common pair, $N_{\text{trials}} \gtrsim 50\,N^2/\Delta Z^2$ (computed). The prediction has a shape as well as a size: at $V = 1$ the least-varying law makes every equal-angle pair about 10% more frequent than every unequal pair. With eight shared angles the least variation at $V = 1$ is at least 10.86% (certified), but the $N^2$ cells cost more trials than they gain.

If only the CHSH value is used, not the full table, a weaker bound holds for any table: $\Delta Z \ge 1.73\%$ at $2\sqrt2$, about $(S - 2)^2/32$ for small violations (Lean, `chsh_le_all_pairs`; `NOTE_bell_experiments.md`, Section 3).

## Feasibility

The test needs a large $S$ in a loophole-free experiment, with enough trials to resolve the pair frequencies. At $S \approx 2.4$ about $1.7\times10^6$ trials decide it; at $S \approx 2.6$, about $3\times10^5$. Storz et al. (2023) ran $2^{20} \approx 10^6$ trials on a loophole-free superconducting link, but at $S = 2.0747$, where $1.6\times10^9$ would be needed. Raising that link's $S$ to about 2.4 at a similar number of trials would make the test decisive. The event-ready tests (Hensen 2015, Rosenfeld 2017) reached $S$ = 2.2–2.4 but with hundreds to thousands of trials. Drawing the settings from a common angle set costs nothing extra. For a real experiment the SDP should be rerun on its measured table, since its noise need not be white.

The setting logs of high-rate photonic tests are already precise enough ($5.6\times10^{-4}$ across pairs in Giustina et al. 2015), but those tests use two settings per side, non-maximally entangled states and about one pair per 300 trials, so the prediction does not apply to them.

## What it cannot test

- **Asymmetric laws**, with different weights at the two labs, and flat-normaliser laws such as a transport chain: their setting frequencies are flat by construction.
- **Readings in which the settings are clamped** rather than sampled by the global measure: the setting frequencies then carry no information about $Z$.
- **Forward-in-time laws**, which are tested instead by the number and combination of fresh sources (`NOTE_bell_experiments.md`, Section 6).
