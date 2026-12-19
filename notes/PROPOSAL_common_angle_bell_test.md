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
- **The symmetric positive class**, assuming the global measure samples the settings: the frequencies vary by at least $\Delta Z(S)$ across the pairs, where $S$ is the CHSH value on the canonical quadruple (certified and checked in Lean, `chsh_le_all_pairs`; `NOTE_bell_experiments.md`, Section 3):

| $S$ | $2\sqrt2$ | 2.6 | 2.4 | 2.2 | 2.0747 |
|---|---|---|---|---|---|
| certified $\Delta Z$ | 1.73% | 0.96% | 0.45% | 0.12% | $1.7\times10^{-4}$ |
| trials needed, $N = 4$ | $2.7\times10^6$ | $8.6\times10^6$ | $3.9\times10^7$ | $5.7\times10^8$ | $2.7\times10^{10}$ |
| trials needed, $N = 8$ | $1.1\times10^7$ | $3.4\times10^7$ | $1.6\times10^8$ | $2.3\times10^9$ | $1.1\times10^{11}$ |

"Trials needed" is for a 5σ separation of the rarest and most common pair, $N_{\text{trials}} \gtrsim 50\,N^2/\Delta Z^2$ (computed). The flattest law of the class known to reach $2\sqrt2$ varies by about 11%, so the certified figures are the cautious end; at the optimiser's values the test would be about 40 times cheaper.

## Feasibility

The test turns on reaching a large $S$ in a loophole-free experiment with many trials, because the certified prediction falls as $(S - 2)^2/32$. The existing loophole-free tests do not reach that regime: Storz et al. (2023) ran $2^{20}$ trials at $S = 2.0747$, which would need about $3\times10^{10}$; the event-ready tests (Hensen 2015, Rosenfeld 2017) reached $S$ = 2.2–2.4 but with hundreds to thousands of trials. A superconducting loophole-free link with $S$ raised to about 2.4 and $10^8$ trials, or $S \approx 2.6$ with $10^7$, would make the test decisive at the certified level. Changing the setting generators to draw from a common angle set costs nothing extra.

The setting logs of high-rate photonic tests are already precise enough ($5.6\times10^{-4}$ across pairs in Giustina et al. 2015), but those tests use two settings per side, non-maximally entangled states and about one pair per 300 trials, so the certified prediction does not apply to them.

## What it cannot test

- **Asymmetric laws**, with different weights at the two labs, and flat-normaliser laws such as a transport chain: their setting frequencies are flat by construction.
- **Readings in which the settings are clamped** rather than sampled by the global measure: the setting frequencies then carry no information about $Z$.
- **Forward-in-time laws**, which are tested instead by the number and combination of fresh sources (`NOTE_bell_experiments.md`, Section 6).
