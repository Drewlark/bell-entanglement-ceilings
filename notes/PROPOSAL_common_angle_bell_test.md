# Proposal: a Bell test that logs every setting pair

## What it tests

A class of superdeterministic laws in which the whole history, settings included, is weighted by positive local weights that are the same at both labs (the symmetric positive class of `NOTE_spacetime_action.md`). Mirror-symmetric local laws with positive weights are in this class when the mirror passes through a plane of sites (site reflection positivity; `NOTE_bell_experiments.md`, Section 3). In such a law the frequency of each setting pair is proportional to a normaliser $Z(x, y)$. A flat normaliser across every pair limits the class to $S \le 2$, so to violate Bell's inequality it must vary somewhere.

The test uses a Φ⁺-type state, or an explicit convention flipping one side's outcomes. With a singlet and the same weights at both labs, $W(x,+; x,+) = \sum_s M(x,+,s)^2 = 0$ would force $Z(x, x) = 0$: same-angle trials would never occur.

Every existing test uses two settings per side and logs four pairs. The class can keep those four pairs flat to $10^{-8}$ by moving its variation into pairs no such test logs: equal settings on both sides, and pairs of one side's own settings (`NOTE_bell_experiments.md`, Section 3; `verification/spacetime_action/eberhard_delta_z.py`). This test logs those pairs.

## Design

1. **One setting set for both labs.** Each lab draws its setting uniformly and freshly from the same set of $N$ angles. $N = 4$ is enough: the four canonical CHSH angles, shared by both sides. Equal-setting pairs are then logged, and because the class gives both labs the same weights, one side's own pairs appear as cross-side ones.
2. **A maximally entangled pair of the Φ⁺ type in every trial** (perfectly correlated at equal angles, or a singlet with one lab's outcomes relabelled by an explicit convention), on a heralded or deterministic platform (superconducting circuits, NV centres, trapped atoms). This closes the escape in which the normaliser varies only on the trials that carry a pair.
3. **Locality and detection loopholes closed.** Otherwise an ordinary local model explains the violation without any normaliser variation.

## Predictions

The prediction is a test of setting independence, which Bell tests already run, with a shared angle set and a specific direction and size.

- **Quantum mechanics**, and any law whose settings are independent of the hidden state: the two labs' settings are statistically independent. In particular, the fraction of trials in which both choose the same angle equals $\sum_i p_A(i)\,p_B(i)$, the product of their measured marginals, whatever the generators' small biases.
- **The symmetric positive class**, assuming the global measure samples the settings: the settings fail that test through excess coincidences. Write $f_{\text{eq}}$ for the observed fraction of equal-angle trials and $\hat p_A, \hat p_B$ for the measured marginals. Then

$$E = f_{\text{eq}} - \sum_i \hat p_A(i)\,\hat p_B(i)$$

is at least the certified value below, provided the measured marginals are within $\varepsilon$ of $\tfrac14$. The table is a maximally entangled pair with visibility $V$ (white noise) on the four shared canonical angles, so $S = 2\sqrt2\,V$. All values are verified in exact rational arithmetic (`verification/spacetime_action/allpairs_certificate.py`).

| $S$ | $2\sqrt2$ | 2.602 | 2.404 | 2.206 |
|---|---|---|---|---|
| $V$ | 1 | 0.92 | 0.85 | 0.78 |
| least $E$, marginals within 0.1% | +1.376% | +0.672% | +0.284% | +0.070% |
| least $E$, marginals within 1% | +1.336% | +0.632% | +0.245% | +0.030% |
| trials needed (0.1% case) | $4.9\times10^4$ | $2.0\times10^5$ | $1.1\times10^6$ | $1.9\times10^7$ |
| least spread $\Delta Z$ (max to min) | 9.17% (exact) | 4.93% | 2.20% | 0.56% |

**Why the marginals enter.** The class can lower $E$ only by making its own setting marginals uneven. Its setting frequencies are proportional to $Z$, so a heavier row raises $\sum_i p_A p_B$. Certifying $E$ therefore needs the measured marginals: with them within 0.1% of $\tfrac14$ the bound is the full contrast value, and unevenness of about 3% per angle would be needed to remove it at $S \approx 2.4$. That unevenness is itself visible: modern generators are characterised to about $10^{-4}$, and $10^6$ trials measure each marginal to about $4\times10^{-4}$. The bound assumes the generators are uniform to well below the effect; a generator bias of order $10^{-4}$ shifts it by a comparable, negligible amount.

**How the bound is certified.** With the setting frequencies equal to $Z(x, y)/T$, $E = A/T - \sum_x p_x^2$, where $A$ is the equal-angle weight and $p_x$ the row marginal. If $\lvert p_x - \tfrac14\rvert \le \varepsilon$ for every $x$, then $\sum_x p_x^2 \le \tfrac14 + 4\varepsilon^2$. So $E \ge A_{\min}(\varepsilon)/T - \tfrac14 - 4\varepsilon^2$, where $A_{\min}(\varepsilon)$ is a linear SDP with an exact dual certificate.

**Trials.** Under independence $E$ has spread $\sqrt{3/16}/\sqrt N$, the same as the raw equal-angle fraction, with no plug-in bias at this order (checked by simulation). One-sided 5σ with 97.7% power needs $N \gtrsim 9.2/E^2$. This is one statistic, so no look-elsewhere correction applies. The spread $\Delta Z$ is a second, weaker test; with a look-elsewhere correction over the 16 cells it needs about $2032/\Delta Z^2$ trials ($4.2\times10^6$ at $S = 2.404$).

The least-varying law puts all its excess on equal-angle pairs: every equal-angle pair about 10% more frequent than every unequal one at $V = 1$. Other laws may vary more and in other patterns, but with near-uniform marginals none escapes the certified excess of coincidences. With eight shared angles the least spread at $V = 1$ is at least 10.86% (certified), but the $N^2$ cells cost more trials than they gain.

If only the CHSH value is used, not the full table, a weaker bound holds for any table: $\Delta Z \ge 1.73\%$ at $2\sqrt2$, about $(S - 2)^2/32$ for small violations (Lean, `chsh_le_all_pairs`; `NOTE_bell_experiments.md`, Section 3).

## Feasibility

The test needs three things at once: a loophole-free experiment, a CHSH value of about 2.4 or more, and of order $10^6$ trials ($1.1\times10^6$ for the independence test at $S = 2.404$; $2.0\times10^5$ at $S = 2.602$). No existing experiment combines them. Storz et al. (2023) ran about $10^6$ trials on a loophole-free superconducting link, but at $S = 2.0747$, where $1.6\times10^9$ would be needed. The event-ready atom and NV tests (Rosenfeld 2017, Hensen 2015) reach $S$ = 2.2–2.4, but with $10^2$–$10^4$ trials. So the test is a requirement that no current platform meets, not a small upgrade of one. Drawing the settings from a common angle set costs nothing extra once such a platform exists. For a real experiment the SDP should be rerun on its measured table, since its noise need not be white.

The setting logs of high-rate photonic tests are already precise enough ($5.6\times10^{-4}$ across pairs in Giustina et al. 2015), but those tests use two settings per side, non-maximally entangled states and about one pair per 300 trials, so the prediction does not apply to them.

## What it cannot test

- **Strongly asymmetric laws.** If the two labs' weights differ by more than about 20% per latent state at $S \approx 2.4$ (41% at Tsirelson's bound), the certified signature can vanish, and explicit laws with no signature exist at 35% (60%). Below that the signature shrinks but survives: at 10% asymmetry the equal-angle excess is still at least +0.21% at $S \approx 2.4$ (numerical; `NOTE_bell_experiments.md`, Section 3).
- **Mirror laws whose coupling across the mirror is not completely positive.** If the coupling is reflection positive, such a law with flat setting frequencies reaches exactly Tsirelson's bound and no further (`NOTE_reflection_positivity.md`); without reflection positivity (a swap coupling across the cut, say) it reaches 4. Flat-normaliser laws such as a transport chain also escape. All of these can keep their setting frequencies flat.
- **Readings in which the settings are clamped** rather than sampled by the global measure: the setting frequencies then carry no information about $Z$.
- **Forward-in-time laws**, which are tested instead by the number and combination of fresh sources (`NOTE_bell_experiments.md`, Section 6).
