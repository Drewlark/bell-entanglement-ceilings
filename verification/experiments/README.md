# Bell-experiment data for `notes/NOTE_bell_experiments.md`

Self-contained (numpy and matplotlib only). Run from anywhere: `python3 exclusion.py`. Times are for a recent laptop.

| File | Contents | Time |
|---|---|---|
| `bell_experiments.json` | The verified tables. Ten bipartite Bell tests: citation (arXiv, DOI), source URLs, reported statistic, published coincidence and setting-pair counts, setting generation, fresh-source counts $K$ (raw bits) and $K_{\text{dev}}$ (devices), and short verbatim quotes. Seven multipartite GHZ-type tests: inequality, value, fidelity, platform. Only numbers read in the sources are stored; everything derived is recomputed by the script. | – |
| `exclusion.py` | Recomputes every "computed (script)" number in the note: CHSH values from the coincidence tables (with i.i.d. errors for tests that report none), the noisy-access bias bounds $\beta \ge ((S-2)/2)^{1/K}$ and their general-channel variant (with a brute-force check of the erasure formula), projections to $K \le 256$, the setting-pair ratios (how much $Z$ may vary across the measured pairs) and a check, at each experiment's own angles, of whether a rotor-class normaliser can vary across its four pairs at all, the transport-decay bound per light-year, the normalised multipartite Bell values against two noise models of the reported fidelity, and a check that the three-party Mermin and Svetlichny operators see only the GHZ coherence. Writes the figure. | 1 s |
| `exclusion_noisy_access.png` | Per-source bias $\beta$ excluded by each experiment at its $K$, with the bounds a test at Storz's $S$ and at $2\sqrt2$ would give for $K$ up to 256. | – |
