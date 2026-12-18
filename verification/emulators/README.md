# Reproduction scripts for `notes/NOTE_emulators.md`

Self-contained (numpy and scipy only). Run from anywhere: `python3 <script>.py`. Times are for a recent laptop.

| Script | Reproduces | Time |
|---|---|---|
| `budget.py` | The least correlation budget $I_{\min}(S)$ (class B): the closed form, the certified minimum and its lower bound agree to $10^{-15}$ at nine values of $S$ from 2.07 to 3.5. A deterministic emulator built from the optimal model gives $S = 2.826 \pm 0.003$; with independent settings it gives $1.997 \pm 0.004$. | 2 s |
| `hot_start.py` | The four-channel rule of Theorem F1.1 on thermal and site-flip Newman–Moore starts (class B): measured $S$ against the predictions $\frac32\mu(1+\mu)$ and $\frac32 q^3(1+q)$, with majority over $r$ layers. The per-cell majority (implementable) and per-check majority (idealized) decoders are compared on a thermal start. | 20 s |
| `cogwheel.py` | The cogwheel emulator of T6 (class D): the smallest $L$ for worst-case error $\varepsilon$ over $T$ steps. At $N = 12$, $T = 1000$, $\varepsilon = 0.01$ this is 312,339 (free) and 313,512 ($\phi = 0.2$), against $\pi T/\varepsilon = 314{,}159$. It also reports the ontic memory and the eigenvector spread. | 4 min at $N = 12$ (`--N 8`: 1 s) |
| `quantum_price.py` | The quantum price of a Bell trial (`notes/NOTE_bell_trial_prices.md`). On random pure states in $d = 2, 3, 4$, $2S(\rho_A) \ge 2h(p_{\min}(S))$ holds with see-saw CHSH values, and two-qubit Schmidt states meet it with equality. The least $I(A:B)$ over mixed two-qubit states at fixed $S$ (Horodecki formula, constrained optimizer) comes out 1–2% below the pure-state price. Also prints the price table against $I_R$ and $I_C$. | 1 min |
| `multipartite_price.py` | Superdeterministic minima as rate–distortion functions, by Blahut–Arimoto. It reproduces $I_R$ for CHSH and for three-party Mermin to $2\times10^{-12}$, then prices MABK ($n \le 5$) and Svetlichny ($n = 3, 4$) against the quantum price $n\,h(p_{\text{GME}})$. At the quantum maximum the ratios run from 7 to 65. | 25 s |
| `near_pi.py` | One wall near $\theta = \pi$, emulated by a cyclic shift (class D). The horizon to fidelity 0.9 is 18,919, 614,326 and $1.05\times10^7$ steps at $N = 128, 256, 512$ for $c = 2/\pi$, and 21,921 at $N = 512$ for $c = 0.5$. | 1 s |

The free rule's spectrum is highly degenerate, so the spread of its eigenvectors depends on the basis chosen inside degenerate eigenspaces: `cogwheel.py` reports 0.242 of the basis, where the original run reported 0.247. The interacting rule's value (0.273) is reproduced exactly.

Not reproduced here, because they need long optimizations or large Monte Carlo runs: the per-site loss of local substrates, the $\delta^2$ law near $\theta = \pi$, the Baxter–Wu trilemma, the multi-cell settings on Newman–Moore starts, the compute concentration in the Flatland cosmology, and the detector-record result. The note marks these as (num.) without a script.
