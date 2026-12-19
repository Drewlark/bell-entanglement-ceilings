# Shared-Past Scrambling, Chaotic Emitters, and Backward-Cone Precision in 2D Q2R

18 December 2026.

Companion to `notes/NOTE_emulators.md`, `notes/NOTE_bell_trial_prices.md`, and `notes/NOTE_spacetime_action.md`. All numbers are reproduced by the self-contained NumPy script `verification/emulators/scrambling_q2r.py` (~1 min on CPU).

## Status

- **Numerical (`verification/emulators/scrambling_q2r.py`):** every table below is from exact, verified-reversible 2D Q2R cellular-automaton simulations (zero sampling approximation in the dynamics; Miller–Madow bias correction and shuffled null controls on all mutual informations).
- **Physical interpretation:** specific to chaotic discrete reversible dynamics (2D Q2R); serves as a concrete toy test of whether generic shared-past correlations survive in the variables a Bell test reads, and how sensitive a back-propagated superdeterministic start is to initial-slice defects.

## Question

Two distant quasars and two Earth labs are never strictly independent: they share a cosmological past. The sharp question for a superdeterministic model is therefore not whether a shared-past correlation *exists*, but whether a **generic** low-entropy Big Bang start keeps at least $I_R(2\sqrt2) = 0.0463$ bits (or $I_C = 0.0802$ bits) concentrated in the specific few-body observables a Bell test uses—and, if a **special** back-propagated start is used instead, how much initial-slice noise it tolerates.

---

## 1. Generic Shared Past on a 2D Q2R Torus ($32\times 32$, $N = 6000$)

In 2D Q2R, a spin flips on each alternating checkerboard sublattice iff it has exactly two up and two down von Neumann neighbours. The rule is strictly local, exactly reversible ($F^{-1}$ reverses the sublattice order, conserving the total entropy deficit $\Delta H$ identically), chaotic in its active phase, and conserves total Ising bond energy.

We compare two generic low-entropy starts at separation $d = 16$ on the $32\times 32$ torus:
1. **Shared macroscopic energy density:** a cosmological bit $\Theta \in \{0, 1\}$ sets the initial spin density ($p = 0.18$ vs. $0.45$).
2. **Ordered domain with global sign:** a shared global sign $\sigma \in \{0, 1\}$ plus i.i.d. noise $p = 0.22$, starting with $0.0804$ bits ($= I_C(2\sqrt2)$) directly in single microscopic spins.

| Start | Observable | $t = 0$ | $t = 1$ | $t = 4$ | $t = 16$ | $t = 32$ | $t = 128$ |
|---|---|---|---|---|---|---|---|
| **Shared energy density** | Hydrodynamic $4\times 4$ bond energy | $0.1383$ | $0.1541$ | $0.1715$ | $0.1629$ | $0.1676$ | **$0.1684$** |
| | Single microscopic spin | $0.0044$ | $0.0012$ | $0.0018$ | $0.0002$ | $0.0004$ | **$0.0000$** |
| | Microscopic $2\times 2$ parity | $0.0001$ | $0.0002$ | $0.0000$ | $0.0000$ | $0.0002$ | **$0.0000$** |
| **Ordered domain ($p = 0.22$)** | Single microscopic spin | **$0.0804$** | **$0.0124$** | $0.0021$ | $0.0001$ | **$0.0000$** | **$0.0000$** |
| | Microscopic $2\times 2$ parity | $0.0000$ | $0.0000$ | $0.0000$ | $0.0000$ | $0.0000$ | **$0.0000$** |

*(Shuffled null floor $\le 0.0007$ bits across all rows.)*

**Result:** Shared-past correlation survives indefinitely in conserved hydrodynamic energy density (`~0.17` bits), whereas even when $0.0804$ bits are placed directly into single microscopic spins at $t = 0$, exact reversible Q2R scrambles them below $I_R = 0.0463$ bits in **one step** (`0.0124`) and to zero by $t = 32$ (pushing the conserved deficit into high-body correlations).

---

## 2. Chaotic Emitters Feeding a Lossless Ballistic Channel

In a cosmic Bell test, a quasar photon's colour (energy) and polarisation (spin angular momentum) are conserved quantities carried by free-streaming particles—so propagation through vacuum does not scramble them. The scrambling bottleneck is the **emission event** inside the chaotic quasar gas.

To test whether calibrated colour fluctuations actually scramble (rather than starting at zero by symmetry or mean-subtraction), two $16\times 16$ Q2R emitters share a cosmological fluctuation bit $\Theta \in \{0, 1\}$ with **equal global mean energies** ($I(E_{\text{tot}, A} : E_{\text{tot}, B}) \approx 0$), evolve internally for scrambling time $t_{\text{emit}}$, and launch conserved packets into a noiseless 1D ballistic channel ($t_{\text{prop}} = 50$ steps):
- **`hotspot_4x4_swap`:** on a hot background ($p = 0.25$), a hot ($p = 0.50$) and a cold ($p = 0.04$) $4\times 4$ patch are swapped between `(0:4, 0:4)` and `(8:12, 8:12)` according to $\Theta$ (starting with $0.614$ bits in locally calibrated colour).
- **`half_emitter_dipole`:** slowest $k = 1$ diffusive mode—top half vs. bottom half initialised at $p = 0.45$ vs. $0.12$ according to $\Theta$ (starting with $0.375$ bits in locally calibrated colour).

In both cases, **`I_calib_colour`** thresholds the emitted $4\times 4$ energy against **that emitter's own conserved mean energy** (modelling calibrating each dichroic beamsplitter to its own quasar's median wavelength).

### 2a. Diffusive erasure of correlated local energy fluctuations ($N = 4000$, $t_{\text{prop}} = 50$ lossless)

| Mode (global mean-energy MI) | $t_{\text{emit}}$ | `I_raw_energy` | `I_calib_colour` | Null floor |
|---|---|---|---|---|
| **`hotspot_4x4_swap`** ($0.0004$ bits) | $0$ | $0.7114$ | **$0.6139$** | $0.0000$ |
| | $1$ | $0.4951$ | $0.4698$ | $0.0000$ |
| | $4$ | $0.2191$ | $0.2151$ | $0.0002$ |
| | $8$ | $0.0785$ | $0.0734$ | $0.0000$ |
| | $16$ | $0.0128$ | **$0.0163$** | $0.0000$ |
| | $32$ | $0.0005$ | **$0.0002$** | $0.0007$ |
| | $128$ | $0.0000$ | **$0.0000$** | $0.0000$ |
| **`half_emitter_dipole`** ($0.0000$ bits) | $0$ | $0.3310$ | **$0.3750$** | $0.0001$ |
| | $4$ | $0.2194$ | $0.2605$ | $0.0003$ |
| | $8$ | $0.1097$ | $0.1462$ | $0.0000$ |
| | $16$ | $0.0328$ | $0.0526$ | $0.0001$ |
| | $32$ | $0.0053$ | **$0.0074$** | $0.0002$ |
| | $64$ | $0.0000$ | **$0.0001$** | $0.0000$ |
| | $128$ | $0.0001$ | **$0.0000$** | $0.0001$ |

### 2b. Temperature sweep across Q2R's freezing/ordering transition ($N = 4000$, $p = 0.06\text{–}0.45$)

To test whether **slow symmetry-breaking order parameters** carry Bell-sized correlation past calibration, we sweep the emitter spin-flip density $p$ from the frozen phase ($p = 0.06$) through the slow-coarsening ordered phase ($p = 0.10\text{–}0.14$) into the hot chaotic phase ($p \ge 0.18$), tracking three channels at $t_{\text{emit}} = 0, 4, 16, 64, 256$:
- **`I_micro_spin` (raw order parameter):** single spin from a shared-global-sign start;
- **`I_calib_spin` (order parameter after calibration):** $4\times 4$ patch magnetisation thresholded against **each emitter's own instantaneous mean magnetisation**;
- **`I_calib_colour` (energy fluctuation):** $4\times 4$ hot-spot swap around background $p$ ($p \pm 0.18$, clamped to $[0.01, 0.50]$).

| Background $p$ (regime) | Channel | $t = 0$ | $t = 4$ | $t = 16$ | $t = 64$ | $t = 256$ |
|---|---|---|---|---|---|---|
| **$0.06$** (frozen / non-ergodic) | `I_micro_spin` (raw order) | $0.4965$ | $0.4237$ | $0.4185$ | $0.4099$ | **$0.4075$** |
| | `I_calib_spin` (vs. own $M$) | $0.0013$ | $0.0000$ | $0.0000$ | $0.0000$ | **$0.0000$** |
| | `I_calib_colour` ($4\times 4$ $E$) | $0.5430$ | $0.4851$ | $0.4533$ | $0.3927$ | **$0.3329$** |
| **$0.10$** (slow ordered) | `I_micro_spin` (raw order) | $0.3337$ | $0.1937$ | $0.1609$ | $0.0979$ | **$0.0635$** |
| | `I_calib_spin` (vs. own $M$) | $0.0001$ | $0.0029$ | $0.0017$ | $0.0000$ | **$0.0000$** |
| | `I_calib_colour` ($4\times 4$ $E$) | $0.6796$ | $0.5283$ | $0.3362$ | $0.1231$ | **$0.0267$** |
| **$0.14$** (slow ordered) | `I_micro_spin` (raw order) | $0.2235$ | $0.0681$ | $0.0211$ | $0.0031$ | **$0.0000$** |
| | `I_calib_spin` (vs. own $M$) | $0.0000$ | $0.0016$ | $0.0008$ | $0.0002$ | **$0.0000$** |
| | `I_calib_colour` ($4\times 4$ $E$) | $0.6689$ | $0.4312$ | $0.1610$ | $0.0121$ | **$0.0000$** |
| **$0.18$** (active / chaotic) | `I_micro_spin` (raw order) | $0.1140$ | $0.0164$ | $0.0006$ | $0.0000$ | **$0.0002$** |
| | `I_calib_spin` (vs. own $M$) | $0.0000$ | $0.0000$ | $0.0005$ | $0.0000$ | **$0.0002$** |
| | `I_calib_colour` ($4\times 4$ $E$) | $0.6355$ | $0.3448$ | $0.0661$ | $0.0001$ | **$0.0000$** |
| **$0.22$** (hot chaotic) | `I_micro_spin` (raw order) | $0.0694$ | $0.0006$ | $0.0000$ | $0.0000$ | **$0.0000$** |
| | `I_calib_colour` ($4\times 4$ $E$) | $0.5461$ | $0.1989$ | $0.0222$ | $0.0000$ | **$0.0000$** |
| **$0.30$** (hot chaotic) | `I_micro_spin` (raw order) | $0.0158$ | $0.0000$ | $0.0001$ | $0.0000$ | **$0.0000$** |
| | `I_calib_colour` ($4\times 4$ $E$) | $0.2712$ | $0.0437$ | $0.0002$ | $0.0000$ | **$0.0000$** |

**Result:** Shared-past correlation survives in **conserved or symmetry-breaking (slow) quantities**—not only total energy, but also the magnetisation order parameter at $p = 0.10$ (`I_micro_spin = 0.0635 > I_R` even at $t = 256$). Per-source calibration removes those slow order-parameter channels cleanly (`I_calib_spin <= 0.003` bits at every temperature). Meanwhile, genuine local energy fluctuations (`I_calib_colour`, starting at `0.38–0.68` bits with equal global means) are erased dynamically on the emitter's diffusive thermalisation timescale—falling below $I_R = 0.0463$ by $t = 4\text{–}32$ in the hot chaotic phase ($p \ge 0.18$) and by $t = 64\text{–}256$ in the slow ordered phase ($p = 0.10\text{–}0.14$). Only in a **frozen, non-ergodic emitter** ($p = 0.06$) do static spatial energy fluctuations survive calibration indefinitely (`0.333` bits at $t = 256$).

---

## 3. Back-Propagated Special Starts: The Inverse Backward-Cone Law

Because Q2R is reversible, a *special* start that produces $S = 2\sqrt2$ at time $t$ always exists: plant a Tsirelson no-signalling table at time $t$ (or into the emitted photons at $t_{\text{emit}}$) on a thermalized active Q2R background ($p = 0.25$) and pull it back via $F^{-t}$. We then flip every initial-slice spin independently with rate $\varepsilon$, evolve forward, and find the threshold $\varepsilon_*(t)$ at which $S$ drops to $2.1$, alongside the backward butterfly damage-cone area $A_{\text{dmg}}(t)$ (number of time-$0$ sites whose single-site flip alters at least one of the 4 planted cells).

### Full $32\times 32$ torus ($N = 2400$, planted $S = 2.798$, ballistic control $\varepsilon_* = 0.04470$ flat for all $t$)

| $t$ | $\varepsilon_*(t)$ | Damage area $A_{\text{dmg}}(t)$ (of 1024) | $\varepsilon_*(t)\cdot A_{\text{dmg}}(t)$ |
|---|---|---|---|
| $1$ | $0.00834$ | $21.0$ | $0.175$ |
| $2$ | $0.00472$ | $51.0$ | $0.241$ |
| $4$ | $0.00166$ | $89.7$ | $0.148$ |
| $8$ | $0.000435$ | $434.0$ | $0.189$ |
| $12$ | $0.000328$ | $812.3$ | $0.266$ |
| $16$ | $0.000267$ | $935.0$ | $0.250$ |
| $24$ | $0.000252$ | $961.3$ | $0.242$ |
| $32$ | $0.000282$ | $967.0$ | $0.273$ |

### Chaotic $16\times 16$ emitters feeding a lossless ballistic channel ($N = 2400$, planted $S = 2.859$, $t_{\text{prop}} = 50$)

| $t_{\text{emit}}$ | $\varepsilon_*(t_{\text{emit}})$ | Emitter damage area $A_{\text{dmg}}$ (of 512) | $\varepsilon_* \cdot A_{\text{dmg}}$ |
|---|---|---|---|
| $0$ | $0.05105$ | $5.3$ | $0.272$ |
| $1$ | $0.01151$ | $15.6$ | $0.179$ |
| $2$ | $0.00465$ | $57.6$ | $0.267$ |
| $4$ | $0.00160$ | $131.3$ | $0.209$ |
| $8$ | $0.000557$ | $338.9$ | $0.189$ |
| $12$ | $0.000572$ | $382.2$ | $0.219$ |
| $16$ | $0.000648$ | $382.7$ | $0.248$ |
| $24$ | $0.000557$ | $379.8$ | $0.212$ |

**Takeaway:** In a discrete local reversible CA, tolerated start-up noise does not decay exponentially in $t$; it obeys the **inverse backward light-cone volume law**
$$\varepsilon_*(t)\cdot A_{\text{dmg}}(t) \;\approx\; 0.22,$$
meaning the start tolerates at most $O(1)$ bit-flip defects across the entire backward butterfly light cone ($\sim t^{-D}$ in $D$ spatial dimensions prior to finite-size saturation). In the emitter-plus-channel model, free-streaming ballistic flight ($t_{\text{prop}} = 50$) costs nothing ($t_{\text{emit}} = 0$ retains $\varepsilon_* = 0.051$), and the entire sensitivity sits inside the chaotic emitter prior to emission. Plain description length calls a back-propagated start short ("run $F^{-t}$ on a planted state"), whereas time-bounded description length and defect tolerance both scale with the backward light-cone volume.
