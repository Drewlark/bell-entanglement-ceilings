# Shared-Past Scrambling, Chaotic Emitters, and Backward-Cone Precision in 2D Q2R

18 December 2026.

Companion to `notes/NOTE_emulators.md`, `notes/NOTE_bell_trial_prices.md`, `notes/NOTE_spacetime_action.md`, and `notes/NOTE_bell_experiments.md`. All numbers are reproduced by five self-contained NumPy-only scripts under `verification/emulators/`: `scrambling_q2r.py` (~1.3 min on CPU), `hamiltonian_emitter_check.py` (~26 s), `reversible_heredity_vs_bell.py` (~4 min), `inflated_emitter_bell.py` (~17 s), and `inflated_emitter_xy_check.py` (~70 s).

## Status

- **Numerical (`verification/emulators/scrambling_q2r.py`, `hamiltonian_emitter_check.py`, `reversible_heredity_vs_bell.py`, `inflated_emitter_bell.py`, `inflated_emitter_xy_check.py`):** every table below is from exact, verified time-reversible simulations (discrete 2D Q2R, discrete 7-state bijective Margolus lattice gas, and continuous symplectic Störmer–Verlet 1D/2D XY rotors; zero sampling approximation in the dynamics; autocorrelation-preserving cross-universe nulls on all within-run statistics).
- **Scope:** tested on distinct reversible chaotic dynamics (discrete cellular automata and continuous symplectic Hamiltonian lattices). Sections 1–4 test generic shared-past starts and back-propagated starts; Section 5 separates macrostate typicality from local perturbation fragility for plant-and-reverse starts alongside heritable replicators; Section 6 connects forward inflation-style early states (F1.4 / B2) to chaotic emitters and states the resulting single-source exclusion entry against Rauch et al. (2018).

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

**Result (across-universe ensemble):** Shared-past correlation survives in **conserved or symmetry-breaking (slow) quantities**—not only total energy, but also the magnetisation order parameter at $p = 0.10$ (`I_micro_spin = 0.0635 > I_R` even at $t = 256$). Per-source calibration removes those slow order-parameter channels cleanly (`I_calib_spin <= 0.003` bits at every temperature). Meanwhile, genuine local energy fluctuations (`I_calib_colour`, starting at `0.38–0.68` bits with equal global means) are erased dynamically on the emitter's diffusive thermalisation timescale—falling below $I_R = 0.0463$ by $t = 4\text{–}32$ in the hot chaotic phase ($p \ge 0.18$) and by $t = 64\text{–}256$ in the slow ordered phase ($p = 0.10\text{–}0.14$). The sole apparent holdout in the ensemble sweep—`I_calib_colour = 0.333` bits at $p = 0.06$—is an **across-universe** artefact, resolved in Section 2c below.

### 2c. Single-universe (within-run) statistics and emitter size vs. calibration window

A Bell test runs inside **one universe**, over a sequence of $M$ emission times calibrated to that run's own median—not across an ensemble of parallel universes. To test whether the frozen $p = 0.06$ phase or an intermediate-timescale diffusive mode ($\tau(L) \sim W_{\text{run}}$) produces usable **within-run** correlation, we measure single-universe time-series statistics with an **autocorrelation-preserving cross-universe null** (pairing Emitter A of universe $u$ against Emitter B of universe $u + 1$, which has identical autocorrelation time and zero shared past).

#### Within-run temperature sweep ($L = 16$, $W_{\text{run}} = 512$, window $[512, 1024)$, $N_{\text{univ}} = 120$)

| $p$ | $I_{\text{same}}$ | $I_{\text{cross}}$ (null) | Excess $I_{\text{same}} - I_{\text{cross}}$ | $r_{\text{same}}$ | $\operatorname{Var}_t$ (within run) / $\operatorname{Var}_u$ (across univ.) |
|---|---|---|---|---|---|
| **$0.06$** (frozen) | $0.0020$ | $0.0025$ | **$-0.0005 \pm 0.0009$** | $+0.0029 \pm 0.0048$ | **$1.7$ / $23.4$** |
| **$0.10$** | $0.0113$ | $0.0093$ | $+0.0021 \pm 0.0031$ | $+0.0025 \pm 0.0114$ | $7.1$ / $9.9$ |
| **$0.14$** | $0.0130$ | $0.0122$ | $+0.0008 \pm 0.0025$ | $+0.0160 \pm 0.0122$ | $10.0$ / $3.7$ |
| **$0.18$** | $0.0071$ | $0.0070$ | $+0.0001 \pm 0.0013$ | $+0.0010 \pm 0.0091$ | $9.8$ / $3.4$ |
| **$0.22$** | $0.0051$ | $0.0048$ | $+0.0003 \pm 0.0009$ | $-0.0133 \pm 0.0076$ | $9.4$ / $1.8$ |
| **$0.30$** | $0.0030$ | $0.0037$ | $-0.0007 \pm 0.0006$ | $-0.0077 \pm 0.0058$ | $8.0$ / $1.1$ |

At $p = 0.06$, almost all variance sits *across* universes ($\operatorname{Var}_u = 23.4$ vs. $\operatorname{Var}_t = 1.7$); a frozen hot spot gives a nearly constant offset over a single run and is calibrated away completely (excess MI $-0.0005 \pm 0.0009$ bits). Across every temperature $p = 0.06\text{–}0.30$, the within-run excess above autocorrelation noise is statistically zero.

#### Emitter size $L$ vs. fixed calibration window $W_{\text{run}} = 256$ (centred $k = 1$ dipole, $N_{\text{univ}} = 80$)

Placing the $4\times 4$ emission patch at the centre of the hot/cold half ($y_0 = L/4 - 2$) sweeps the $k = 1$ diffusive decay time $\tau_{1/e}(L) \propto L^2$ from $\tau \ll W_{\text{run}}$ through $\tau \sim W_{\text{run}}$ to $\tau > W_{\text{run}}$:

| $L$ | $\tau_{1/e}$ | $[0, 256)$ $r_{\text{same}}$ | $I_{\text{drift}}(r)$ (bits) | $[0, 256)$ high-pass $r$ | $[256, 512)$ $r_{\text{same}}$ | $[256, 512)$ $I_{\text{drift}}$ (bits) |
|---|---|---|---|---|---|---|
| $8$ | $9$ | $-0.0008 \pm 0.0099$ | $0.00000$ | $-0.0015$ | $+0.0137 \pm 0.0092$ | $0.00013$ |
| $16$ | $30$ | $+0.0682 \pm 0.0122$ | $0.00335$ | $-0.0078$ | $+0.0109 \pm 0.0133$ | $0.00009$ |
| $24$ | $58$ | $+0.0447 \pm 0.0147$ | $0.00144$ | $-0.0067$ | $-0.0113 \pm 0.0140$ | $0.00009$ |
| **$32$** | **$114$** | **$+0.1238 \pm 0.0162$** | **$0.01109$** | **$+0.0075$** | $+0.0082 \pm 0.0138$ | **$0.00005$** |
| $48$ | $218$ | $+0.0756 \pm 0.0187$ | $0.00413$ | $-0.0015$ | $-0.0084 \pm 0.0139$ | $0.00005$ |
| $64$ | $394$ | $+0.0217 \pm 0.0168$ | $0.00034$ | $+0.0012$ | $+0.0230 \pm 0.0148$ | $0.00038$ |

**Three-way structural conclusion (in these models):**
1. **Fast modes** ($\tau \ll W_{\text{run}}$, $L = 8$) scramble before the run accumulates correlation ($I = 0.00000$ bits).
2. **Slow and frozen modes** ($\tau > W_{\text{run}}$ at $L = 64$, conserved densities, slow order parameters, and frozen $p = 0.06$ hot spots) are nearly constant over a single run and are removed by per-source within-run calibration ($I \le 0.0004$ bits).
3. **Intermediate modes matching the run window** ($\tau \sim W_{\text{run}}/2$, peaking at $L = 32$, $\tau = 114$) produce a real transient monotonic drift during $[0, 256)$ ($r = +0.124$, $I_{\text{drift}} = 0.0111$ bits at $7.6\sigma$). Its amplitude depends on the initial imbalance rather than a structural cap, so the structural point is *what channel it is*: a shared drift links the two setting sources to each other (the $\Delta Z$ channel), which shows up directly in setting logs as joint setting frequencies drifting across time bins, is removed by high-pass consecutive-trial differencing (`hp r = +0.0075`), and disappears once the emitter ages (`[256, 512)`: $I = 0.00005$ bits).

In these chaotic reversible toy models, generic shared past therefore does not supply Bell-usable correlation. A superdeterministic start must be specifically arranged inside the backward light cones of the emission events.

---

## 3. Second Reversible Dynamics: Continuous Symplectic Hamiltonian Rotor Chain

To check whether the three-way split is specific to discrete cellular automata, `verification/emulators/hamiltonian_emitter_check.py` repeats the core within-run and back-propagation tests on a continuous 1D classical XY rotor chain,
$$H \;=\; \sum_{i=1}^L \frac{p_i^2}{2} \;-\; \sum_{i=1}^L \cos(\theta_{i+1} - \theta_i),$$
evolved with the exact time-reversible, symplectic Störmer–Verlet integrator ($\Delta t = 0.25$, reversibility error $< 10^{-11}$), conserving both energy and exact total angular momentum $\sum_i p_i$.

### 3a. Within-run calibrated MI across temperatures ($L = 32$, $W_{\text{run}} = 256$, $N_{\text{univ}} = 100$)

| $T$ (regime) | $I_{\text{same}}$ | $I_{\text{cross}}$ (null) | Excess $I_{\text{same}} - I_{\text{cross}}$ | $r_{\text{same}}$ |
|---|---|---|---|---|
| $0.03$ (low-$T$ near-harmonic) | $0.0127$ | $0.0092$ | $+0.0034 \pm 0.0021$ | $+0.0355 \pm 0.0128$ |
| $0.25$ (chaotic) | $0.0092$ | $0.0075$ | $+0.0017 \pm 0.0018$ | $+0.0045 \pm 0.0113$ |
| $0.70$ (chaotic) | $0.0096$ | $0.0076$ | $+0.0019 \pm 0.0018$ | $+0.0111 \pm 0.0115$ |
| $1.50$ (hot chaotic) | $0.0136$ | $0.0178$ | $-0.0042 \pm 0.0037$ | $-0.0080 \pm 0.0137$ |

### 3b. Chain size $L$ vs. calibration window $W_{\text{run}} = 256$ (centred $k = 1$ dipole, $N_{\text{univ}} = 80$)

| $L$ | $\tau_{1/e}$ | $[0, 256)$ $r_{\text{same}}$ | $I_{\text{drift}}$ (bits) | $[0, 256)$ high-pass $r$ | $[256, 512)$ $r_{\text{same}}$ | $[256, 512)$ $I_{\text{drift}}$ (bits) |
|---|---|---|---|---|---|---|
| $16$ | $38$ | $+0.0145 \pm 0.0173$ | $0.00015$ | $-0.0029$ | $+0.0082 \pm 0.0162$ | $0.00005$ |
| $32$ | $172$ | $+0.0199 \pm 0.0165$ | $0.00029$ | $+0.0050$ | $+0.0068 \pm 0.0213$ | $0.00003$ |
| $64$ | $264$ | $+0.0094 \pm 0.0193$ | $0.00006$ | $-0.0101$ | $+0.0027 \pm 0.0179$ | $0.00001$ |
| $128$ | $512$ | $+0.0305 \pm 0.0183$ | $0.00067$ | $+0.0001$ | $+0.0168 \pm 0.0174$ | $0.00020$ |

### 3c. Back-propagated Tsirelson trial through the chaotic Hamiltonian emitter ($L = 32$, $T = 1.0$, planted $S = 2.684$)

Pulling a planted Tsirelson trial back $t_{\text{emit}}$ time units via exact time reversal and adding Gaussian initial phase perturbations $\sigma_\theta$ to all sites gives clean exponential Lyapunov decay across six orders of magnitude:

| $t_{\text{emit}}$ | $0$ | $2$ | $5$ | $10$ | $15$ | $20$ | $25$ |
|---|---|---|---|---|---|---|---|
| Tolerated $\sigma_*(t_{\text{emit}})$ (rad) | $1.00$ | $2.46\times 10^{-1}$ | $5.17\times 10^{-2}$ | $5.86\times 10^{-3}$ | $5.54\times 10^{-4}$ | $4.29\times 10^{-5}$ | $2.86\times 10^{-6}$ |

Fitted exponential rate ($t = 5\text{–}25$): $\sigma_*(t_{\text{emit}}) \sim \exp(-0.491\,t_{\text{emit}})$, i.e., required initial phase precision in bits grows linearly with $t_{\text{emit}}$ (the continuous-state counterpart of Q2R's inverse backward light-cone volume law).

---

## 4. Back-Propagated Special Starts in 2D Q2R: The Inverse Backward-Cone Law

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
meaning the start tolerates at most $O(1)$ bit-flip defects across the entire backward butterfly light cone ($\sim t^{-D}$ in $D$ spatial dimensions prior to finite-size saturation). In the emitter-plus-channel model, free-streaming ballistic flight ($t_{\text{prop}} = 50$) costs nothing ($t_{\text{emit}} = 0$ retains $\varepsilon_* = 0.051$), and the entire sensitivity sits inside the chaotic emitter prior to emission. Plain description length calls a back-propagated start short ("run $F^{-t}$ on a planted state"), whereas time-bounded description length and defect tolerance both scale with the backward light-cone volume. As Section 5 confirms with explicit local and random controls, this inverse-cone fragility belongs to fine-grained back-propagated final conditions in general, not to Bell statistics specifically.

---

## 5. Typicality vs. Local Fragility: Heritable Replicators and Plant-and-Reverse Conditions

To separate **typicality** (what fraction of starts in a low-entropy macrostate produce an outcome) from **local neighbourhood fragility** (how much perturbation a single working start tolerates), `verification/emulators/reversible_heredity_vs_bell.py` puts three outcomes in one exact bijective 2D universe ($48\times 48$ torus, 7 states/cell: `Void, Fuel, Heat, Seed` plus three competing heritable replicator lineages $R_1, R_2, R_3$; exact $7^4 = 2401$ Margolus $2\times 2$ block permutation verified $F^{-1}\circ F = \text{id}$ to zero bit errors):
- **Initial macrostate:** a compact $24\times 24$ pure-fuel cloud at density $\rho_F = 0.20$ surrounded by `Void` (zero initial `Heat`, `Seed`, or `R_k`). Rare 4-body spontaneous nucleation $(F,F,F,F) \leftrightarrow (I,W,W,W)$ averages $2.62$ net events per run and triggers heritable 2-body autocatalysis ($\{R_k, F, 0, 0\} \leftrightarrow \{R_k, R_k, W, 0\}$; $19.7\times$ amplification over the no-autocatalysis control, $99.3$ vs. $5.03$ replicators at $t = 60$).
- **Non-confounded perturbations:** Channel A flips strictly within `{Void, Fuel, Heat}` (never creating seeds or replicators at $t = 0$) and is applied identically to all three outcomes; Channel B resamples cloud cells strictly within `{Void, Fuel}` at $\rho_F = 0.20$ (macrostate-preserving; $\varepsilon = 1$ is an independent fresh draw).
- **Balanced readout for Outcome 3:** four 4-fold symmetric, 16-cell-separated $8\times 8$ occupancy-parity blocks `(8,8), (32,32), (8,32), (32,8)` ($N = 1600$ unplanted `s_boom` runs at $t = 60$). Unplanted marginals are `X = 0.5006, Y = 0.4938, A = 0.5112, B = 0.4763` ($\text{SE} = 0.0125$, all within $\pm 1.9\sigma$ of $0.50$); all six pairwise correlations lie within $\pm 2.0\sigma$ of $0$ (`XY = +0.0088`, `XA = -0.0187`, `XB = +0.0262`, `YA = -0.0075`, `YB = -0.0500`, `AB = +0.0225`, $\text{SE} = 0.0250$); and $S_{\text{bg}} = +0.1686 \pm 0.0999$ ($z = +1.69$).

### 5a. Scope and controls for plant-and-reverse tables

**Scope:** Outcome 3 tests **plant-and-reverse starts** specifically—writing four final-slice block parities at $t = 60$ and pulling back via $F^{-t}$. It does *not* cover forward inflation/Janus starts, which beat post-inflation site noise by stretching a pre-inflation patch (Theorem F1.4 in `notes/PROOF_feasibility.md` and the B2 Baxter–Wu stretch run) and are tested directly in Section 6.

Planting three tables at identical positions at $t = 60$—Tsirelson ($S_0 = +2.9005 \pm 0.0690$), a local control ($A = B$ uniform, $S_0 = +2.0000$), and a random control ($S_0 = -0.0296 \pm 0.1001$)—produces indistinguishable backward damage cones $A_{\text{dmg}}(t)$ and indistinguishable perturbation thresholds (4-bit exact-tuple survival $\ge 0.75$ and proportional CHSH retention $S \ge 2.10$ for Tsirelson vs. $S \ge 1.485$ for local):

| $t$ | $A_{\text{dmg}}$ (Tsir) | $A_{\text{dmg}}$ (Local) | $A_{\text{dmg}}$ (Rand) | $\varepsilon_*^{\text{surv}}$ (Tsir / Local / Rand) | $\varepsilon_*^{\text{surv}}\cdot A$ (T / L / R) | $\varepsilon_*^{\text{CHSH}}$ (Tsir / Local) |
|---|---|---|---|---|---|---|
| $1$ | $243.0$ | $215.1$ | $256.5$ | $0.00122$ / $0.00112$ / $0.00119$ | $0.30$ / $0.24$ / $0.31$ | $0.00088$ / $0.00109$ |
| $4$ | $567.9$ | $467.1$ | $559.8$ | $0.00065$ / $0.00063$ / $0.00064$ | $0.37$ / $0.29$ / $0.36$ | $0.00048$ / $0.00056$ |
| $8$ | $943.2$ | $956.7$ | $934.2$ | $0.00034$ / $0.00038$ / $0.00032$ | $0.32$ / $0.37$ / $0.30$ | $0.00026$ / $0.00048$ |
| $16$ | $1740.6$ | $1761.3$ | $1773.9$ | $0.00018$ / $0.00018$ / $0.00017$ | $0.30$ / $0.31$ / $0.30$ | $0.00016$ / $0.00019$ |
| $24$ | $2019.6$ | $2035.8$ | $2027.7$ | $0.00015$ / $0.00014$ / $0.00014$ | $0.29$ / $0.29$ / $0.27$ | $0.00015$ / $0.00013$ |
| $60$ | $2041.2$ | $2043.0$ | $2059.2$ | $0.00013$ / $0.00014$ / $0.00014$ | $0.26$ / $0.28$ / $0.28$ | $0.00013$ / $0.00014$ |

The dynamical result is the growth of the backward damage cone $A_{\text{dmg}}(t)$ to torus saturation ($\sim 2040 / 2304$ cells by $t = 24\text{–}60$). The near-constant product $\varepsilon_*\cdot A_{\text{dmg}} \approx 0.26\text{–}0.35$ is threshold arithmetic ($\ln(1/0.75) = 0.288$ for tuple survival; between $\frac12\ln(S_0/S_{\text{th}})$ and $\ln(S_0/S_{\text{th}})$ for CHSH), not a Bell-specific dynamical invariant.

**Macrostate membership check ($t = 60$ pullback):** Back-propagating a modified $t = 60$ slice pulls `s_init` **outside** the initial pure-fuel macrostate in every modified trial (`92.7%` Tsirelson, `93.0%` local, `93.7%` random; matching $1 - 2^{-4} = 0.9375$ where at least one of the 4 parity bits had to be toggled), introducing $\approx 200$ violating cells (`~108` non-void outside the cloud and `~92` `Heat/Seed/Replicator` cells inside the cloud; total `[W, I, R] = [84, 20, 94]`, Hamming distance `~290` from `s_bg`), identically across all three tables.

### 5b. Summary comparison (typicality vs. local fragility)

| Outcome at $t = 60$ | Macrostate typicality | Source / assumption | $A_{\text{dmg}}$ (Ch A) | Local $\varepsilon_*$ (Ch A) | In pure-fuel macrostate? |
|---|---|---|---|---|---|
| **1. Some heritable lineage blooms** ($\sum_k R_k \ge 50$) | **$0.995$** | Measured ($N = 400$, $\rho_F = 0.20$) | $14.4$ cells (aborted rare nucleation; $0/317$ within 10% of 50) | $P \ge 0.959$ across $\varepsilon \in [0, 0.67]$ (Ch B: $P \ge 0.978$ across $[0, 1]$) | Yes |
| **2. This specific lineage ($w_0$) wins** | **$\approx 1/3$** (`[0.385, 0.388, 0.228]`) | Measured ($317/400$ decisive starts; Ch B $\varepsilon=1$ match $0.331$) | $206.5$ cells | Halfway at $\varepsilon_* \approx 0.006$ ($\lesssim 0.005$ for late nucleation $t_{\text{first}} \ge 6$) | Yes |
| **3a. Plant-and-reverse Tsirelson** ($S_0 = 2.90$) | $\le 2^{-0.046 M}$ (all local laws); $\approx 2^{-0.40 M}$ (fair-coin readout here) | **Theorem cited** (`AdaptiveCount.lean`, not measured here; assumes uniform, independent settings under macrostate measure) | $2041.2$ cells ($t = 60$) | $1.27\times 10^{-4}$ (surv) / $1.29\times 10^{-4}$ (CHSH) | **No** ($92.7\%$ outside; $199.5$ violating cells) |
| **3b. Plant-and-reverse Local** ($S_0 = 2.00$) | $O(1)$ only for a law building in a local strategy; $\approx 2^{-0.19 M}$ for fair-coin readout here | Control planted at identical positions | $2043.0$ cells ($t = 60$) | $1.39\times 10^{-4}$ (surv) / $1.37\times 10^{-4}$ (CHSH) | **No** ($93.0\%$ outside; $200.3$ violating cells) |
| **3c. Plant-and-reverse Random** ($S_0 = -0.03$) | $1$ (generic random bits) | Control planted at identical positions | $2059.2$ cells ($t = 60$) | $1.36\times 10^{-4}$ (surv) | **No** ($93.7\%$ outside; $202.3$ violating cells) |

*(Threshold-proximity check on `A_dmg(bloom) = 14.4`: `0/317` decisive starts sit within 10% of `50` (`min = 71`, 5th pct `85.0`, median `100.0`). The `32` bloom failures across `40 × 128` single-cell probes occurred on `10/40` starts whose unperturbed totals were `79–108` and collapsed to median `12.5` (`min = 0`), reflecting aborted rare nucleation rather than threshold-edge jitter.)*

**Conclusion for Section 5:** Local backward-cone fragility belongs to fine-grained plant-and-reverse final conditions in general, not to Bell violations specifically. What separates Tsirelson Bell statistics from coarse emergent blooms (`0.995`), specific lineage winners (`~1/3`), and laws implementing local strategies is **macrostate typicality**—specifically the cited counting theorem (`AdaptiveCount.lean`), which bounds the fraction of starts in any macrostate with uniform, independent settings achieving $M$ Tsirelson trials by $\le 2^{-0.046 M}$ over all local laws (and $\approx 2^{-0.40 M}$ vs. $\approx 2^{-0.19 M}$ for $S = 2$ when the unplanted readout bits are fair coins).

---

## 6. Forward Inflation-Style Early States Through Chaotic Emitters

Theorem F1.4 (`notes/PROOF_feasibility.md`) and the B2 Baxter–Wu stretch run show that stretching a noise-free early patch before later noise arrives beats post-inflation site noise and makes $S$ independent of separation, moving the $0.046$-bit/trial cost into the early patch's entropy budget $H(P) \ge M\cdot I_{\min}(S)$. Those earlier runs read settings directly from the stretched patch. Here we test the downstream step: evolving the stretched patch through **chaotic time-reversible emitters** and measuring single-universe $S$ across $M$ trials on **two independent reversible dynamics**:
1. **Discrete 2D Q2R** (`verification/emulators/inflated_emitter_bell.py`, 17 s on CPU);
2. **Continuous symplectic 2D Hamiltonian XY rotors** (`verification/emulators/inflated_emitter_xy_check.py`, 70 s on CPU; Störmer–Verlet $\Delta t = 0.12$, 100-step phase-space reversibility error $\le 7.0\times 10^{-11}$, $|\Delta E/E| \le 2.2\times 10^{-3}$).

### 6a. Pre-inflation patch entropy and direct baseline

Thermodynamic integration of the 2D Baxter–Wu model from $\beta = 0$ gives **$s_{\text{BW}}(1.05\,T_c) = 0.6736$ bits/spin** (ground-state check at $T = 0.50\,T_c$: `0.0003` bits/spin vs. exact `0.0000`). Across $U = 16$ independent $36\times 36$ patches ($H_{\text{patch}} = 873.0$ bits), computing $S = 2 - \mathbb{E}[\Lambda \mid x=0,y=1] + \mathbb{E}[\Lambda \mid x=1,y=1]$ strictly inside each universe:
- **Strictly disjoint triangles ($g = 2$, $M = 324$ trials/universe, 0 shared patch spins):** direct $S = 2.920 \pm 0.143$ ($P(S>2) = 1.00$), $H/M = 2.694$ bits/trial ($46.4\times$ above $I_{\min}(2.92) = 0.0581$; $58.2\times$ the Tsirelson $0.04627$-bit floor).
- **Overlapping triangles ($g = 1$, $M = 1225$ trials/universe):** direct $S = 2.954 \pm 0.126$, $H/M = 0.713$ bits/trial ($11.3\times$ above $I_{\min}(2.95) = 0.0628$; $15.4\times$ the Tsirelson floor).

*(These $15\text{–}58\times$ overhead figures are specific to the B2 Baxter–Wu construction, which spends its patch entropy inefficiently; they are upper bounds on what this route needs, not estimates of the minimum.)*

### 6b. Multi-source (distinct domain per trial) vs. single-source (one emitter per wing)

For isolated $f = 8$ emitters ($g = 2$, $M = 324$ disjoint trials/universe, $U = 16$), we compare **multi-source / per-wing** readout (each trial draws from a different stretched $8\times 8$ domain, thresholded against one run-wide median) against **single-source / per-emitter** readout (trials come from one emitter per wing over a $W_{\text{cal}} = 64$ window):

| Dynamics & encoding | Multi-source $t = 0$ (full / $4\times 4$) | Multi-source mid-$t$ (full / $4\times 4$) | Multi-source late-$t$ (full / $4\times 4$) | **Single-source per-emitter** ($W_{\text{cal}} = 64$) |
|---|---|---|---|---|
| **2D Q2R — spin, hot ergodic** ($p = 0.25/0.75$) | $2.79$ / $2.75$ | $2.17$ / $2.10$ ($t=5$) | **$1.95$ / $1.96$** ($t=80$) | **$1.945 \pm 0.167$** ($\gamma = -0.011$) |
| **2D Q2R — spin, cold ordered** ($p = 0.08/0.92$) | $2.80$ / $2.76$ | $2.78$ / $2.75$ ($t=5$) | **$2.78$ / $2.76$** ($t=80$) | **$1.972 \pm 0.158$** ($\gamma = -0.013$) |
| **2D Q2R — energy, hot ergodic** ($p = 0.13$ vs $0.37$) | $2.74$ / $2.44$ | $2.75$ / $2.41$ ($t=5$) | **$2.75$ / $2.54$** ($t=80$) | **$1.977 \pm 0.161$** ($\gamma = -0.017$) |
| **2D XY — orientation, hot disordered** ($T = 2.0 > T_{\text{BKT}}$) | $2.77$ / $2.78$ | $2.21$ / $2.12$ ($t=6$) | **$1.99$ / $1.99$** ($t=24$) | **$2.046 \pm 0.191$** ($\gamma = +0.016$) |
| **2D XY — orientation, cold ordered** ($T = 0.25 < T_{\text{BKT}}$) | $2.80$ / $2.76$ | $2.78$ / $2.78$ ($t=6$) | $2.14$ / $2.15$ ($t=24$) | **$2.157 \pm 0.191$**\* (endpoint drift; see below) |
| **2D XY — energy, hot chaotic** ($T = 1.2$ vs $3.0 > T_{\text{BKT}}$) | $2.75$ / $2.37$ | $2.75$ / $2.40$ ($t=6$) | **$2.75$ / $2.35$** ($t=24$) | **$1.953 \pm 0.172$** ($\gamma = -0.015$) |

*\*Cold-XY endpoint (`2.157 ± 0.191`, $\gamma = +0.068$):* In an isolated $8\times 8$ continuous XY block, conserved total angular momentum $P_{\text{tot}} = \sum p_i$ drives a steady center-of-mass phase drift $\bar\theta(t) = \bar\theta(0) + \Omega t$ across the calibration window ($\Delta t = 30.7$). Evaluating the *last* sample against the window median therefore picks up a monotone drift (`corr(end, X_p) = -0.41`) that flips $X$ and $Y$ together—a visible $\Delta Z$ drift signature in setting logs. **Post-hoc diagnostics** chosen after inspecting this anomaly confirm the cause: evaluating the symmetric mid-window sample gives $S = 2.025$ ($1.959$ after aging to $800$ burn-in steps), pinning the zero mode ($P_{\text{tot}} = 0$) gives $S = 1.967$, and consecutive-sample high-pass differencing gives $S = 2.029$.

### 6c. Causally separated contiguous sheets (inter-domain mixing)

Placing Wing A, Wing B, and $\Lambda$ on three **separate** contiguous $(18f)\times(18f)$ sheets (zero cross-wing causal contact, conserved energy encoding, multi-source per-wing readout) shows how internal mixing within a wing erases domain boundaries:
- **Contiguous 2D Q2R ($g = 2$, $M = 324$):** $S_{XY}(\text{blk})$ crosses $2.00$ at $t \approx 5$ ($f = 4$: $2.31 \to 2.00$), $t \approx 40$ ($f = 8$: $2.75 \to 2.04$), and $t \approx 320$ ($f = 16$: $2.76 \to 2.01$). The crossing time scales roughly as **$f^3$** ($\times 8$ per doubling); we report this scaling empirically without attributing it to pure $f^2/D$ diffusion (finite-size initial SNR at $f = 4$ and slower transport in cold domains are not separated here). Late-time dips to $S \approx 1.85$ arise from Baxter–Wu's distance-3 same-sublattice 2-point correlation (`+0.176`), which leaks into smoothed $X, Y$ (`E[X_sm Y_sm] = +0.36`, a visible $\Delta Z$ signature).
- **Contiguous 2D XY ($T = 1.2$ vs. $3.0$, $g = 2$):** at $f = 4$, energy contrast `corr_E` decays $+0.692 \to +0.487\;(t=12) \to +0.281\;(t=48)$ with $S_{XY}(\text{blk}) = 2.375 \to 2.010$; at $f = 8$, `corr_E` decays $+0.885 \to +0.782\;(t=24) \to +0.704\;(t=48)$ with $S_{XY}(\text{blk}) = 2.755 \to 2.398$.

In all tested configurations, single-universe $S > 2$ survived chaotic emission only when (a) the stretched patch imprinted on a conserved density or slow order parameter, (b) consecutive trials drew from **distinct** stretched domains against a run-wide threshold, and (c) internal inter-domain mixing had not yet erased domain boundaries.

### 6d. Exclusion entry and general mechanism

**Exclusion Entry — Forward Inflated Early State Feeding Chaotic Emitters**
- **Model class:** Pre-inflation correlated patch (2D Baxter–Wu at $T = 1.05\,T_c$, stretched by $f$, B2-style measurement dependence) feeding chaotic time-reversible emitters, tested across discrete 2D Q2R and continuous symplectic 2D Hamiltonian XY rotors.
- **Experiment:** Rauch et al., *Phys. Rev. Lett.* **121**, 080403 (2018), `arXiv:1808.05966` (verified from source in `notes/NOTE_bell_experiments.md` and `verification/experiments/bell_experiments.json`) — **one fixed high-redshift quasar per wing**, many photons per quasar, real-time wavelength settings yielding $S = 2.6457$ (pair 1, 17,633 coincidences, 7.78 Gyr nearer lookback, $9.3\sigma$, joint fractions `0.1486, 0.2774, 0.2018, 0.3721`, $\chi^2$ independence $p = 0.698$) and $S = 2.6281$ (pair 2, 12,420 coincidences, 3.22 Gyr nearer lookback).
- **Operative condition (one source per wing):** The exclusion rests on **all trials on a wing coming from one source**, not on whether each dichroic cutoff was median-calibrated per quasar. With one source per wing, any correlation stored in modes slower than the run is constant across the run: left uncalibrated, it appears only as a fixed marginal bias in the setting frequencies (as in Rauch's non-uniform pair fractions), not as trial-to-trial variation, so it still cannot produce Bell violation; per-source calibration merely re-centres it.
- **Verdict:** **Excluded** within the tested model class by Rauch et al. (2018). Single-source runs drop to $S = 1.95\text{–}2.05$ across all stationary encodings in both Q2R and 2D XY (with the sole non-stationary cold-XY endpoint `2.157` traced to a conserved-momentum zero-mode drift that would itself appear in setting logs as a $\Delta Z$ shift).
- **Testable design prediction:** This model class predicts Bell violation when each trial draws from a different stretched source (multi-source run) and none when all trials on a wing share one source (single-source run). Quantum mechanics predicts no difference, and existing single-quasar-per-side data already match quantum mechanics.

**General structural mechanism and open loopholes:** Although the numerical test uses a specific pre-inflation start (Baxter–Wu with B2-style measurement dependence), the underlying obstruction is general:
1. Any correlation stored in emitter modes **slower than the experimental run** (conserved densities, order parameters, stretched large-scale modes) is effectively constant within a single-source run and cannot supply trial-to-trial setting variation (with or without calibration).
2. Any correlation stored in **faster modes** (photon-to-photon colour or polarisation microphysics) must survive the emitter's chaotic scrambling. Any intermediate-timescale drift appears directly in setting logs as a time-varying $\Delta Z$ bias.

What remains open for a deterministic superdeterministic account of single-source cosmic Bell tests is therefore one of two specific loopholes: **(a) non-chaotic, integrable emitters** that do not scramble fast modes, or **(b) a special start arranged inside each emission event's backward light cone** (returning to the special-start class rather than the simple inflated-patch picture).
