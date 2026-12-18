# Brief for Code Agent: Exact D1 Resolution (Telescoping Proofs) & Next Steps

Date: 17 December 2026  
Builds on: `BRIEF_goal.md`, `SPEC_no_roles.md`, `PREREG_D1.md`, `d1_ballistic.py`, `d1_scaling.py`

---

## 1. Summary of Theoretical Resolution (Role-Free Uniform Rules)

We impose the **strict Bell-scenario condition** on a translation-invariant $m$-channel ballistic rule ($V_B = T \cdot V_A$, $T = z^{\Delta x}(1+z)^{\Delta y} \neq 1$) over the 2D linear fractal start:
- $L_1(A, X) \le t < L_1(B, X)$ with $e_X \in V_A$ (gap $g_B = L_1(B, X) - t \ge 1$);
- $L_1(B, Y) \le t < L_1(A, Y)$ with $e_Y \in V_B$ (gap $g_A = L_1(A, Y) - t \ge 1$);
- Marginals independent of the distant setting ($\delta_{\text{NS}} = 0$).

Under this condition, **two exact theorems close the reach and pure-cosine questions** (so we can skip the random angle-rule sweep):

### Theorem 1 (Binary cells: $\sup S_{\text{Bool}}(m)$)
1. **$\sup S_{\text{Bool}}(3) = 2$** (proved across all 3 $\mathbb{F}_2[T]$-module partitions $(1,1,1), (2,1), (3)$ and all 256 Boolean tables; relaxed $\phi \in [-1,1]^8$ can reach $2.5$ algebraically on $(3)$).
2. **$\sup S_{\text{Bool}}(4) = 3$** (exhaustive over all 65,536 Boolean tables across all 5 partitions: $(1,1,1,1),(2,1,1) \le 2$; $(2,2),(3,1) \le 2.5$; on $(4)$, zero pairs lie in $(3, 4)$ and the only pairs hitting $S = 4$ fail either single-cell realizability or the $L_1$ light-cone valuation bound; $S = 3$ is attained by `f = 0000111111010010`).
3. **$\lim_{m \to \infty} \sup S_{\text{Bool}}(m) = 4$** via an explicit realisable construction at arbitrary dyadic gap $g = 2^{r+1}$ with exact isotropic correlator $E(x, y) = p_{\text{hit}}\,(-1)^{xy}$ and $\delta_{\text{NS}} = 0$.

### Theorem 2 (Angle cells: pure first harmonic $\lambda \cos(\Delta)$)
1. **Continuous angles $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$, deterministic $\phi: \mathbb{T}^m \to \{\pm 1\}$:** **$\sup_m \lambda = 1$** ($S \to 2\sqrt{2}$, cleanly exceeding $\lambda > 1/\sqrt{2}$), with **exact** pure first harmonic $E(a, b) = p_{\text{hit}}\cos(a - b)$ (zero higher harmonics on every branch) and exact $\delta_{\text{NS}} = 0$, at every gap $g \ge 2$.
2. **Finite $\mathbb{Z}_M$, deterministic $\phi: \mathbb{Z}_M^m \to \{\pm 1\}$:**
   - **$M \notin \{1, 2, 3, 4, 6\}$** ($M = 5, 7, 8, 12, 16, \dots$): exact pure cosine ($\lambda \neq 0$) is **strictly impossible** at any $m$ by Niven's theorem ($E(a,b) \in \mathbb{Q}$ while $2\cos(2\pi/M) \notin \mathbb{Q}$); approximate pure cosines (error $O(M^{-r})$ using $r$ threshold chains) still reach $\sup_m \lambda = 1$.
   - **$M = 6$:** exact deterministic pure cosine ($\cos(2\pi k/6) \in \{1, \pm\frac{1}{2}, -1\}$) exists and achieves **$\sup_m \lambda = 1$** ($S \to 2.5$).
3. **Finite $m$ strict ceiling:** For deterministic $\phi: \mathbb{T}^m \to \{\pm 1\}$ with $4(e_X - e_Y) \notin V_B$, exact $\lambda = 1$ is never attained at finite $m$ (Parseval + coset-squaring forces the $2\alpha_* + U_0$ Fourier component to vanish).

### Structural takeaway
Roles and designated outcome cells are **not** required to approach either $S = 4$ (binary) or $E(a, b) = \cos(a - b)$, $S = 2\sqrt{2}$ (angles). However, **nothing in uniformity, no-signalling, reversibility, symmetry, or the fractal start selects $2\sqrt{2}$**: the exact same telescoping architecture accepts any target kernel $\chi(a - b, \tau)$ — plugging in $(-1)^{xy}$ yields $S \to 4$, and plugging in $\cos(a - b)$ yields $S \to 2\sqrt{2}$.

---

## 2. Explicit Construction to Verify Directly on the 2D Lattice

### A. Realisable Bell-scenario shift chain
- **Binary ($\mathbb{F}_2$, Newman–Moore $s(y+1,x) = s(y,x) \oplus s(y,x+1)$):**
  Base scale ($g = 2$, scales by any $2^r$ via coordinate doubling):
  - $t = 2K$, $X = (0, 0)$, $Y = (0, 2)$, $A = (2K, 0)$, $B = (2K, 2)$ ($\Delta = (0, 2)$, $T = z^2$).
  - Light cones: $L_1(A, X) = L_1(B, Y) = 2K = t$; $L_1(A, Y) = L_1(B, X) = 2K + 2$ ($g_A = g_B = 2$).
  - $m = K + 1$ vertical ballistic offsets $\{(-2K + 2j, 0) : j = 0, \dots, K\}$ (all $L_1 \le t$).
  - Because $(2j, 0) = (1+z^2)^j$, applying the same $\mathbb{F}_2$ Pascal inverse at $A$ and $B$ recovers:
    $$u_A = (v_0, v_1, \dots, v_{m-1}) = (X, Y, w_4, \dots, w_{2K}), \qquad u_B = (v_1, v_2, \dots, v_m) = (Y, w_4, \dots, w_{2K+2}).$$

- **Angles ($\mathbb{T}$ or $\mathbb{Z}_M$, additive $s(y+1,x) = s(y,x) + s(y,x+1)$):**
  For any gap $g \ge 2$ ($g = 2$ for $\mathbb{T}$, $g = 3$ for exact $\mathbb{Z}_6$):
  - $t = gK$, $X = (0, 0) = w_0$, $Y = (0, g) = w_g$, $A = (gK, 0)$, $B = (gK, g)$ ($g_A = g_B = g$).
  - Vertical ballistic column $\{(j - gK, 0) : j = 0, \dots, gK\}$ (all $L_1 \le t$).
  - Exact integer Pascal inverse $w_i = \sum_{j=0}^i (-1)^{i-j}\binom{i}{j} s(j, x)$ recovers $w_0, \dots, w_{gK}$ at $A$ and $w_g, \dots, w_{gK+g}$ at $B$.
  - Sub-chains $v_j := w_{gj}$ ($v_0 = a, v_1 = b$) and $\tau_j := w_{gj+1}$ (plus $\tau^{(2)}_j := w_{gj+2}$ for $\mathbb{Z}_6$) are disjoint, i.i.d. uniform, and shift by $+1$ from $A$ to $B$.
  - *(Note: for large $K$ on $\mathbb{T}$, floating-point $\binom{i}{j}$ overflows around $i \sim 50$; verify the 2D grid recovery directly at small $K$, e.g. $K \le 12$, and test larger $L$ in shift-chain coordinates or exact modular arithmetic on $\mathbb{Z}_6$.)*

### B. Exact telescoping + Rokhlin-marker rule (zero-leak indexing)
Fix $L \ge 2$, marker length $\ell \ge 2$, and marker window $[L+5,\; m - 1]$ (width $W = m - L - 5$). Three index blocks are strictly disjoint across both $A$ and $B$:
- Active telescoping block: physical indices $0, \dots, L + 2$;
- Disjoint fallback bit: slot $L + 3$ (physical $L+3$ at $A$, $L+4$ at $B$);
- Disjoint marker window: slots $L + 5, \dots, m - 1$ (physical $L+5, \dots, m$).

Search for the **last** index $k^* \in \{L+5, \dots, m - \ell\}$ matching the marker `(1, ..., 1, 0)` of length $\ell$ (using sign bits $\mathbf{1}[v_k \ge \pi]$ for $\mathbb{T}$ or $\mathbf{1}[v_k \ge 3]$ for $\mathbb{Z}_6$). Set $r = (k^* - (L+5)) \bmod L$:
- **Binary:** output $f_r(u) = u_{r+2} \oplus \bigoplus_{j=0}^{r-1} u_j u_{j+1}$ (or fallback $u_{L+3}$ if no marker found).
- **Angles ($\mathbb{T}$):** with $\chi(\theta, \tau) = \operatorname{sgn}(\cos\theta - (\tau/\pi - 1))$, output $\psi_r(v, \tau) = \operatorname{sgn}(\sin v_{r+2})\prod_{j=0}^{r-1}\chi(v_j - v_{j+1}, \tau_j)$ (or fallback $\operatorname{sgn}(\sin v_{L+3})$).
- **Exact $\mathbb{Z}_6$:** replace $\chi$ by $\chi_6(\Delta, \tau^{(1)}, \tau^{(2)}) \in \{\pm 1\}$ using the 2 parity bits $(\tau^{(1)} \bmod 2, \tau^{(2)} \bmod 2)$ to give exact mean $\cos(2\pi\Delta/6) \in \{1, \frac{1}{2}, -\frac{1}{2}, -1\}$.

**Why zero higher harmonics / zero signalling hold identically:**
- Whenever $r(A) = r(B) + 1$ (both found), every factor except $j = 0$ cancels identically, giving $X \cdot Y$ (binary) or $\chi(a-b, \tau_0)$ (mean $\cos(a-b)$).
- On *every* other event (wrap-around $r(A) = 0$, boundary mismatch, or fallback), the strictly largest physical index among $\{r(A)+2,\, r(B)+3,\, L+3,\, L+4\}$ appears once as an independent balanced sign, forcing conditional expectation $= 0$ identically.

---

## 3. Concrete Action Items for Code Agent

1. **Fix [d1_ballistic.py](file:///Users/drew/alphaomega/qca-experiments/d1_ballistic.py) window & close D1:**
   - Line 40 (`L1(c, X) <= t + 2`) clipped the doubled pair from [d1_scaling.py](file:///Users/drew/alphaomega/qca-experiments/d1_scaling.py) at $t \ge 4$. Remove that cap and enforce the strict Bell condition ($L_1(A, X) \le t < L_1(B, X)$, $L_1(B, Y) \le t < L_1(A, Y)$, $e_X \in V_A, e_Y \in V_B$, $\delta_{\text{NS}} = 0$).
   - Verify the exact telescoping + marker construction (binary at $L = 4, 8, 16$ checking $S > 3.3, 3.5$; $\mathbb{T}$ and exact $\mathbb{Z}_6$ at $L = 6, 12$ checking $\lambda > 0.77, 0.90 > 1/\sqrt{2}$ and higher harmonics $= 0$ within sampling error), plus **2D grid Pascal-inversion end-to-end check** on a small lattice, and **product & shuffled controls** (quoting the local max $S \le 2$ alongside).
   - Write up D1 cleanly in `findings_tensor_geometry.md` (including the random-rule negative result once $\delta_{\text{NS}} = 0$ is enforced, the $m = 3 \to 2$, $m = 4 \to 3$ ladder, and Theorems 1–2).
   - **Skip D2's random angle-rule sweep** (settled by Theorem 2).

2. **Move directly to D3 (Beyond GHZ, per [SPEC_no_roles.md](file:///Users/drew/alphaomega/qca-experiments/SPEC_no_roles.md)):**
   - Use the exact same four C6 measures (law description, cells read/generated, bits per cell, tolerated defect rate) for $n = 3 \dots 8$.
   - Compare four target state families to test the tensor-geometry hierarchy cleanly:
     1. **GHZ** (C6 reference);
     2. **Stabilizer / Clifford** circuits;
     3. **Free-fermion T6 ($\theta = \theta_P$, half filling)** — non-stabilizer, exact $\langle 2^m, 2^m, 2^m\rangle$ matrix-multiplication tensor with closed Majorana slice algebra (`closure_err = 0`), testing whether readout cost tracks entanglement rank or Gaussian closure;
     4. **Interacting $\phi = \theta_P$ T6 and Haar/random circuits** at several depths.
   - Report scaling of both **setting delivery** (expected $O(n)$ across all four) and **local readout law** (description bytes, Fourier/Pauli sparsity, compute per trial) against $n$ and depth, clearly stating that any constructive method is an upper bound on the cost.
