# Bell Correlations from One Uniform Rule on a Linear Fractal Start: Telescoping Constructions

Proofs: Neon. Numerical verification: the tensor-geometry project.
17 December 2026; rewritten from a working brief on 18 December 2026.

## Status

- **Verified numerically.** The telescoping and marker construction (Section 2) was checked by exact enumeration for small sizes, by Monte Carlo, and end to end on 2D starts, for binary cells, $\mathbb{Z}_6$ and continuous angles. An exhaustive scan of the four-channel ballistic family attains $S = 3$ and nothing higher, which agrees with $\sup S_{\text{Bool}}(4) = 3$. Details are in Section 3.
- **Not independently checked.**
  - The proofs that $\sup S_{\text{Bool}}(3) = 2$ and $\sup S_{\text{Bool}}(4) = 3$ for every channel set; the scans agree with both.
  - Theorem 2, item 3, which is given here as a proof sketch.
- No Lean formalization.

---

## Setting

Space-time is a 2D lattice of cells $s(y, x)$, and the start is linear. In the binary case this is the Newman–Moore rule $s(y+1, x) = s(y, x) \oplus s(y, x+1)$ over $\mathbb{F}_2$. In the angle case it is the additive rule $s(y+1, x) = s(y, x) + s(y, x+1)$ over $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$ or $\mathbb{Z}_M$. The settings $X, Y$ are cells of the start, and the outcomes are computed at cells $A, B$ at time $t$ by one translation-invariant local rule. That rule reads $m$ channels at fixed offsets, and nothing distinguishes the two wings.

In polynomial notation ($z$ for a horizontal shift, $1 + z$ for one row of the linear rule) let $V_A$ be the span of what $A$ reads. Then $B$ reads $V_B = T \cdot V_A$ with $T = z^{\Delta x}(1+z)^{\Delta y} \neq 1$. The **strict Bell-scenario conditions** are:
- *Light cones:* $L_1(A, X) \le t < L_1(B, X)$ with $e_X \in V_A$, a gap of $g_B = L_1(B, X) - t \ge 1$; and $L_1(B, Y) \le t < L_1(A, Y)$ with $e_Y \in V_B$, a gap of $g_A = L_1(A, Y) - t \ge 1$.
- *No signalling:* each wing's marginal is independent of the distant setting exactly, $\delta_{\text{NS}} = 0$.

The conditions matter. Under a weaker eligibility rule (the setting influences the outcome cell by time $t + 2$), random uniform rules appeared to reach $S$ up to 4. Those configurations fail the light-cone condition, because the outcome cell's past does not contain its own setting, so they are not Bell violations.

## 1. Results

### Theorem 1 (binary cells: $\sup S_{\text{Bool}}(m)$)
1. $\sup S_{\text{Bool}}(3) = 2$. This was proved across all three $\mathbb{F}_2[T]$-module partitions $(1,1,1)$, $(2,1)$, $(3)$ and all 256 Boolean tables. With relaxed outputs $\phi \in [-1, 1]^8$, the partition $(3)$ can reach 2.5 algebraically.
2. $\sup S_{\text{Bool}}(4) = 3$. This was found by an exhaustive search over all 65,536 Boolean tables and all five partitions:
   - $(1,1,1,1)$ and $(2,1,1)$ give at most 2, and $(2,2)$ and $(3,1)$ give at most 2.5;
   - on $(4)$ no pair lies in $(3, 4)$, and the pairs reaching $S = 4$ fail either single-cell realizability or the $L_1$ light-cone valuation bound;
   - $S = 3$ is attained by $f = $ `0000111111010010`.
3. $\lim_{m \to \infty} \sup S_{\text{Bool}}(m) = 4$. The proof is an explicit realizable construction at every dyadic gap $g = 2^{r+1}$. It has exact isotropic correlator $E(x, y) = p_{\text{hit}}\,(-1)^{xy}$ and $\delta_{\text{NS}} = 0$.

### Theorem 2 (angle cells: a pure first harmonic $\lambda \cos(a - b)$)
1. **Continuous angles, deterministic $\phi: \mathbb{T}^m \to \{\pm 1\}$.** $\sup_m \lambda = 1$, so $S \to 2\sqrt{2}$, at every gap $g \ge 2$. The correlator is an exact pure first harmonic $E(a, b) = p_{\text{hit}}\cos(a - b)$, with no higher harmonics on any branch, and $\delta_{\text{NS}} = 0$ exactly.
2. **Finite $\mathbb{Z}_M$, deterministic $\phi: \mathbb{Z}_M^m \to \{\pm 1\}$.**
   - For $M \notin \{1, 2, 3, 4, 6\}$ an exact pure cosine with $\lambda \neq 0$ is impossible at any $m$. Correlators of a deterministic rule on uniformly distributed finite inputs are rational. So $\lambda = E(a, a) \in \mathbb{Q}$, and $\cos(2\pi k/M) = E(a + k, a)/\lambda$ would be rational for every $k$. Niven's theorem rules that out unless $M \in \{1, 2, 3, 4, 6\}$. Approximate cosines, with error $O(M^{-r})$ using $r$ threshold chains, still reach $\sup_m \lambda = 1$.
   - For $M = 6$ an exact deterministic pure cosine exists, using $\cos(2\pi k/6) \in \{1, \pm\frac{1}{2}, -1\}$, and reaches $\sup_m \lambda = 1$ ($S \to 2.5$).
3. **No exact $\lambda = 1$ at finite $m$ (proof sketch).** Take a deterministic $\phi: \mathbb{T}^m \to \{\pm 1\}$ with $4(e_X - e_Y) \notin V_B$. Then $\lambda = 1$ is never attained exactly at finite $m$: Parseval together with coset squaring forces the $2\alpha_* + U_0$ Fourier component to vanish.

### What selects $2\sqrt{2}$
Neither designated roles nor designated outcome cells are needed to approach $S = 4$ (binary) or $E(a, b) = \cos(a - b)$ with $S = 2\sqrt{2}$ (angles). Nothing in uniformity, no-signalling, reversibility, symmetry or the fractal start selects $2\sqrt{2}$, either. The same telescoping architecture accepts any target kernel $\chi(a - b, \tau)$: $(-1)^{xy}$ gives $S \to 4$, and $\cos(a - b)$ gives $S \to 2\sqrt{2}$.

---

## 2. Construction

### A. A realizable shift chain
**Binary.** Base scale $g = 2$; coordinate doubling scales it by any $2^r$.
- Take $t = 2K$, $X = (0, 0)$, $Y = (0, 2)$, $A = (2K, 0)$, $B = (2K, 2)$; then $\Delta = (0, 2)$ and $T = z^2$.
- Light cones: $L_1(A, X) = L_1(B, Y) = 2K = t$ and $L_1(A, Y) = L_1(B, X) = 2K + 2$, so $g_A = g_B = 2$.
- The rule reads $m = K + 1$ vertical ballistic offsets $\{(-2K + 2j, 0) : j = 0, \dots, K\}$, all with $L_1 \le t$.
- Because $(2j, 0) = (1+z^2)^j$, the same $\mathbb{F}_2$ Pascal inverse at $A$ and at $B$ recovers
  $$u_A = (v_0, v_1, \dots, v_{m-1}) = (X, Y, w_4, \dots, w_{2K}), \qquad u_B = (v_1, v_2, \dots, v_m) = (Y, w_4, \dots, w_{2K+2}).$$

**Angles** ($\mathbb{T}$ or $\mathbb{Z}_M$, additive rule). Any gap $g \ge 2$ works: $g = 2$ for $\mathbb{T}$, $g = 3$ for exact $\mathbb{Z}_6$.
- Take $t = gK$, $X = (0, 0) = w_0$, $Y = (0, g) = w_g$, $A = (gK, 0)$, $B = (gK, g)$, so $g_A = g_B = g$.
- The rule reads the vertical ballistic column $\{(j - gK, 0) : j = 0, \dots, gK\}$, all with $L_1 \le t$.
- The integer Pascal inverse $w_i = \sum_{j=0}^i (-1)^{i-j}\binom{i}{j} s(j, x)$ recovers $w_0, \dots, w_{gK}$ at $A$ and $w_g, \dots, w_{gK+g}$ at $B$.
- The sub-chains $v_j := w_{gj}$ (with $v_0 = a$, $v_1 = b$) and $\tau_j := w_{gj+1}$ (plus $\tau^{(2)}_j := w_{gj+2}$ for $\mathbb{Z}_6$) are disjoint, i.i.d. uniform, and shift by one place from $A$ to $B$.

### B. Telescoping rule with a Rokhlin marker
Fix $L \ge 2$, a marker length $\ell \ge 2$, and the marker window $[L+5,\; m - 1]$, of width $W = m - L - 5$. Three index blocks are disjoint at both $A$ and $B$:
- the active telescoping block, physical indices $0, \dots, L + 2$;
- a fallback bit, slot $L + 3$ (physical $L+3$ at $A$, $L+4$ at $B$);
- the marker window, slots $L + 5, \dots, m - 1$ (physical $L+5, \dots, m$).

Find the last index $k^* \in \{L+5, \dots, m - \ell\}$ that matches the marker $(1, \dots, 1, 0)$ of length $\ell$. The marker is read from sign bits: $\mathbf{1}[v_k \ge \pi]$ for $\mathbb{T}$, or $\mathbf{1}[v_k \ge 3]$ for $\mathbb{Z}_6$. Set $r = (k^* - (L+5)) \bmod L$. The output is:
- **Binary:** $f_r(u) = u_{r+2} \oplus \bigoplus_{j=0}^{r-1} u_j u_{j+1}$, or the fallback $u_{L+3}$ if no marker is found.
- **Angles ($\mathbb{T}$):** with $\chi(\theta, \tau) = \operatorname{sgn}(\cos\theta - (\tau/\pi - 1))$, output $\psi_r(v, \tau) = \operatorname{sgn}(\sin v_{r+2})\prod_{j=0}^{r-1}\chi(v_j - v_{j+1}, \tau_j)$, or the fallback $\operatorname{sgn}(\sin v_{L+3})$.
- **Exact $\mathbb{Z}_6$:** replace $\chi$ by $\chi_6(\Delta, \tau^{(1)}, \tau^{(2)}) \in \{\pm 1\}$. It uses the two parity bits $(\tau^{(1)} \bmod 2, \tau^{(2)} \bmod 2)$ to give the exact mean $\cos(2\pi\Delta/6) \in \{1, \frac{1}{2}, -\frac{1}{2}, -1\}$.

**Why there are no higher harmonics and no signalling.**
- Whenever $r(A) = r(B) + 1$ (both markers found), every factor except $j = 0$ cancels. What remains is $X \cdot Y$ (binary) or $\chi(a-b, \tau_0)$, whose mean is $\cos(a-b)$.
- On every other event (wrap-around $r(A) = 0$, a boundary mismatch, or a fallback), the largest physical index among $\{r(A)+2,\, r(B)+3,\, L+3,\, L+4\}$ appears exactly once, as an independent balanced sign. That forces the conditional expectation to be exactly 0.

---

## 3. Numerical verification

**Strict-condition scans.**
- Random uniform 1-bit rule families, reversible or not, were rescanned at $t = 1, 2$ under the strict conditions. They give no Bell-type correlation: the best no-signalling held-out $S$ per family is 2.031, 2.015, 2.002, 2.043 and 0.995.
- The four-channel ballistic family was scanned exhaustively, over all 12,870 balanced tables, with $Y$ anywhere within $L_1 \le 8$ of $X$ at $t = 2, 4$, and at $L_1 \in \{8, 16\}$ at $t = 8$. The largest $S$ with $\delta_{\text{NS}} = 0$ under the strict conditions is exactly 3.000. It is attained at $g = t = 2, 4, 8$, for example by $f = $ `0001010111101010` with the outcome cells on their own setting cells. The relations are invariant under coordinate doubling, so $S = 3$ holds at every dyadic gap.

**The construction.**
- *Binary, exact enumeration* ($L = 2, 3, 4$; marker length 2; $m = 11$–$17$). $E(x, y) = p_{\text{hit}}(-1)^{xy}$ exactly, with $p_{\text{hit}} = 0.25$–$0.64$. Every other branch has $E = 0$ exactly, and $\delta_{\text{NS}} = 0$ exactly.
- *Binary, Monte Carlo* ($2 \times 10^5$ chains). $S$ rises toward 4 with the number of channels, and $\delta_{\text{NS}}$ stays at the sampling floor ($\le 0.016$). With a long marker window, $p_{\text{hit}} \approx (1 - 1/L)(1 - 2^{-\ell})$.

  | $L$ | $\ell = 2$ | 3 | 4 | 5 | 6 ($m = 521$–$533$) |
  |---|---|---|---|---|---|
  | 4 | 2.652 | 2.666 | 2.786 | 2.953 | 2.986 |
  | 8 | 2.957 | 3.230 | 3.323 | 3.397 | 3.444 |
  | 16 | 3.009 | 3.462 | 3.610 | 3.673 | 3.708 |

- *$\mathbb{Z}_6$, exact over the active block* for every marker branch ($L = 2, 3$). $E(a, b) = p_{\text{hit}}\cos(2\pi(a - b)/6)$ to $4 \times 10^{-16}$. Other branches are exactly 0, and the dependence of each marginal on the distant setting is exactly 0.
- *$\mathbb{Z}_6$ and continuous angles, Monte Carlo.* The first-harmonic amplitude equals $p_{\text{hit}}$, and the other harmonics are at most 0.01.
  - $\mathbb{Z}_6$: $\lambda = 0.83$ ($L = 6$) and $0.90$ ($L = 12$), so $S = 2.5\lambda$ up to 2.27.
  - Continuous angles: $\lambda = 0.82$ and $0.90$, so $S = 2\sqrt{2}\lambda$ up to 2.54.
- *End to end on 2D starts.* The rule was run on the binary Newman–Moore start ($A = (2K, 0)$, $B = (2K, 2)$) and on the additive $\mathbb{Z}_6$ start ($A = (3K, 0)$, $B = (3K, 3)$).
  - Inverting the column reads, by the $\mathbb{F}_2$ binomial transform or the integer inverse mod 6, matches the free row bit for bit.
  - The light-cone condition holds with gaps 2 and 3.
  - $S$ matches the chain values: 2.65, 2.67 and 3.22 at $m = 21, 41, 61$.
  - Product and shuffled starts give $|S| \le 0.05$, against a local maximum of 2.

The behaviour of these constructions under noise in the start is in `PROOF_feasibility.md` (F1) and its checks.
