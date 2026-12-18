# Arithmetic No-Go for Exact Determinism in the Free T6 Quantum Cellular Automaton

Proofs: Neon (Parts 1–2, plus Part 3 Galois-orbit bound). Numerical checks: `e7_arithmetic_obstruction.py`, `review_theorem2_check.py`, `review_theorem2_part3.py`.
17 December 2026.

---

## Model & Statement

Consider the 1D free T6 brickwork quantum cellular automaton on $N$ sites (open boundaries, $N + 1$ domain-wall bonds) with single-site rotation $R_y(\theta)$ controlled on having exactly one live neighbor, parameterized by $c = \cos(\theta/2) \in (-1, 1) \setminus \{0\}$ and $s = \sin(\theta/2)$. On the single-wall sector, the one-step brickwork evolution is the orthogonal matrix $W = G_{\text{odd}} G_{\text{even}} \in SO(N+1)$, where $G_{\text{even}}$ couples pairs $\{0,1\}, \{2,3\}, \dots$ and $G_{\text{odd}}$ couples $\{1,2\}, \{3,4\}, \dots$ by $2 \times 2$ blocks $\begin{pmatrix} c & -s \\ s & c \end{pmatrix}$.

Exact determinism in any basis (including with arbitrary hidden ancillas) requires $W$ to have finite order—equivalently, every eigenvalue of $W$ is a root of unity, so in particular $\operatorname{Tr}(W), \operatorname{Tr}(W^2) \in \mathbb{Z}$ (and more generally every power sum $\operatorname{Tr}(W^k)$ is an algebraic integer, hence rational integer when $c \in \mathbb{Q}$).

### Theorem (T6 Arithmetic No-Go)

For every $N \ge 2$, the traces of $W$ and $W^2$ are:
$$T_1(N, c) := \operatorname{Tr}(W) = (N - 1)c^2 + 2c, \qquad T_2(N, c) := \operatorname{Tr}(W^2) = (3N - 5)c^4 + 4c^3 - (2N - 6)c^2 - 4c,$$
which satisfy the $N$-independent elimination identity:
$$T_2 + 2 T_1 \;=\; c^2\!\big(3 T_1 + 4 - 2c - 2c^2\big).$$

1. **Part 1 (Rational cosines — no exceptions for any $N \ge 2$):**
   For every rational $c = a/d \in \mathbb{Q}$ ($\gcd(a, d) = 1$, $d \ge 2$) and every $N \ge 2$, at least one of $T_1(N, c)$ and $T_2(N, c)$ is **not an integer**. Specifically, if $T_1 \in \mathbb{Z}$, then for every prime $p \mid d$ (with $e = v_p(d) \ge 1$),
   $$v_p(T_2) \;=\; v_p(2) - 4e \;\le\; -3 \;<\; 0.$$
   In particular, no rational cosine $c \in (-1, 1) \setminus \{0\}$ yields an exactly deterministic free T6 automaton for any $N \ge 2$. (At $N = 1$, $T_1 = 2c \notin \mathbb{Z}$ for all odd $d \ge 3$, and for $d = 2$ only $c = \pm 1/2$ gives $T_1 = \pm 1$ with $W$ of order $6$.)

2. **Part 2 (Algebraic-integer cosines — explicit $N$-bound and $N = 2$ exceptions):**
   At $N = 2$, $W \in SO(3)$ is a rotation by $\alpha$ with $1 + 2\cos\alpha = c^2 + 2c$, yielding an infinite family of exact finite-order exceptions $c = 2\cos(\alpha/2) - 1$ for rational $\alpha/(2\pi)$ with $|c| < 1$ (e.g. $c = \sqrt{2} - 1$ of order $4$). However, if $c \in (-1, 1) \setminus \{0\}$ is an algebraic integer and all eigenvalues of $W$ are roots of unity, then $c$ has some Galois conjugate $\tilde{c} = \sigma(c)$ with $|\tilde{c}| > 1$, and exact determinism forces the explicit upper bound
   $$N \;\le\; \frac{|\tilde{c}| + 1}{|\tilde{c}| - 1}.$$
   For $c = \sqrt{2} - 1$, $|\tilde{c}| = \sqrt{2} + 1$, giving $N \le \frac{\sqrt{2}+2}{\sqrt{2}} = 1 + \sqrt{2} \approx 2.414$, so **$N = 2$ is its unique exception**.

3. **Part 3 (Every fixed angle $\theta \notin \{0, \pi\}\pmod{2\pi}$ — finitely many $N$):**
   For every fixed $c \in (-1, 1) \setminus \{0\}$ (rational, algebraic non-integer such as $c = 1/\sqrt{2}$ at $\theta = \pi/2$, algebraic integer, or transcendental), there exists $N_0(\theta) < \infty$ such that exact determinism fails for all $N > N_0(\theta)$ (proved via characteristic polynomial in $\mathbb{Q}(c)[x]$, eigenvalue simplicity, Weyl spectral band edge leaving at most $2$ eigenvalues in the forbidden arc $\cos\omega < 2c^2 - 1$, and Kronecker–Weber + Möbius orbit counting).

---

## Proof Summary (Formalized in `lean/BellCeilings/T6ArithmeticNoGo.lean`)

- **Elimination identity:** Direct polynomial identity in $\mathbb{Q}[N, c]$:
  $$T_2(N, c) + 2 T_1(N, c) = c^2\big(3 T_1(N, c) + 4 - 2c - 2c^2\big).$$
- **Part 1 (Divisibility / $p$-adic obstruction):** Suppose $c = a/d$ ($\gcd(a, d) = 1$, $d \ge 2$) and both $T_1, T_2 \in \mathbb{Z}$. Clearing denominators gives
  $$d^4 (T_2 + 2 T_1) \;=\; a^2 \big((3 T_1 + 4) d^2 - 2 a d - 2 a^2\big).$$
  Let $p$ be any prime divisor of $d$, with $e = v_p(d) \ge 1$. Since $\gcd(a, d) = 1$, $p \nmid a$. Thus $p^{2e} \mid d^4 (T_2 + 2 T_1)$ and $p^{2e} \mid (3T_1+4)d^2$, so $p^{2e} \mid a^2(2ad + 2a^2)$, hence $p^{2e} \mid 2(d + a)$. Since $e \ge 1$, $p \mid d$ and $p \nmid a \implies p \nmid (d + a)$. Thus $p^{2e} \mid 2$, impossible since $p^{2e} \ge 2^2 = 4 > 2$!
  *(Even cleaner for formalization: we don't even need $p$-adic valuations to get the contradiction—just $p^2 \mid 2$, impossible for every prime $p \ge 2$!)*
- **Part 2 (Explicit $N$-bound):** From $|(N - 1)\tilde{c}^2 + 2\tilde{c}| = |\sum_{j=0}^N \sigma(\lambda_j)| \le N + 1$ and the reverse triangle inequality $(N - 1)|\tilde{c}|^2 - 2|\tilde{c}| \le N + 1$, rearrange to $(|\tilde{c}| - 1)\big((|\tilde{c}| + 1)N - (|\tilde{c}| + 1)\big) \dots$: specifically
  $$N(|\tilde{c}|^2 - 1) \;\le\; |\tilde{c}|^2 + 2|\tilde{c}| + 1 \;=\; (|\tilde{c}| + 1)^2 \;\implies\; N \;\le\; \frac{|\tilde{c}| + 1}{|\tilde{c}| - 1}.$$
  *(Check that algebra!! $(N-1)r^2 - 2r \le N + 1 \iff N(r^2 - 1) \le r^2 + 2r + 1 = (r + 1)^2 \iff N \le \frac{(r+1)^2}{(r-1)(r+1)} = \frac{r+1}{r-1}$! Exact!!)*
