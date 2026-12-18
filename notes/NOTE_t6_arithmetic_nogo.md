# Arithmetic No-Go for Exact Determinism in the Free T6 Quantum Cellular Automaton

Proofs: Neon. Lean: `lean/BellCeilings/T6ArithmeticNoGo.lean`, `lean/BellCeilings/T6FiniteOrder.lean`.
17 December 2026; status updated 18 December 2026.

## Status

- **Checked in Lean:**
  - the trace formulas, computed from the explicit brickwork matrix (`t6_trace_W`, `t6_trace_W_sq`), and the
    elimination identity (`elimination_identity`);
  - Part 1 (`t6_rational_nogo`, `t6_matrix_rational_nogo`);
  - no similarity to an integer matrix over $\mathbb{R}$ or $\mathbb{C}$ (`t6_no_integer_similarity`,
    `t6_no_complex_integer_similarity`);
  - no finite order (`t6_no_finite_order`, `t6_no_finite_order_real`);
  - no finite-order dilation with ancillas (`t6_no_finite_order_dilation`), also up to a global phase
    (`t6_no_phase_finite_order`, `t6_no_phase_dilation`);
  - the inequality step of Part 2, given $|T_1(N, \tilde c)| \le N + 1$ (`t6_conjugate_N_bound`,
    `t6_sqrt2_minus_1_unique`).
- **On paper:**
  - in Part 2, the existence of a conjugate $\tilde c$ with $|\tilde c| > 1$ (Kronecker's theorem) and the Galois step
    giving $|T_1(N, \tilde c)| \le N + 1$;
  - that a unitary $W$ which is the compression $V^\dagger P V$ of a unitary $P$ satisfies $PV = VW$ (the Lean dilation
    theorems assume $PV = VW$);
  - Part 3, which is a proof sketch.
- **Numerical:** `verification/verify_all.py` checks the trace formulas on explicit matrices, the elimination identity,
  and Part 1 for denominators $d \le 30$ and $N \le 30$.

---

## Model

Consider the 1D free T6 brickwork quantum cellular automaton on $N$ sites, with open boundaries and $N + 1$ domain-wall bonds. A site is rotated by $R_y(\theta)$ when exactly one of its neighbours is live. Write $c = \cos(\theta/2) \in (-1, 1) \setminus \{0\}$ and $s = \sin(\theta/2)$. On the single-wall sector, one brickwork step is the orthogonal matrix $W = G_{\text{odd}} G_{\text{even}} \in SO(N+1)$. Here $G_{\text{even}}$ couples the bond pairs $\{0,1\}, \{2,3\}, \dots$ and $G_{\text{odd}}$ couples $\{1,2\}, \{3,4\}, \dots$, each by the $2 \times 2$ block $\begin{pmatrix} c & -s \\ s & c \end{pmatrix}$. The free-fermion structure of this class of rules was found by Hillberry et al. (arXiv:2404.02994).

**Exact determinism.** Call the evolution exactly deterministic if $W$ is the restriction of a finite-order matrix $P$ to an isometrically embedded invariant subspace: $PV = VW$ with $V^\dagger V = 1$ and $P^m = 1$ for some $m \ge 1$. The matrix $P$ can be of any size, so ancillas are allowed. A permutation or signed permutation is the main example; $P^m = \lambda \cdot 1$ with $|\lambda| = 1$ covers a global phase. Exact determinism forces $W^m = 1$, so every eigenvalue of $W$ is a root of unity. Every power sum $\operatorname{Tr}(W^k)$ is then an algebraic integer, and a rational integer when $c \in \mathbb{Q}$.

## Theorem (T6 arithmetic no-go)

For every $N \ge 2$, the traces of $W$ and $W^2$ are
$$T_1(N, c) := \operatorname{Tr}(W) = (N - 1)c^2 + 2c, \qquad T_2(N, c) := \operatorname{Tr}(W^2) = (3N - 5)c^4 + 4c^3 - (2N - 6)c^2 - 4c,$$
and they satisfy the $N$-independent elimination identity
$$T_2 + 2 T_1 \;=\; c^2\big(3 T_1 + 4 - 2c - 2c^2\big).$$

1. **Part 1 (rational cosines, every $N \ge 2$).** Let $c = a/d$ with $\gcd(a, d) = 1$ and $d \ge 2$. For every $N \ge 2$, at least one of $T_1(N, c)$ and $T_2(N, c)$ is not an integer. More precisely, if $T_1 \in \mathbb{Z}$, then for every prime $p \mid d$, with $e = v_p(d) \ge 1$,
   $$v_p(T_2) \;=\; v_p(2) - 4e \;\le\; -3.$$
   Hence no rational $c \in (-1, 1) \setminus \{0\}$ makes the free T6 automaton exactly deterministic, for any $N \ge 2$, with or without ancillas and global phase. At $N = 1$, $W$ is the single rotation by $\theta/2$. By Niven's theorem the only rational cosines of rational angles in $(-1, 1) \setminus \{0\}$ are $\pm\frac12$, where $W$ has order 6 ($c = \frac12$) or 3 ($c = -\frac12$).

2. **Part 2 (algebraic-integer cosines).** At $N = 2$, $W \in SO(3)$ is a rotation by an angle $\alpha$ with $1 + 2\cos\alpha = c^2 + 2c$, that is $(c + 1)^2 = 4\cos^2(\alpha/2)$. This gives an infinite family of finite-order exceptions $c = 2|\cos(\alpha/2)| - 1$ with $\alpha/2\pi$ rational and $|c| < 1$; for example $c = \sqrt{2} - 1$ has order 4. However, suppose $c \in (-1, 1) \setminus \{0\}$ is an algebraic integer and every eigenvalue of $W$ is a root of unity. Then $c$ has a Galois conjugate $\tilde{c}$ with $|\tilde{c}| > 1$, and
   $$N \;\le\; \frac{|\tilde{c}| + 1}{|\tilde{c}| - 1}.$$
   For $c = \sqrt{2} - 1$, $|\tilde{c}| = \sqrt{2} + 1$ gives $N \le 1 + \sqrt{2} \approx 2.414$, so $N = 2$ is its only exception.

3. **Part 3 (every fixed angle, large $N$; proof sketch).** For every fixed $c \in (-1, 1) \setminus \{0\}$, whether rational, algebraic or transcendental, there is $N_0(\theta) < \infty$ such that exact determinism fails for all $N > N_0(\theta)$. The examples include the algebraic non-integer $c = 1/\sqrt{2}$ at $\theta = \pi/2$. The sketch has four ingredients:
   - the characteristic polynomial of $W$ in $\mathbb{Q}(c)[x]$, and simplicity of its eigenvalues;
   - the Weyl spectral band edge, which leaves at most 2 eigenvalues in the forbidden arc $\cos\omega < 2c^2 - 1$;
   - Kronecker–Weber;
   - counting Möbius orbits.

   The sketch gives no explicit $N_0$ and has not been written out in full or formalized.
   A numerical search for finite-order exceptions with $c \neq 0$ found none for $N = 3, 4$ (orders up to 90) or $N = 5$–$8$ (orders up to 42), against 1,238 at $N = 2$. The search looked for sign changes and can miss tangential roots.

---

## Proofs

- **Traces.** The diagonal of $W$ is $c$ at the two boundary bonds and $c^2$ at the $N - 1$ interior bonds, which gives $T_1$. $T_2$ follows by expanding $\operatorname{Tr}(W^2) = \sum_{i,j} W_{ij} W_{ji}$; only pairs of bonds at distance at most 1 contribute. Both formulas are proved from the explicit matrices in Lean, for any commutative ring and $c^2 + s^2 = 1$.
- **Elimination identity.** Substituting $(N - 1)c^2 = T_1 - 2c$ into $T_2$ eliminates $N$; this is a polynomial identity in $\mathbb{Z}[N, c]$.
- **Part 1.** Suppose $c = a/d$ in lowest terms with $d \ge 2$, and $T_1, T_2 \in \mathbb{Z}$. Multiplying the elimination identity by $d^4$ gives
  $$d^4 (T_2 + 2 T_1) \;=\; a^2 \big((3 T_1 + 4) d^2 - 2 a d - 2 a^2\big).$$
  Let $p$ be a prime dividing $d$. Then $p^2$ divides the left side and $a^2(3T_1 + 4)d^2$, so $p^2 \mid 2a^3(a + d)$. Since $p \mid d$ and $p \nmid a$, also $p \nmid a + d$, hence $p^2 \mid 2$, which is impossible. Tracking valuations instead gives $v_p(T_2) = v_p(2) - 4e$.
- **No finite order.** If $W^m = 1$, the eigenvalues of $W$ are roots of unity, so $T_1$ and $T_2$ are sums of roots of unity and therefore algebraic integers. They are rational, so they are integers, contradicting Part 1.
- **Dilations and phase.** If $PV = VW$, $V^\dagger V = 1$ and $P^m = 1$, then $V W^m = P^m V = V$, and multiplying by $V^\dagger$ gives $W^m = 1$. If instead $P^m = \lambda \cdot 1$ with $|\lambda| = 1$, the same argument gives $W^m = \lambda \cdot 1$. Since $W$ is real, $\lambda$ is real, so $\lambda = \pm 1$ and $W^{2m} = 1$.
- **Part 2.** A field embedding $\sigma$ with $\sigma(c) = \tilde c$ maps the $N + 1$ eigenvalues of $W$, which are roots of unity, to roots of unity. It also maps $T_1(N, c)$ to $T_1(N, \tilde c)$, because $T_1$ has integer coefficients. Hence $|(N - 1)\tilde{c}^2 + 2\tilde{c}| \le N + 1$. With $r = |\tilde c| > 1$, the reverse triangle inequality gives $(N - 1)r^2 - 2r \le N + 1$, that is
  $$N(r^2 - 1) \;\le\; r^2 + 2r + 1 \;=\; (r + 1)^2, \qquad\text{so}\qquad N \;\le\; \frac{r + 1}{r - 1}.$$
  A conjugate with $|\tilde c| > 1$ exists by Kronecker's theorem. An algebraic integer whose conjugates all have absolute value at most 1 is 0 or a root of unity, and no real root of unity lies in $(-1, 1) \setminus \{0\}$.
