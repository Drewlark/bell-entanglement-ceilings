# Reflection positivity and the Bell ceiling of mirror-symmetric laws

## Setting

A local all-at-once law with positive weights, mirror-symmetric about a plane between the two labs. Both labs use the same weights $M(x, a, u) \ge 0$, where $x$ is the setting, $a = \pm1$ the outcome and $u$ the state at the lab's side of the mirror. A crossing kernel $K(u, v) = K(v, u) \ge 0$ couples the two boundary states. Then
$$W = M K M^{\mathsf T},$$
where $W(i, j)$ is the weight of lab A reading $i = (x, a)$ and lab B reading $j = (y, b)$. The law's own measure samples the settings, so the setting-pair frequencies are $Z(x, y) = \langle F_x, K F_y\rangle$, with $F_x = M(x,+) + M(x,-)$. The correlators are $E(x, y) = \langle G_x, K G_y\rangle / Z(x, y)$, with $G_x = M(x,+) - M(x,-)$. Since $M \ge 0$, $\lvert G_x\rvert \le F_x$ entrywise.

A mirror through a plane of sites is the special case in which $K$ is diagonal on the plane's configurations (`NOTE_bell_experiments.md`, Section 3).

## Result: the crossing kernel's cone sets the ceiling

Assume the setting-pair frequencies are flat, $Z(x, y) = 1$ for every pair on a common angle set, equal settings included. Bell tests observe flat frequencies on the pairs they log. Flatness on equal-setting pairs is exactly what the common-angle test of `PROPOSAL_common_angle_bell_test.md` checks, and it is needed: a law that makes equal-setting pairs heavier can lengthen the vectors below past 1, and then the ceiling is gone.

| Crossing kernel $K$ | Name | Largest CHSH value with flat $Z$ |
|---|---|---|
| completely positive: $K = \sum_r k_r k_r^{\mathsf T}$, $k_r \ge 0$ | includes every mirror through sites | 2 (Bell) |
| positive semidefinite and non-negative | reflection positive | $2\sqrt2$ (Tsirelson) |
| non-negative only | mirror symmetry without reflection positivity | 4 |

**Completely positive (Lean, via the all-pairs lemma).** $W = \sum_r (M k_r)(M k_r)^{\mathsf T}$ is in the symmetric positive class, so the all-pairs lemma with $\Delta Z = 0$ gives $S \le 2$ (`chsh_le_all_pairs`).

**Reflection positive (Lean: `reflection_positive_chsh_le`).** Let $u_x = K^{1/2} G_x$. Because $K \ge 0$ entrywise and $\lvert G_x\rvert \le F_x$,
$$\lVert u_x\rVert^2 = \langle G_x, K G_x\rangle \le \langle \lvert G_x\rvert, K \lvert G_x\rvert\rangle \le \langle F_x, K F_x\rangle = Z(x, x) = 1.$$
So $E(x, y) = \langle u_x, u_y\rangle$ with every $u_x$ in the unit ball, and Tsirelson's argument applies:
$$S = \langle u_{x_0}, u_{y_0} - u_{y_1}\rangle + \langle u_{x_1}, u_{y_0} + u_{y_1}\rangle \le \lVert u_{y_0} - u_{y_1}\rVert + \lVert u_{y_0} + u_{y_1}\rVert \le \sqrt{2\,(2\lVert u_{y_0}\rVert^2 + 2\lVert u_{y_1}\rVert^2)} \le 2\sqrt2.$$
Lean proves the bound without square roots, from the sum of squares $\langle h_1, K h_1\rangle + \langle h_2, K h_2\rangle \ge 0$ with $h_1 = \sqrt2\,G_{x_0} - (G_{y_0} - G_{y_1})$ and $h_2 = \sqrt2\,G_{x_1} - (G_{y_0} + G_{y_1})$ (`chsh_le_of_posSemidef`); `crossForm_nonneg_of_posSemidef` connects the hypothesis to Mathlib's `Matrix.PosSemidef`. Three consequences follow from flatness (on paper).
- The vectors $w_x = K^{1/2} F_x$ all have length 1 and pairwise inner product 1, so they are equal. Hence $K F_x$ is the same for every $x$, and the law cannot signal.
- If $K$ is invertible, the $F_x$ are equal. The setting weights are then independent of the boundary state, which gives an ordinary local model and $S \le 2$. Measurement dependence survives only in the null space of $K$, so exceeding 2 needs $K$ singular.
- Exceeding 2 also needs $K$ not completely positive, by the first row. Doubly non-negative matrices of size 4 or less are completely positive (Maxfield and Minc), so $K$ needs at least five boundary states.

**Reaching the ceiling (computed, `verification/spacetime_action/crossing_cones.py`).** Every doubly non-negative $W$ is a law of this kind: take $M$ the identity and $K = W$. So the largest CHSH value over reflection-positive mirror laws with flat $Z$ is an SDP over doubly non-negative $W$. On the four canonical angles its value is $2\sqrt2$ to solver precision. The flat-$Z$ quantum table at $V = 1$ is itself such a $K$: rank 3 of 8, hence singular, and not completely positive, since that is the certified 9.17% bound of the symmetric class.

**Non-negative only (computed, same script and `reflection_scope.py`).** Every symmetric non-negative $W$ is reachable, and the LP maximum is 4.

**Near-flat frequencies (on paper).** If $Z$ varies by $\Delta Z = 1 - Z_{\min}/Z_{\max}$, write $E(x, y) = c(x, y)\,\rho(x, y)$. Here $\rho$ is a correlation of unit-ball vectors, and $1 \le c(x, y) = \sqrt{Z(x,x)Z(y,y)}/Z(x, y) \le 1/(1 - \Delta Z)$, by Cauchy–Schwarz on the $w_x$. Hence
$$S \le 2\sqrt2 + \frac{4\,\Delta Z}{1 - \Delta Z}$$
for reflection-positive mirror laws. The completely positive class instead has $S \le 2 + 4\delta(\Delta Z)$. So a reflection-positive law that passes the common-angle test is capped at the quantum value, up to four times the measured spread.

## What the ceiling does and does not fix

- **The cosine at the ceiling (computed).** At $S = 2\sqrt2$ on the four canonical angles, every correlator, including those between a lab's own two settings, is pinned to the cosine to within $5\times10^{-5}$ over all such laws. This is CHSH rigidity, the same rigidity as in quantum self-testing.
- **The cosine away from those angles is not fixed (computed).** With eight angles $k\pi/8$ and the canonical CHSH saturated, the correlator at $\pi/8$ can be anything in $[-1, 1]$; quantum mechanics has $\cos(\pi/8) = 0.924$. The ceiling comes from reflection positivity. The cosine as a function of angle does not.
- **Rotation covariance is not enough either (computed).** Require the correlators to be unchanged when every angle shifts by $\pi/8$. A covariant correlation function is then a non-negative mixture of harmonics $\cos(k\Delta)$. Saturating CHSH at multiples of $\pi/4$ allows every $k \equiv \pm1 \pmod 8$, and $\cos\Delta$ and $\cos 7\Delta$ differ at $\pi/8$. The SDP gives exactly that range: $E(0, \pi/8) \in [-\cos(\pi/8), +\cos(\pi/8)]$. The cosine is the lowest harmonic, the case in which the vectors $u_\theta$ rotate in a two-dimensional plane. In quantum mechanics that plane comes from the qubit (for photons, polarisation); here it would have to be assumed.
- **The explicit law is a lookup.** The law that reaches the ceiling stores the table in its crossing kernel. Reflection positivity explains why nothing beyond $2\sqrt2$ is possible; it does not supply the table.
- **Correlators only.** For correlation inequalities such as CHSH, the reflection-positive ceiling is the quantum one. Full outcome tables of these laws form the doubly non-negative set, which contains the quantum set; whether it is larger for other Bell inequalities is not checked here.

## Exact laws cannot use it

Suppose every weight of the law is 0 or 1, as in a reversible cellular automaton written as an all-at-once law. Then the crossing kernel $K$ is a symmetric 0/1 matrix. **A positive semidefinite symmetric 0/1 matrix is a sum of all-ones blocks, so it is completely positive** (on paper; checked exhaustively up to $6\times6$ in `crossing_cones.py`, where the positive semidefinite ones number 5, 15, 52, 203 and 877, the Bell numbers $B_{n+1}$). Proof: if $K_{ii} = 0$, the $2\times2$ minors force row $i$ to vanish. If $K_{ij} = K_{jk} = 1$ but $K_{ik} = 0$ with unit diagonal, the $3\times3$ principal minor on $\{i, j, k\}$ has determinant $-1$. So the support of $K$ is an equivalence relation, and $K = \sum_B \mathbf 1_B \mathbf 1_B^{\mathsf T}$.

So an exact law that is reflection positive across the mirror is in the symmetric class, and with flat setting frequencies it has $S \le 2$. An exact law that is not reflection positive at the level of its own weights can still produce a positive semidefinite table after coarse-graining; the swap law of `reflection_scope.py` is an example. But then nothing in its structure caps it, and the same kind of law reaches 4.

The reflection-positivity ceiling therefore needs graded weights at the crossing, with a singular kernel there: a coupling across the source that is neither exact nor invertible. The exactness results (`NOTE_spacetime_action.md`) concern transport along the paths that carry the correlation, where errors compound with distance. A single graded coupling at the source does not compound, so the two are compatible only in a law whose source is a special, non-exact vertex while transport stays exact. A law that is exact and the same everywhere cannot do it.

## Which laws are invisible to the common-angle test

A reflection-positive mirror law with flat setting frequencies shows no setting signature, yet it can reach Tsirelson's bound. These are the most quantum-like superdeterministic laws found here, and the test of `PROPOSAL_common_angle_bell_test.md` cannot see them. They need a crossing that is singular, not completely positive, and that does not factor through an intermediate state: any crossing of the form $K = \sum_w k_w k_w^{\mathsf T}$ with $k_w \ge 0$ is completely positive. In particular, a crossing given by a reversible continuous-time Markov process cannot do it. Its kernel $\pi(u) P_t(u, v)$ factors through the midpoint, $\sum_w \pi(u) P_{t/2}(u, w)\, P_{t/2}(w, v)$, which detailed balance makes completely positive, and $P_t = e^{tQ}$ is invertible. The invisible laws therefore need an indivisible, discrete coupling at the mirror.

## Relation to earlier work

- Reflection positivity is the property from which Osterwalder and Schrader reconstruct a Hilbert space from a Euclidean theory (Commun. Math. Phys. **31**, 83 (1973)). Here the form $(F, G) \mapsto \langle F, K G\rangle$ is that inner product, and the $u_x$ represent the outcome differences in it. That the correlations come out quantum is the Bell-test face of this reconstruction.
- For mirrors through sites, reflection positivity in the sense of Fröhlich, Israel, Lieb and Simon (Commun. Math. Phys. **62**, 1 (1978)) gives the completely positive case.
- Sikora and Varvitsiotis write classical correlations through the completely positive cone and quantum correlations through the completely positive semidefinite cone (Math. Programming **162**, 431 (2017); arXiv:1506.07297). The table above is the same ladder, read as the cone of a crossing kernel.
