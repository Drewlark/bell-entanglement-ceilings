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
- **Covariance of the correlators alone is not enough (computed).** Require only that the correlators are unchanged when every angle shifts by $\pi/8$. Then $\cos\Delta$ and $\cos 7\Delta$ both saturate CHSH at multiples of $\pi/4$ but differ at $\pi/8$, and the SDP gives exactly that range: $E(0, \pi/8) \in [-\cos(\pi/8), +\cos(\pi/8)]$. The next section adds the condition that does fix it.
- **The explicit law is a lookup.** The law that reaches the ceiling stores the table in its crossing kernel. Reflection positivity explains why nothing beyond $2\sqrt2$ is possible; it does not supply the table.

## Beyond correlators the class is larger than quantum mechanics

**Correlation inequalities: exactly quantum (on paper).** For any inequality built only from correlators of two-outcome measurements (CHSH and every XOR game), the class gives exactly the quantum value. The correlators are $\langle u_x, u_y\rangle$ with every $u_x$ in the unit ball, which is Tsirelson's characterisation of the quantum correlators. Conversely, every such correlation matrix $E$ on the common setting set is reached, by $W = (J + E \otimes [\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}])/(4n^2)$, which is doubly non-negative.

**Full tables: larger (computed, `verification/spacetime_action/beyond_correlators.py`).** With marginals or more outcomes the class goes past quantum mechanics. In the table below, "union" means both labs draw from the union of the two parties' settings and the inequality is read on the cross pairs, as for CHSH on the four canonical angles; "shared" means both labs use the inequality's own settings. The quantum maximum is bracketed by a see-saw from below and NPA level 2 from above.

| | local | quantum | NPA level 1 | class, shared | class, union |
|---|---|---|---|---|---|
| $I_{3322}$ | 0 | 0.2500–0.25094 | 0.36603 | 0.2500 | **0.36603** |
| CGLMP, 3 outcomes | 2 | 2.9149 | 3.1547 | 2.000 | **3.1547** |

NPA level 1 here includes $P(a, b \mid x, y) \ge 0$, which its moment matrix does not imply. The union values agree with $(\sqrt3 - 1)/2$ and $2 + 2/\sqrt3$ to six digits, and the optimal $W$ is checked directly: doubly non-negative, flat, and giving the value when recomputed. The class exceeds quantum mechanics and equals NPA level 1 on both inequalities tested. With shared settings it stays at or below quantum mechanics, and on CGLMP it stays local. So reflection positivity with flat setting frequencies reproduces the quantum correlators, but not the quantum set.

**Relation to Sikora and Varvitsiotis.** With union settings the class is exactly their $\mathrm{Corr}(\mathrm{DNN})$ (Math. Programming **162**, 431 (2017); arXiv:1506.07297, Definition 1.1 with the doubly non-negative cone), up to the factor $n^2$: a matrix indexed by both parties' (setting, outcome) pairs, every block summing to the same value, the table read off the cross block. They prove $\mathrm{Corr}(\mathrm{DNN}) \subseteq$ NPA level 1 (Theorem 3.16) and leave strictness open. Our two equalities are evidence on that question, not a proof: they concern the maxima of two inequalities, not the sets. What this note adds is the physical reading: $\mathrm{Corr}(\mathrm{DNN})$ is exactly the set of tables of mirror-symmetric positive laws with a reflection-positive crossing and flat setting frequencies.

**What the full quantum set needs (on paper; Sikora and Varvitsiotis).** Suppose the start's cross-source kernel, and with it $W$, is *completely positive semidefinite*: $W_{ij} = \operatorname{tr}(X_i X_j)$ for positive semidefinite matrices $X_i$. Then the tables are quantum. Flatness makes $Y = \sum_a X_{x,a}$ the same for every $x$. With $\sigma = nY$ (so $\operatorname{tr}\sigma^2 = 1$), the POVM $E_{x,a} = \sigma^{-1/2}(nX_{x,a})\sigma^{-1/2}$ and the state $\lvert\psi\rangle = \operatorname{vec}(\sigma)$ give $P(a, b \mid x, y) = \operatorname{tr}(\sigma E_{x,a} \sigma E_{y,b}) = \langle\psi\rvert E_{x,a} \otimes E_{y,b}^{\mathsf T} \lvert\psi\rangle$. This is the direction of Sikora and Varvitsiotis's Theorem 3.7, $Q = \mathrm{Corr}(\mathcal{CS}_+)$, which also gives the converse. Their Theorem 3.7 likewise gives the classical set as $\mathrm{Corr}(\mathrm{CP})$. The ladder of cones is therefore: completely positive (classical) $\subset$ completely positive semidefinite (quantum) $\subset$ doubly non-negative (reflection positive). For correlators the last two coincide.

## The cosine from the smallest representation of rotations

**Proposition (on paper; harmonic check in `crossing_cones.py`).** Suppose the law is invariant under rotating the settings together with the boundary states. Suppose also that the rotations act on the reflection-positivity space by a continuous orthogonal representation $U$, so that $u_\theta = U(\theta)\,u_0$ (Bloch angles). Then:

1. $E(\Delta) = \langle u_0, U(\Delta) u_0\rangle = \sum_{k \ge 0} p_k \cos k\Delta$, with $p_k \ge 0$ and $\sum_k p_k = \lVert u_0\rVert^2 \le 1$.
2. On the canonical angles $\mathrm{CHSH} = \sum_k p_k\,(3\cos\tfrac{k\pi}{4} - \cos\tfrac{3k\pi}{4})$. Each bracket is at most $2\sqrt2$, with equality exactly when $k \equiv \pm1 \pmod 8$ (checked for $k \le 64$). So saturation puts all the weight on those harmonics.
3. If the vectors $u_\theta$ span a two-dimensional space on which $U$ acts faithfully, then $E(\Delta) = \cos\Delta$.

*Proof.* (1) Decompose $U$ into irreducible blocks: rotations by $k\theta$ in two-dimensional blocks, and the trivial action for $k = 0$. Each block contributes $\lvert c_k\rvert^2 \cos k\Delta$, where $c_k$ is the block component of $u_0$. (2) Insert (1) into the CHSH combination. (3) A continuous orthogonal action of the circle on $\mathbb R^2$ is rotation by $k\theta$ for some integer $k \ge 0$, and it is faithful only for $k = 1$; saturation then forces $\lVert u_0\rVert = 1$. $\square$

So the cosine follows from a simplicity condition, not from a tuned function: the boundary carries the smallest faithful representation of rotations. The alternative $\cos 7\Delta$ comes from a representation in which the rotation by $2\pi/7$ acts trivially, so it is not faithful. In quantum mechanics the two-dimensional representation is the qubit's great circle (for photons, polarisation).

## Exact laws

**Reflection positive in its own weights: completely positive.** Take an exact, mirror-symmetric local law with the counting measure: every factor is 0 or 1, and histories are counted. Summing over the interior configurations $c$ of the source on each side gives
$$K = C\,B\,C^{\mathsf T},$$
where $C(u, c) \in \{0, 1\}$ says whether boundary state $u$ is compatible with interior configuration $c$ (the same matrix on both sides, by the mirror symmetry), and $B(c, c') \in \{0, 1\}$ is the coupling across the mirror. If the law is reflection positive in its own weights, $B$ is positive semidefinite. **A positive semidefinite symmetric 0/1 matrix is a sum of all-ones blocks** (on paper; checked exhaustively up to $6\times6$ in `crossing_cones.py`, where the positive semidefinite ones number 5, 15, 52, 203 and 877, the Bell numbers). Proof: if $B_{ii} = 0$, the $2\times2$ minors force row $i$ to vanish. With unit diagonal, $B_{ij} = B_{jk} = 1$ but $B_{ik} = 0$ would make the $3\times3$ principal minor on $\{i, j, k\}$ equal to $-1$. So the support of $B$ is an equivalence relation, $B = \sum_\beta \mathbf 1_\beta \mathbf 1_\beta^{\mathsf T}$ is completely positive, and so is $K = \sum_\beta (C\mathbf 1_\beta)(C\mathbf 1_\beta)^{\mathsf T}$. With flat setting frequencies such a law has $S \le 2$.

**Route 1: the initial measure.** The dynamics can stay exact if the measure over the source's initial states is not uniform. With $\mu(c, c')$ the initial measure's kernel across the mirror, $K = C\,\mu\,C^{\mathsf T}$. If the law is reflection positive in its own weights, $\mu$ is positive semidefinite, and the law exceeds 2 only if $\mu$ is not completely positive and $K$ is singular. The law that reaches $2\sqrt2$ is of exactly this form: exact transport of the source's state to each lab, which reads it as setting and outcome, with $\mu$ equal to the flat-$Z$ quantum table (rank 3 of 8). The exactness results (`NOTE_spacetime_action.md`) constrain transport, where errors compound with distance, and do not touch this.

**Route 2: exact dynamics, positive semidefinite only after coarse-graining (computed, `verification/spacetime_action/exact_laws.py`).** If $B$ is not positive semidefinite, $K = C\,B\,C^{\mathsf T}$ can still be positive semidefinite and not completely positive. Construction: take a symmetric non-negative integer table $N$ with equal block sums, give every counted pair its own boundary state, let $C$ read each state as its lab reading, and let $B$ swap the two ends of each pair. All weights are 0 or 1, the measure is counting, $C\,B\,C^{\mathsf T} = N$ exactly, and $B$, a permutation with 2-cycles, has eigenvalue $-1$. With $N = m\,(J + E \otimes [\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}])$ for a rational correlation matrix $E$, the coarse table is positive semidefinite, and $S > 2$ with flat frequencies makes it not completely positive.
- The Pythagorean triple (20, 21, 29), with Bloch vectors $(20, 21)/29$ and $(-20, 21)/29$, gives $S = 82/29 \approx 2.8276$, with 53 824 boundary states per side and exactly flat setting frequencies (an example pointed out by an external reviewer, reproduced here in exact arithmetic).
- Smaller laws suffice for a large violation: 128 boundary states give $S = 2.5$, and 320 give $S = 2.8$.
- **Exact laws approach $2\sqrt2$ but never reach it.** With finitely many states every weight count is an integer, so $S$ is rational. A positive semidefinite coarse table also caps it at $2\sqrt2$ (`reflection_positive_chsh_le` with $M$ the identity and $K = N$). Taking $p/q$ the best approximations to $1/\sqrt2$ from below, $S = 4p/q$ with $64q$ boundary states, and $2\sqrt2 - S \approx \sqrt2/q^2$: $4.9\times10^{-3}$ at 1 088 states, $1.4\times10^{-4}$ at 6 336, $1.3\times10^{-7}$ at 215 232. This is a finiteness effect, not an obstacle: with finitely many states and integer weights $S$ is rational and $2\sqrt2$ is not, so any finite counting law misses it, however quantum-like its structure. Reaching it exactly needs infinitely many states or irrational weights, for instance from the initial measure. A gap of $10^{-7}$ is far below anything measurable, so the meaningful number is the approach rate.

So exact dynamics can produce the needed shape, a coarse-grained coupling that is positive semidefinite but not completely positive, without any special start. But in such a law nothing enforces the cap: the table was chosen to respect it, and the same construction with a table that is not positive semidefinite reaches 4. A cap that comes from the law itself needs reflection positivity in the law's own weights, and in an exact law that is possible only through the initial measure (route 1).

## Which laws are invisible to the common-angle test

A reflection-positive mirror law with flat setting frequencies shows no setting signature, yet it can reach Tsirelson's bound. These are the most quantum-like superdeterministic laws found here, and the test of `PROPOSAL_common_angle_bell_test.md` cannot see them. They need a crossing that is singular, not completely positive, and that does not factor through an intermediate state: any crossing of the form $K = \sum_w k_w k_w^{\mathsf T}$ with $k_w \ge 0$ is completely positive. A reversible continuous-time Markov process across the cut factors through its midpoint, $\pi(u) P_t(u, v) = \sum_w \pi(u) P_{t/2}(u, w)\, P_{t/2}(w, v)$, which detailed balance makes completely positive, so it cannot do it. In an exact law that is reflection positive in its own weights, the non-completely-positive part has to be the initial measure at the source; otherwise it can sit in the coarse-grained dynamics.

## What this says about the quantum pattern

- **The ceiling** at $2\sqrt2$ comes from structure: reflection positivity across the source plus flat setting frequencies (Lean). The same holds for every correlation inequality, with exactly the quantum value; with marginals or more outcomes the class exceeds quantum mechanics.
- **The cosine** comes from one more structural condition: the boundary carries the smallest faithful representation of rotations (on paper).
- **Both need the coupling across the source to have a particular shape.** After coarse-graining it must be positive semidefinite but not completely positive; for the full quantum set, completely positive semidefinite. Exact dynamics can produce that shape at the coarse-grained level, but then nothing in the law enforces the cap. For the cap to come from the law itself, the law must be reflection positive in its own weights; if it is also exact, the shape has to sit in the initial measure at the source. It has the form of a Gram matrix, but it is not a mixture of mirror-symmetric independent pairs, in which both sides draw from the same distribution given a shared variable; such mixtures give only the completely positive case. (Every joint distribution is a mixture of independent pairs, but the pairs need not be mirror-symmetric, and without reflection positivity there is no ceiling.)

So the quantum correlators do not have to be written into the law as numbers, but the coupling across the source must already have the shape of a quantum state, and for the ceiling to be enforced by the law, that shape must come from the law's own weights. For a superdeterminist this is a coherent position. With exact dynamics it puts the shape in the start, which is close to 't Hooft's cellular-automaton interpretation, in which the ontic dynamics is exact and the quantum structure lies in which states nature starts from ('t Hooft, *The Cellular Automaton Interpretation of Quantum Mechanics*, Springer, 2016). It also names what a superdeterministic theory would have to explain: why the coupling across the source is positive semidefinite but not completely positive.

## Relation to earlier work

- Reflection positivity is the property from which Osterwalder and Schrader reconstruct a Hilbert space from a Euclidean theory (Commun. Math. Phys. **31**, 83 (1973)). Here the form $(F, G) \mapsto \langle F, K G\rangle$ is that inner product, and the $u_x$ represent the outcome differences in it. That the correlations come out quantum is the Bell-test face of this reconstruction.
- For mirrors through sites, reflection positivity in the sense of Fröhlich, Israel, Lieb and Simon (Commun. Math. Phys. **62**, 1 (1978)) gives the completely positive case.
- Sikora and Varvitsiotis write the classical, quantum and no-signalling sets as $\mathrm{Corr}(\mathrm{CP})$, $\mathrm{Corr}(\mathcal{CS}_+)$ and $\mathrm{Corr}(\mathrm{NSO})$ (Math. Programming **162**, 431 (2017); arXiv:1506.07297, Theorem 3.7). The reflection-positive class with union settings is their $\mathrm{Corr}(\mathrm{DNN})$; the table at the top of this note is their ladder, read as the cone of a crossing kernel.
