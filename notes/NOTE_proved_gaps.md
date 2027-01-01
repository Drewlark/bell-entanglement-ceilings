# A floor under the second energy level from block charges

*A side result. It does not concern Bell correlations or superdeterminism. Status: Lean (`lean/BellCeilings/ProvedGaps.lean`), except where marked.*

## The question

For a system with Hamiltonian $H$, any trial state gives an upper bound on the lowest level. Temple's inequality (1928) gives a matching lower bound, provided a floor under the **second** level is known. This note gives such a floor for a system made of blocks with conserved totals, starting from any floor, however loose, for a modified Hamiltonian.

## The result

Each block $b$ has

- a reference projection $P_b$;
- conserved quantities $K_b^x$, for instance a charge and the three spin components, which need not commute with each other, with real values $k_b^x$ in the reference state;
- a projection $S_b$ that contains every state in which all $K_b^x$ have the values $k_b^x$.

Operators of different blocks commute. The **sector** consists of the states on which every total $\sum_b K_b^x$ has the value $\sum_b k_b^x$. Define

$$Y_b = \tfrac12 + \tfrac12 S_b - P_b .$$

**1. Half weights** (`Blocks.half_weight`). On the sector, $\sum_b Y_b \ge 1 - \prod_b P_b$.

A block that has the right conserved quantities without being in its reference state counts 1. A block with a wrong conserved quantity counts only 1/2. That is enough, because with fixed totals a single block cannot be wrong alone.

**2. Second level** (`Blocks.second_level`). Let $\prod_b P_b$ vanish on every state of the sector orthogonal to one vector $\Phi$. Let $D \ge 0$, and let $f$ be a floor of $H - D\sum_b Y_b$ on the sector. Of two orthogonal eigenvectors of $H$ in the sector, the larger eigenvalue is at least $\mu = D + f$.

**3. Temple's inequality and the combination** (`temple`, `Blocks.energy_floor`). If $H$ is symmetric and maps the sector to itself, and a unit vector $\psi$ of the sector has energy $E < \mu$ and variance $v = \lVert (H-E)\psi\rVert^2$, then every eigenvalue of $H$ in the sector is at least

$$E - \frac{v}{\mu - E} .$$

**4. The weight 1/2 is optimal** (`weight_below_half_fails`). For every weight $t < 1/2$ there are two blocks with a charge and a unit vector in the sector, orthogonal to the reference state, for which the sum falls below 1: one unit of charge moved from one block to the other. The underlying `model` also shows that the hypotheses can be met.

## Why it is useful

The floor $f$ may be loose. It has only to lose less than $D$ gains, whereas a direct floor for the lowest level has to be as accurate as the answer required. Since $f$ enters as a hypothesis, any method may supply it, for example the positivity conditions on reduced density matrices.

## Scope

- That $f$ is a floor is assumed, not proved, in the Lean file.
- The commutation of operators of different blocks is an assumption. For electrons it holds for operators that are even in the fermions (on paper).
- A conserved quantity must be a sum over blocks. Multiplicative ones, such as a mirror parity, are not covered.
- The space is finite-dimensional in `temple` and `energy_floor`.

## Relation to earlier work

Temple's inequality and the need for a floor under the second level are classical: G. Temple, *Proc. R. Soc. Lond. A* **119**, 276 (1928); T. Kato, *J. Phys. Soc. Japan* **4**, 334 (1949). Such a floor was certified numerically for one-electron molecular ions in arXiv:2608.25760. Rubin, Low and DePrince, arXiv:2602.05069, compute floors for the ground state of molecules with the electron number and spin built in.

The half weight has a simple ancestor. In the Hubbard model at fixed electron number the repulsion can be written, up to a constant, as $\tfrac U2 \sum_i (n_i - 1)^2$, which charges a doubly occupied and an empty site $U/2$ each: the case of one-site blocks and a charge. A small search found no version for general blocks or for non-commuting conserved quantities. That is not a claim of novelty; specialists in frustration-free Hamiltonians may know one.
