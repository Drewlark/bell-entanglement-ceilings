# Tripartite Free-Fermion Triangle Theorem

Proof: Neon. 16–17 December 2026; layout and status updated 18 December 2026.

## Status

- **On paper.** No Lean formalization. An independent line-by-line audit of the full proof has not been done.
- **Checked numerically on 12-site chains** ($m = 2$, blocks $4|4|4$, seeds with 4, 6 and 8 walls):
  - Step 4's pair counts on the edges $(AB, BC, CA)$ match the computed ones: $(1, 1, 2)$, $(4, 4, 5)$ and $(3, 3, 4)$,
    so $(r, k) = (1, 3), (4, 0), (3, 1)$.
  - An exact certificate with Gaussian-integer local maps confirms the $\varepsilon$-degeneration of Step 5 for
    these states: $(A(\varepsilon) \otimes B(\varepsilon) \otimes C(\varepsilon)) \cdot \langle 4, 4, 4\rangle = \text{const}\cdot\varepsilon^k(\text{state} + O(\varepsilon^2))$.
    It uses the rotation $(3, -4; 4, 3)/5$ so that all amplitudes are rational.
  - A floating-point check of the same maps confirms it too: lower powers vanish to about $4\times10^{-14}$.
  - The stabilizer dimensions are 47 (6 walls, the triangle), 48 (8 walls) and 56 (4 walls), as Step 7 requires.

## Theorem

Let $N = 6m$ ($m \ge 1$) be partitioned into three equal contiguous blocks $A\vert{}B\vert{}C = 2m\vert{}2m\vert{}2m$ (local Hilbert-space dimension $d = 2^{2m}$). Let $\vert{}\psi\rangle$ be any state in the even-$w$ domain-wall sector ($2m \le w \le 4m$) evolved by the T6 brickwork rule with $V = R_y(\theta)$ from a computational basis seed (more generally, any $w$-fermion Slater determinant on $M = 6m+1$ bonds mapped to $N = 6m$ sites). Assume all three bipartite cut ranks are full ($d = 2^{2m}$). Then:

**Canonical form.** $\vert{}\psi\rangle$ is $\operatorname{GL}(d)^3$-equivalent to the structure tensor of the degenerate Clifford algebra $Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k)$ — equivalently, the fermionic tensor product of $r$ single-Majorana triangles and $k = 2m - r$ fermionic $W$-states ($4^r 3^k$ nonzero entries in the canonical basis) — where the rank $r \in \{1, \dots, 2m\}$ satisfies

$$r \;\le\; r_{\max}(m,w) \;:=\; \min\!\big(2m,\; 2\min(w - 2m,\; 4m + 1 - w) + 1\big),$$

with equality on a Zariski-open dense subset of $\operatorname{Gr}(w, 6m+1)$.

**Restriction versus degeneration.**

- Every such state is a border degeneration of the $(2^m, 2^m, 2^m)$ triangle $\langle 2^m, 2^m, 2^m \rangle$, realized by an explicit polynomial-in-$\varepsilon$ family of leading order $\varepsilon^k$ (error $O(\varepsilon^{k+2})$).
- It is an exact $(2^m, 2^m, 2^m)$ triangle if and only if $r = 2m$ ($k = 0$), which can hold only at half filling: $w = 3m$ for $m$ even ($N=12 \implies w=6$) and $w = 3m+1$ for $m$ odd ($N=6 \implies w=4$, $N=18 \implies w=10$).
- Away from half filling ($r_{\max} < 2m$), no full-cut-rank T6 $R_y(\theta)$ state at any time step is an exact $(2^m, 2^m, 2^m)$ triangle.

(For $m=2$, $r_{\max}(2,w)$ gives $r = 1, 4, 3$ ($k = 3, 0, 1$) at $w = 4, 6, 8$, giving $4^1 3^3 = 108$, $4^4 = 256$, and $4^3 3^1 = 192$ nonzeros.)

## Proof

### Step 1. Exact free-fermion map and strictly local gauge

Map a site configuration $x \in \{0,1\}^N$ to its $M = N+1$ domain-wall bonds $b_0 = x_0$, $b_j = x_{j-1} \oplus x_j$ ($1 \le j \le N-1$), $b_N = x_{N-1}$. The map $x \mapsto b$ is a bijection onto the even-parity bond subspace $\bigoplus_{w\text{ even}} \Lambda^w(\mathbb{C}^M)$.

For $V = R_y(\theta) = \begin{pmatrix} c & -s \\ s & c \end{pmatrix}$ ($c = \cos\frac{\theta}{2}, s = \sin\frac{\theta}{2}$):

- On a right wall ($1 \to 0$) hopping across site $j$, the action on bonds $(j, j+1)$ is $G = R_y(\theta)$.
- On a left wall ($0 \to 1$), site $j$ is $1$ when the wall is at $j$ and $0$ when at $j+1$, so the action is $X G X = R_y(-\theta) = Z_2 G Z_2$ where $Z_2 = \operatorname{diag}(1, -1)$.
- When two walls sit at $(j, j+1)$, site $j$ has equal neighbors and does not fire; on the antisymmetric wedge $\vert{}j\rangle \wedge \vert{}j+1\rangle$, $G \wedge G$ acts as $\det(G) = c^2 + s^2 = 1$, reproducing the non-firing rule automatically via Pauli exclusion.

Define the diagonal unitary $D$ on $\{0,1\}^N$ that multiplies a $w$-wall configuration with walls at $b_1 < b_2 < \dots < b_w$ by $(-1)^{b_1 + b_3 + \dots + b_{w-1}}$ (the odd-indexed walls are the $0 \to 1$ walls). Then $D F_{\text{T6}} D = \bigwedge^w U_1$, where $U_1 \in SO(M)$ is the single-wall brickwork matrix with local $2\times 2$ blocks $G$. Crucially, a bond $j$ hosts a $0 \to 1$ wall iff $(x_{j-1}, x_j) = (0,1)$, so

$$D = \prod_{\substack{j=1 \\ j\text{ odd}}}^{N-1} (-1)^{(1 - x_{j-1}) x_j}.$$

Because the cuts between $A, B, C$ lie at the even bonds $2m$ and $4m$, every odd $j$ has both $j-1$ and $j$ inside the same block. Thus $D = D_A \otimes D_B \otimes D_C$ is a strictly local unitary, and $D\vert{}\psi\rangle$ is a pure $w$-fermion Slater determinant $\vert{}\Psi_{\text{bond}}\rangle = \bigwedge^w V$ on $M = 6m+1$ bonds for a $w$-dimensional subspace $V \subset \mathbb{C}^M$.

### Step 2. Ancilla-Majorana embedding and locality of $\operatorname{Spin}(\widetilde{W}_A) \times \operatorname{Spin}(\widetilde{W}_B) \times \operatorname{Spin}(\widetilde{W}_C)$

Adjoin one ancilla qubit $*$ to the $N$ sites and define $2M = 12m+2$ Majorana operators on $\mathcal{H}_* \otimes \mathcal{H}_A \otimes \mathcal{H}_B \otimes \mathcal{H}_C$:

$$\gamma_0 = X_*, \qquad \gamma_{2j+1} = Z_* Z_0\cdots Z_{j-1} X_j, \qquad \gamma_{2j+2} = Z_* Z_0\cdots Z_{j-1} Y_j \quad (0 \le j \le N-1), \qquad \gamma_{2N+1} = Y_*.$$

These satisfy $\{\gamma_a, \gamma_b\} = 2\delta_{ab}$ and pair into the $M$ bond fermion modes $c_j^\dagger = \frac{1}{2}(\gamma_{2j} - i\gamma_{2j+1})$, $c_j = \frac{1}{2}(\gamma_{2j} + i\gamma_{2j+1})$ ($0 \le j \le 6m$). Under the local Hadamard $H^{\otimes N}$, the interior bond operators $Z_{j-1}Z_j \mapsto X_{j-1}X_j = -i\gamma_{2j}\gamma_{2j+1}$, and on the even-bond-parity subspace ($P_{\text{bond}} := \prod_{j=0}^{6m}(-i\gamma_{2j}\gamma_{2j+1}) = +1$) projecting $*$ onto the $Y_* = -1$ eigenbra $\langle -i\vert{}_* = \frac{1}{\sqrt{2}}(\langle 0\vert{} + i\langle 1\vert{})$ is a linear isomorphism onto $\mathcal{H}_A \otimes \mathcal{H}_B \otimes \mathcal{H}_C$ satisfying

$$\langle -i\vert{}_* \vert{}\Psi_{\text{bond}}\rangle \propto H^{\otimes N} D \vert{}\psi\rangle.$$

Partition the $12m+2$ Majoranas into three pairwise orthogonal subspaces (for the symmetric bilinear form $\langle x, y \rangle = x^T y$, i.e. $\{x, y\} = 2\langle x, y \rangle$):

$$\widetilde{W}_A = \operatorname{span}\{\gamma_0, \dots, \gamma_{4m}\} \;(\dim 4m+1), \quad \widetilde{W}_B = \operatorname{span}\{\gamma_{4m+1}, \dots, \gamma_{8m}\} \;(\dim 4m), \quad \widetilde{W}_C = \operatorname{span}\{\gamma_{8m+1}, \dots, \gamma_{12m+1}\} \;(\dim 4m+1).$$

Every quadratic generator $\gamma_a \gamma_b$ inside one block pushes forward through $\langle -i\vert{}_*$ to a strictly local operator on that block:

- In $\widetilde{W}_A$: $\gamma_a\gamma_b$ has $*$ factor $I_*$ (if $a,b \ge 1$) or $X_* Z_* = -iY_*$ (if $a=0$), and $I_{BC}$ on $BC$.
- In $\widetilde{W}_B$: the $Z_* P_A$ strings square to $I_* I_A$, leaving an operator purely on $B$.
- In $\widetilde{W}_C$: for $a,b \le 12m$, the strings square to $I_* I_A I_B$. For $a = 12m+1, b \le 12m$, $\gamma_{12m+1}\gamma_b = Y_* Z_* P_A P_B \otimes (\text{op}_C) = i X_* P_A P_B \otimes (\text{op}_C)$. On $P_{\text{bond}} = +1$ we have $P_A P_B = \pm Z_* P_C$, turning $i X_* P_A P_B$ into $\pm Y_* \otimes I_{AB} \otimes P_C$.

Since every generator commutes with $Y_*$ and $\langle -i\vert{}_* Y_* = -\langle -i\vert{}_*$ replaces $Y_*$ by $-1$, every triple $(g_A, g_B, g_C) \in \operatorname{Spin}(\widetilde{W}_A) \times \operatorname{Spin}(\widetilde{W}_B) \times \operatorname{Spin}(\widetilde{W}_C)$ pushes forward to an invertible local linear map $S_A \otimes S_B \otimes S_C \in \operatorname{GL}(d)^3$ on $H^{\otimes N} D \vert{}\psi\rangle$.

### Step 3. Full cut ranks imply $L \cap \widetilde{W}_X = \{0\}$

Let $L = L_+ \oplus L_- \subset \mathbb{C}^{12m+2}$ be the $(6m+1)$-dimensional maximal isotropic annihilator subspace of $\vert{}\Psi_{\text{bond}}\rangle$, where

$$L_+ = \Big\{\sum_{j=0}^{6m} v_j (\gamma_{2j} - i\gamma_{2j+1}) : v \in V\Big\} \;(\dim w), \qquad L_- = \Big\{\sum_{j=0}^{6m} u_j (\gamma_{2j} + i\gamma_{2j+1}) : u \in V^\perp\Big\} \;(\dim 6m+1-w).$$

If $0 \neq x \in L \cap \widetilde{W}_X$, then $x \vert{}\Psi_{\text{bond}}\rangle = 0$ and $x^2 = \langle x, x \rangle = 0$:

- For $X = B$, $x = Z_* P_A \otimes \tilde{x}_B$ with $\tilde{x}_B^2 = 0$, so $\tilde{x}_B$ (rank $d/2$) annihilates $H^{\otimes N}D\vert{}\psi\rangle$, forcing $\operatorname{cut\_rank}(B) \le d/2$.
- For $X = A$, write $x = c_0 \gamma_0 + Z_* \otimes \tilde{x}_A$. Multiplying $x\vert{}\Psi_{\text{bond}}\rangle = 0$ on the left by $\gamma_0 = X_*$ gives $(c_0 I - i Y_* \otimes \tilde{x}_A)\vert{}\Psi_{\text{bond}}\rangle = 0$; applying $\langle -i\vert{}_*$ gives $(c_0 I_A + i\tilde{x}_A) H^{\otimes N}D\vert{}\psi\rangle = 0$. Since $x^2 = c_0^2 + \tilde{x}_A^2 = 0$, $(c_0 I_A + i\tilde{x}_A)(c_0 I_A - i\tilde{x}_A) = 0$, so $c_0 I_A + i\tilde{x}_A$ is nonzero of rank $d/2$, forcing $\operatorname{cut\_rank}(A) \le d/2$.
- By symmetry (multiplying by $\gamma_{12m+1} = Y_*$ and using $P_A P_B = \pm Z_* P_C$), $L \cap \widetilde{W}_C \neq \{0\}$ forces $\operatorname{cut\_rank}(C) \le d/2$.

Hence full cut ranks $(d, d, d)$ force $L \cap \widetilde{W}_A = L \cap \widetilde{W}_B = L \cap \widetilde{W}_C = \{0\}$.

### Step 4. Forced decomposition into $(r, r, r+1)$ Majorana pairs and $k = 2m - r$ fermionic $W$-states

Define the three pairwise intersections inside $L$:

$$L_{AB} = L \cap (\widetilde{W}_A \oplus \widetilde{W}_B), \qquad L_{BC} = L \cap (\widetilde{W}_B \oplus \widetilde{W}_C), \qquad L_{CA} = L \cap (\widetilde{W}_C \oplus \widetilde{W}_A).$$

Because $L$ is maximal isotropic, $L^\perp = L$, and the three blocks are mutually orthogonal, so $L_{AB} = L \cap \widetilde{W}_C^\perp = (L + \widetilde{W}_C)^\perp$. Since $L \cap \widetilde{W}_C = \{0\}$, $\dim(L + \widetilde{W}_C) = (6m+1) + (4m+1) = 10m+2$, so $\dim L_{AB} = (12m+2) - (10m+2) = 2m$. The same identity with $\widetilde{W}_A$ (dimension $4m+1$) and $\widetilde{W}_B$ (dimension $4m$) gives:

$$\dim L_{AB} = 2m, \qquad \dim L_{BC} = 2m, \qquad \dim L_{CA} = 2m+1.$$

Equip $L_{AB}$ with the restricted symmetric bilinear form $B_A(x,y) := x_A^T y_A$ (note $x_A^T y_A = -x_B^T y_B$ since $L$ is isotropic), and let $K_{AB} := \ker(B_A|_{L_{AB}})$, with $K_{BC}, K_{CA}$ defined analogously.

Now check the projections onto $\widetilde{W}_A$ (dimension $4m+1$):

- Since $L \cap \widetilde{W}_B = L \cap \widetilde{W}_C = \{0\}$, $\pi_A|_{L_{AB}}$ and $\pi_A|_{L_{CA}}$ are injective, with dimensions $2m$ and $2m+1$.
- For any $x \in L_{AB}$ and $z \in L_{CA}$, isotropy of $L$ gives $x_A^T z_A = \langle x, z \rangle = 0$, so $\pi_A(L_{AB}) \perp \pi_A(L_{CA})$.

Let $I_A := \pi_A(L_{AB}) \cap \pi_A(L_{CA})$ and set $k := \dim I_A$. Any $u \in I_A$ lifts uniquely to $x = (u, x_B, 0) \in L_{AB}$ and $z = (u, 0, z_C) \in L_{CA}$. Because $\pi_A(L_{AB}) \perp \pi_A(L_{CA})$, $u$ is orthogonal to all of $\pi_A(L_{AB})$, so $x \in K_{AB}$, giving $I_A \subseteq \pi_A(K_{AB})$.

Conversely, every $u \in \pi_A(K_{AB})$ is orthogonal to both $\pi_A(L_{AB})$ and $\pi_A(L_{CA})$, so $\pi_A(K_{AB}) \subseteq (\pi_A(L_{AB}) + \pi_A(L_{CA}))^\perp$. Inside the nondegenerate $(4m+1)$-dimensional space $\widetilde{W}_A$,

$$\dim\big(\pi_A(L_{AB}) + \pi_A(L_{CA})\big)^\perp = (4m+1) - \big(2m + (2m+1) - k\big) = k = \dim I_A.$$

Therefore equality holds: $\pi_A(K_{AB}) = \pi_A(K_{CA}) = I_A$.

Moreover, for each $u \in I_A$ with lifts $x = (u, x_B, 0) \in K_{AB}$ and $z = (u, 0, z_C) \in K_{CA}$, the difference $x - z = (0, x_B, -z_C)$ lies in $K_{BC}$. Because $L \cap \widetilde{W}_X = \{0\}$, the maps $u \mapsto x_B \mapsto z_C$ are linear isomorphisms, forcing:

$\dim K_{AB} = \dim K_{BC} = \dim K_{CA} = k$, hence $\operatorname{rank}(B_A|_{L_{AB}}) = r$, $\operatorname{rank}(B_B|_{L_{BC}}) = r$, and $\operatorname{rank}(B_C|_{L_{CA}}) = r + 1$ with $r := 2m - k$.

Pick complements $L_{AB} = P_{AB} \oplus K_{AB}$ ($\dim r$), $L_{BC} = P_{BC} \oplus K_{BC}$ ($\dim r$), $L_{CA} = P_{CA} \oplus K_{CA}$ ($\dim r+1$). Their projections onto each $\widetilde{W}_X$ are pairwise orthogonal and nondegenerate, leaving nondegenerate complements $W_X^{(W)} \subset \widetilde{W}_X$ of dimension $2k$ containing the $k$-dimensional maximal isotropic subspaces $I_X$.

For any $h \in L$, $h \perp P_{AB}$ means its component in $\pi_A(P_{AB}) \oplus \pi_B(P_{AB})$ equals a unique element of $P_{AB}$ (by nondegeneracy of $B_A|_{P_{AB}}$ and $B_B = -B_A$). Subtracting elements of $P_{AB} \oplus P_{BC} \oplus P_{CA}$ splits $L$ orthogonally as

$$L = P_{AB} \oplus P_{BC} \oplus P_{CA} \oplus L_W,$$

where $L_W \subset W_A^{(W)} \oplus W_B^{(W)} \oplus W_C^{(W)}$ is maximal isotropic of dimension $3k$ containing $K_W = \operatorname{span}\{a_j - b_j,\; b_j - c_j : 1 \le j \le k\}$ (for matching bases $\{a_j\}, \{b_j\}, \{c_j\}$ of $I_A, I_B, I_C$).

Choose dual isotropic complements $I_X^* \subset W_X^{(W)}$ with $\langle a_i, a_j^* \rangle = \delta_{ij}$ (and similarly on $B, C$). Any vector in $K_W^\perp$ has equal $I^*$-coordinates on $A, B, C$. Since $L_W \cap (I_A \oplus I_B \oplus I_C) = K_W$ (any extra vector reduces modulo $K_W$ into $L \cap \widetilde{W}_A = \{0\}$), $L_W$ is spanned by $K_W$ together with $k$ vectors which, after subtracting elements of $K_W$, take the form

$$h_j = (a_j^* + b_j^* + c_j^*) + \sum_{\ell=1}^k S_{j\ell} a_\ell.$$

Isotropy $\langle h_i, h_j \rangle = S_{ij} + S_{ji} = 0$ forces $S$ to be skew-symmetric. The local unipotent orthogonal shear $a_j^* \mapsto a_j^* - \sum_\ell S_{j\ell} a_\ell$, $a_j \mapsto a_j$ lies in $SO(W_A^{(W)}) \subset SO(\widetilde{W}_A)$ and kills $S$ completely.

Thus a triple $(O_A, O_B, O_C) \in SO(\widetilde{W}_A) \times SO(\widetilde{W}_B) \times SO(\widetilde{W}_C)$ brings $L$ into the exact canonical form:

- $r$ Majorana pairs on $AB$, $r$ on $BC$, $r+1$ on $CA$ (using orthonormal bases of the nondegenerate spaces $P_{AB}, P_{BC}, P_{CA}$; when $r \ge 1$, any $\det = -1$ reflection on $B$ is fixed by flipping one pair vector on $AB$ and compensating with $-I \in O(\widetilde{W}_A) \setminus SO(\widetilde{W}_A)$, since $\dim \widetilde{W}_A = 4m+1$ is odd),
- $k = 2m - r$ fermionic $W$-states: annihilators $\{a_j^* + b_j^* + c_j^*,\; a_j - b_j,\; b_j - c_j\}_{j=1}^k$.

Finally, rotate the $(r+1)$-th Majorana pair on $CA$ directly onto the two boundary Majoranas $(\gamma_0, \gamma_{12m+1})$ (so its annihilator is $\gamma_0 + i\gamma_{12m+1} = X_* + i Y_*$). That decouples qubit $*$ into $|0\rangle_* \otimes |\Psi_{\text{int}}\rangle$, and applying $\langle -i|_*$ simply multiplies by the nonzero scalar $\langle -i|0\rangle = 1/\sqrt{2}$, leaving on the $6m$ interior sites the fermionic tensor product of $r$ Majorana triangles and $k = 2m - r$ fermionic $W$-states.

### Step 5. Identification with $Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k)$ and the $\varepsilon$-degeneration

On 3 qubits ($1|1|1$, 2 Majoranas per party):

- One Majorana triangle (annihilators $\alpha_1 + i\beta_1, \beta_2 + i\gamma_1, \gamma_2 + i\alpha_2$) has 4 nonzero amplitudes (000, 011, 101, 110 with phases $1, 1, -i, -i$) and slice algebra $(T_0^{-1} T_1)^2 = -I$, i.e. $Cl_1$.
- One fermionic $W$-state (annihilators $a^*+b^*+c^*, a-b, b-c$) has 3 nonzero amplitudes (100, 010, 001) and slice algebra $(T_0^{-1} T_1)^2 = 0$, i.e. $\Lambda(\mathbb{C}^1)$.

Taking the fermionic (graded) tensor product of $r$ copies of $Cl_1$ and $k = 2m - r$ copies of $\Lambda(\mathbb{C}^1)$ — the Jordan–Wigner sign $(-1)^{|b_1||a_2| + |c_1|(|a_2|+|b_2|)}$ turns commuting algebras into graded-commuting (anticommuting) ones — gives $4^r 3^k$ nonzeros and exact slice algebra $Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k) = Cl(\mathbb{C}^{2m}, Q_r)$, where $Q_r$ is a quadratic form of rank $r$. At $r = 2m$ ($k = 0$), $Cl_{2m} \cong \operatorname{Mat}_{2^m \times 2^m}$, whose structure tensor is $\langle 2^m, 2^m, 2^m \rangle$.

For $r < 2m$, taking $2m$ anticommuting $2^m \times 2^m$ Clifford matrices $\gamma_1, \dots, \gamma_{2m}$ ($\gamma_a^2 = I$) and setting

$$E_S(\varepsilon) = \varepsilon^{|S \cap \{r+1,\dots,2m\}|} \prod_{a \in S} \gamma_a, \qquad C_U(\varepsilon) = \frac{1}{2^m} E_U(\varepsilon)\, (\gamma_1\cdots\gamma_{2m})^{-1}$$

yields

$$\operatorname{Tr}\!\big(E_S(\varepsilon) E_T(\varepsilon) C_U(\varepsilon)\big) = \varepsilon^k\, \mathcal{T}_{Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k)}(S, T, U) + O(\varepsilon^{k+2}),$$

proving that every $r < 2m$ canonical state is a border degeneration of $\langle 2^m, 2^m, 2^m \rangle$.

### Step 6. Filling bound $r \le r_{\max}(m,w)$

Split $L_{AB} = L \cap (\widetilde{W}_A \oplus \widetilde{W}_B)$ into its creation and annihilation components $x = v^+ + u^-$ ($v \in V, u \in V^\perp$). To vanish on $\widetilde{W}_C = \operatorname{span}\{\gamma_{8m+1}, \dots, \gamma_{12m+1}\}$:

- Pure creation vectors $L_{AB}^+ := \{x \in L_{AB} : u = 0\}$ must vanish on the $2m+1$ bonds $\{4m, \dots, 6m\}$, so $\dim L_{AB}^+ \ge \max(0, w - 2m - 1)$.
- Pure annihilation vectors $L_{AB}^- := \{x \in L_{AB} : v = 0\}$ must vanish on the same $2m+1$ bonds, so $\dim L_{AB}^- \ge \max(0, 4m - w)$.

Hence the projections $v, u$ restricted to the $2m$-dimensional space $L_{AB}$ have ranks bounded by:

$$a_+ := \dim(\operatorname{im} v|_{L_{AB}}) = 2m - \dim L_{AB}^- \le w - 2m, \qquad a_- := \dim(\operatorname{im} u|_{L_{AB}}) = 2m - \dim L_{AB}^+ \le 4m + 1 - w.$$

Now evaluate $B_A(x, y) = x_A^T y_A$ directly on $\widetilde{W}_A = \operatorname{span}\{\gamma_0, \dots, \gamma_{4m}\}$:

- On the $2m$ full interior bonds $j \in \{0, \dots, 2m-1\}$ inside $\widetilde{W}_A$, creation-creation and annihilation-annihilation contractions vanish identically ($\{c_j^\dagger, c_j^\dagger\} = \{c_j, c_j\} = 0$), leaving only the cross-term $\frac{1}{2}\sum_{j=0}^{2m-1}(v_j \tilde{u}_j + u_j \tilde{v}_j)$. Writing this as $\frac{1}{2}(M_v^T M_u + M_u^T M_v)$, its rank is at most $2\min(a_+, a_-)$.
- On the single straddling bond $j = 2m$ ($\gamma_{4m} \in \widetilde{W}_A$, $\gamma_{4m+1} \in \widetilde{W}_B$), $(c_{2m}^\dagger)_A = (c_{2m})_A = \frac{1}{2}\gamma_{4m}$, contributing the rank-1 matrix $\frac{1}{4}(v_{2m} + u_{2m})(\tilde{v}_{2m} + \tilde{u}_{2m})$.

By subadditivity of matrix rank,

$$r = \operatorname{rank}(B_A|_{L_{AB}}) \;\le\; \min\!\big(2m,\; 2\min(a_+, a_-) + 1\big) \;\le\; \min\!\big(2m,\; 2\min(w - 2m,\; 4m + 1 - w) + 1\big) = r_{\max}(m,w).$$

Because $B_A|_{L_{AB}}$ has polynomial entries in the Plücker coordinates of $V \in \operatorname{Gr}(w, 6m+1)$ equality holds on a Zariski-open dense subset as soon as one $V$ attains $r_{\max}$ (random $V$ and T6 states do in the numerical checks; a symbolic witness for every $(m, w)$ has not been written down). Then it holds on a Zariski-open dense subset of $\operatorname{Gr}(w, 6m+1)$. In particular, $r_{\max}(m,w) = 2m$ holds iff $\min(w - 2m, 4m + 1 - w) \ge m$, i.e. $w \in \{3m, 3m+1\}$; since $w$ is even, this uniquely selects $w = 3m$ ($m$ even) or $w = 3m+1$ ($m$ odd).

### Step 7. Obstruction to exact restriction whenever $r < 2m$

Suppose a full-cut-rank tensor $T \in \mathbb{C}^{d \times d \times d}$ ($d = 2^{2m}$) is an exact restriction of $\langle 2^m, 2^m, 2^m \rangle$, so $T = (A \otimes B \otimes C) \cdot \langle 2^m, 2^m, 2^m \rangle$. Because all three cut ranks equal $d = \dim(\text{each leg of }\langle 2^m, 2^m, 2^m\rangle)$, the local maps $A, B, C$ must lie in $\operatorname{GL}(d)$.

For any invertible slice $T_0 = \sum_i c_i T_i$, $\operatorname{GL}(d)^3$-equivalence conjugates the slice algebra $\mathcal{A}(T) = \operatorname{span}\{T_0^{-1} T_i\}$ to $\mathcal{A}(\langle 2^m, 2^m, 2^m\rangle) \cong \operatorname{Mat}_{2^m \times 2^m}$. Therefore $\mathcal{A}(T)$ must be isomorphic to $\operatorname{Mat}_{2^m \times 2^m}$ as an associative algebra. However:

- For $\operatorname{Mat}_{2^m \times 2^m}$, the regular-representation trace form $G(X, Y) = \operatorname{Tr}(L_X L_Y) = 2^m \operatorname{Tr}(XY)$ is nondegenerate of rank $2^{2m}$ (zero Jacobson radical).
- For $Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k)$ with $k = 2m - r > 0$, the ideal $J$ generated by the $k$ Grassmann generators is nilpotent of dimension $2^{2m} - 2^r > 0$, so $G$ has rank $2^r < 2^{2m}$.

Thus $Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k) \not\cong \operatorname{Mat}_{2^m \times 2^m}$ for every $r < 2m$, and no such state can be an exact $(2^m, 2^m, 2^m)$ triangle. (Equivalently, $\dim\operatorname{Stab}_{\mathfrak{gl}_d^{\oplus 3}}(Cl_r \widehat{\otimes} \Lambda(\mathbb{C}^k)) > 3\cdot 4^m - 1 = \dim\operatorname{Stab}(\langle 2^m, 2^m, 2^m\rangle)$, e.g. $48$ and $56$ vs. $47$ at $m=2$, though the trace-form rank $2^r < 2^{2m}$ gives the obstruction for all $m$ in two lines without computing the full Lie algebra.) $\blacksquare$

## Scope

**What is proved and what remains a finite check.** Away from half filling ($2m \le w \le 4m$, $w \notin \{3m, 3m+1\}$), the bound $r \le r_{\max} < 2m$ holds unconditionally for every $V \in \operatorname{Gr}(w, 6m+1)$, so every full-cut-rank T6 $R_y(\theta)$ state at any chain length $N=6m$ and any time step $t$ is a limit of triangles and never an exact one. At half filling ($w = 3m$ or $3m+1$), exactness holds on the Zariski-open set where $L \cap \widetilde{W}_X = \{0\}$ and $\det(B_A|_{L_{AB}}) \neq 0$; whether a specific T6 seed at a specific step $t$ avoids that codimension-1 bad locus is still a single determinant check (trivially false at $t=0$, generically true once the light cone crosses all three blocks).

**Agreement with the 12-site computation.** In Step 4, the half-pair counts on edges $(AB, BC, CA)$ before decoupling the ancilla are $(r, r, r+1)$ with $k = 2m - r$ $W$-states: at $m=2$ this is $(1, 1, 2)$ with $k=3$ for 4 walls, $(4, 4, 5)$ with $k=0$ for 6 walls, and $(3, 3, 4)$ with $k=1$ for 8 walls which agrees exactly with the computed counts on the edges (0,1), (1,2) and (0,2).
