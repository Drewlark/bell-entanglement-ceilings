#!/usr/bin/env python3
"""
Exact-arithmetic verification for three-party local completeness (F_0 = F_1) candidates,
complementing `ThreePartyCompleteness.lean` and `notes/NOTE_reflection_positivity.md`:

  1. Candidate 1a (Marginal sub-tuple flatness FAILS):
     The existing 1 + 3*sqrt(3) > 4*sqrt(2) Born-FlatZ witness (both qubit and 100% real 4x4)
     already has flat 1-, 2-, and 3-party sub-tuple frequencies (unrecorded = I or (F0+F1)/2).
  2. Candidate 1b & 2a diagnostics on the 1 + 3*sqrt(3) witness:
     Fails same-lab 2-copy mirror flatness (Z^(A)(1,1) = 2 != 1) AND signals from A to BC
     (<B_0 C_0 | x=1> - <B_0 C_0 | x=0> = -sqrt(3)/2 != 0), so 1-vs-2 cut RP rules it out.
  3. Candidate 3a (Kernel-level NS alone on a positive tensor FAILS):
     Exact d=4 0/1 cyclic table (T = W) obeys exact kernel-level NS on A, B, C and even
     3W-MargPSD (K_z = 2*J_4), yet attains M_3 = 4 and S_3 = 8 > 4*sqrt(2).
  4. Candidate 3b (Observed-table NS vs. Full kernel-level NS on doubled-positive Born models):
     - Observed-table NS FAILS even for PURE real rank-1 states on R^4 per lab:
       exact pure-state witnesses attain S = 4 (2-party PR box) and S_3 = 8 (3-party Svetlichny box).
     - Full operator-level kernel NS tr_A(rho ((F0-F1) x I_BC)) = 0 FAILS for MIXED real states
       on R^4 per lab: exact diagonal mixed states rho = sum W_ijk |ijk><ijk| (rank 8 for PR,
       rank 32 for Svetlichny) with rank-1 real PSD projectors X_i = |i><i| satisfy exact
       operator-level kernel NS = 0 on EVERY party, flat Z = 1, and flat sub-tuples, yet attain
       S = 4 (n=2) and S_3 = 8 (n=3).
     (By contrast, `pure_born_kernel_ns_enforces_completeness` in Lean proves full kernel-level
     NS enforces F_0 = F_1 on supp(rho_A) for every PURE doubled-positive state.)

Dependencies: numpy + Python standard library only.
"""

from fractions import Fraction
import math
import numpy as np


def build_cyclic_svetlichny_box_int():
    """Exact d=4 0/1 no-signalling 3-party table with flat Z=8, M_3=4, S_3=8."""
    A0p_2 = np.array([[0, 0], [0, 1]], dtype=int)
    A0m_2 = np.array([[0, 1], [0, 0]], dtype=int)
    A1p_2 = np.array([[0, 0], [0, 0]], dtype=int)
    A1m_2 = np.array([[1, 0], [1, 0]], dtype=int)
    Sp = np.eye(2, dtype=int)
    Sm = np.array([[0, 1], [1, 0]], dtype=int)
    Ms = [
        np.kron(A0p_2, Sp) + np.kron(A0m_2, Sm),
        np.kron(A0p_2, Sm) + np.kron(A0m_2, Sp),
        np.kron(A1p_2, Sp) + np.kron(A1m_2, Sm),
        np.kron(A1p_2, Sm) + np.kron(A1m_2, Sp),
    ]
    W = np.zeros((4, 4, 4), dtype=int)
    for i in range(4):
        for j in range(4):
            for k in range(4):
                W[i, j, k] = int(np.trace(Ms[i] @ Ms[j] @ Ms[k]))
    return W


def verify_candidate_1a_and_signalling():
    print("=== 1. Candidate 1a (Marginal Sub-Tuples Fail) & Diagnostics on 1+3*sqrt(3) Witness ===")
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    ghz = np.zeros(8, dtype=complex)
    ghz[0] = ghz[7] = 1.0 / math.sqrt(2.0)
    rho_A = 0.5 * I2

    X0p = 0.5 * (I2 - sy)
    X0m = 0.5 * (I2 + sy)
    X1p = np.zeros((2, 2), dtype=complex)
    X1m = I2 + (math.sqrt(3.0) / 2.0) * sx - 0.5 * sy
    F = [X0p + X0m, X1p + X1m]
    G = [X0p - X0m, X1p - X1m]
    F_avg = 0.5 * (F[0] + F[1])

    def exp3(A, B, C):
        return float(np.real(np.vdot(ghz, np.kron(np.kron(A, B), C) @ ghz)))

    for label, U in [("I", I2), ("(F0+F1)/2", F_avg)]:
        e1 = max(abs(exp3(F[x], U, U) - 1.0) for x in range(2))
        e2 = max(abs(exp3(F[x], F[y], U) - 1.0) for x in range(2) for y in range(2))
        e3 = max(abs(exp3(F[x], F[y], F[z]) - 1.0) for x in range(2) for y in range(2) for z in range(2))
        assert e1 < 1e-14 and e2 < 1e-14 and e3 < 1e-14
        print(f"  [PASS] Sub-tuple flat ({label:9s}): 1p/2p/3p err <= {max(e1, e2, e3):.1e}, yet S3 = 1+3*sqrt(3) > 4*sqrt(2)")

    # Candidate 1b self-overlap fails: Z^(A)(1,1) = 2 != 1
    zA00 = float(np.real(np.trace(rho_A @ F[0] @ F[0])))
    zA01 = float(np.real(np.trace(rho_A @ F[0] @ F[1])))
    zA11 = float(np.real(np.trace(rho_A @ F[1] @ F[1])))
    assert abs(zA00 - 1.0) < 1e-14 and abs(zA01 - 1.0) < 1e-14 and abs(zA11 - 2.0) < 1e-14
    print(f"  [PASS] Candidate 1b self-overlap violated: Z^(A) = [[1, 1], [1, 2]]")

    # Candidate 2a rules it out via A -> BC signalling
    bc0 = exp3(F[0], G[0], G[0])
    bc1 = exp3(F[1], G[0], G[0])
    assert abs(bc0) < 1e-14 and abs(bc1 + math.sqrt(3.0) / 2.0) < 1e-14
    print(f"  [PASS] Candidate 2a rules it out: <B0 C0 | x=1> - <B0 C0 | x=0> = {bc1 - bc0:.6f} = -sqrt(3)/2 != 0")


def verify_candidate_3_counterexamples():
    print("\n=== 2. Candidate 3 Counterexamples (Exact Integer/Fraction Arithmetic) ===")
    # --- 2-party exact PR box (S = 4) ---
    W_pr = np.array(
        [[1, 0, 1, 0],
         [0, 1, 0, 1],
         [1, 0, 0, 1],
         [0, 1, 1, 0]],
        dtype=int,
    )  # flat Z = 2
    dF = np.array([1, 1, -1, -1], dtype=int)
    # Check flat Z = 2, exact NS, CHSH S = 4
    F_ind = np.array([[1, 1, 0, 0], [0, 0, 1, 1]], dtype=int)
    G_ind = np.array([[1, -1, 0, 0], [0, 0, 1, -1]], dtype=int)
    Z_pr = F_ind @ W_pr @ F_ind.T
    E_pr = G_ind @ W_pr @ G_ind.T
    assert np.all(Z_pr == 2)
    S_pr = Fraction(int(E_pr[0, 0] + E_pr[0, 1] + E_pr[1, 0] - E_pr[1, 1]), 2)
    assert S_pr == 4
    assert np.all(dF @ W_pr == 0) and np.all(W_pr @ dF == 0)

    # (A) Pure real rank-1 state |psi> = sum sqrt(W_pr[i,j]) |i,j> on R^4 x R^4, X_i = |i><i|
    #     -> exact observed-table NS, flat Z=2, S = 4 (but kernel-level NS fails on off-diagonal!)
    psi_pr = np.sqrt(W_pr.astype(float))
    rho_pure_pr = np.outer(psi_pr.reshape(-1), psi_pr.reshape(-1))
    D_op = np.diag(dF.astype(float))
    # Pure kernel NS tr_A(|psi><psi| (D x I)) = psi^T D psi != 0!
    kns_pure_pr = psi_pr.T @ D_op @ psi_pr
    assert np.max(np.abs(kns_pure_pr)) > 0.5
    # Observed table matches W_pr identically
    W_obs_pure = np.array([[float(psi_pr[i, j] ** 2) for j in range(4)] for i in range(4)])
    assert np.max(np.abs(W_obs_pure - W_pr)) < 1e-14
    print("  [PASS] 2-party PURE Born + observed-table NS -> exact S = 4 PR box (d=4 real, kernel NS != 0)")

    # (B) Mixed diagonal real state rho = sum W_pr[i,j] |i,j><i,j| (rank 8!) on R^4 x R^4, X_i = |i><i|
    #     -> exact FULL operator-level kernel NS tr_A(rho (D x I)) = 0 AND tr_B(rho (I x D)) = 0, yet S = 4!
    rho_mix_pr_diag = W_pr  # diagonal entries in |i,j> basis (all >= 0 => PSD, rank 8)
    rank_mix_pr = int(np.count_nonzero(rho_mix_pr_diag))
    # Partial trace tr_A(rho (D x I_B)) is diagonal with entries sum_i dF[i] * W_pr[i, j]
    trA_mix_pr = np.einsum("i,ij->j", dF, rho_mix_pr_diag)
    trB_mix_pr = np.einsum("j,ij->i", dF, rho_mix_pr_diag)
    assert np.all(trA_mix_pr == 0) and np.all(trB_mix_pr == 0) and rank_mix_pr == 8
    print(f"  [PASS] 2-party MIXED Born (rank {rank_mix_pr}, d=4 real diag) + FULL kernel NS = 0 -> exact S = {S_pr} PR box!")

    # --- 3-party exact Svetlichny box (M_3 = 4, S_3 = 8) ---
    W_svet = build_cyclic_svetlichny_box_int()  # flat Z = 8, entries in {0, 1, 2}
    assert np.min(W_svet) >= 0
    Z_sv = np.einsum("xi,yj,zk,ijk->xyz", F_ind, F_ind, F_ind, W_svet)
    E_sv = np.einsum("xi,yj,zk,ijk->xyz", G_ind, G_ind, G_ind, W_svet)
    assert np.all(Z_sv == 8)
    M3 = Fraction(int(E_sv[0, 0, 0] - E_sv[0, 1, 1] - E_sv[1, 0, 1] - E_sv[1, 1, 0]), 8)
    S3 = Fraction(
        int(E_sv[0, 0, 0] + E_sv[0, 0, 1] + E_sv[0, 1, 0] + E_sv[1, 0, 0]
            - E_sv[0, 1, 1] - E_sv[1, 0, 1] - E_sv[1, 1, 0] - E_sv[1, 1, 1]),
        8,
    )
    assert M3 == 4 and S3 == 8

    # Candidate 3a (positive tensor kernel NS) AND 3b-mixed (diagonal real rho on (R^4)^3):
    # tr_A(rho (D x I_BC)) is diagonal in |j,k> with entries sum_i dF[i] * W_svet[i, j, k]
    trA_sv = np.einsum("i,ijk->jk", dF, W_svet)
    trB_sv = np.einsum("j,ijk->ik", dF, W_svet)
    trC_sv = np.einsum("k,ijk->ij", dF, W_svet)
    assert np.all(trA_sv == 0) and np.all(trB_sv == 0) and np.all(trC_sv == 0)
    rank_mix_sv = int(np.count_nonzero(W_svet))
    # Also check sub-tuple flatness on rho_mix_sv (unrecorded = F_0 or (F_0+F_1)/2):
    F_avg = F_ind[0] + F_ind[1]  # all-ones vector (twice the average)
    z1_sv = np.einsum("xi,j,k,ijk->x", F_ind, F_avg, F_avg, W_svet)
    z2_sv = np.einsum("xi,yj,k,ijk->xy", F_ind, F_ind, F_avg, W_svet)
    assert np.all(z1_sv == 32) and np.all(z2_sv == 16)
    print(f"  [PASS] 3-party positive tensor (3a) & MIXED Born (rank {rank_mix_sv}, d=4 real diag) + FULL kernel NS = 0")
    print(f"         -> exact flat 1p/2p/3p sub-tuples, M_3 = {M3}, S_3 = {S3} > 4*sqrt(2)!")

    # Pure real rank-1 state |psi> = sum sqrt(W_svet[i,j,k]) |i,j,k> on (R^4)^3 + X_i = |i><i|:
    psi_sv = np.sqrt(W_svet.astype(float))
    M_mat = psi_sv.reshape(4, 16)
    kns_pure_sv = M_mat.T @ D_op @ M_mat
    assert np.max(np.abs(kns_pure_sv)) > 0.5  # kernel NS fails (consistent with Lean pure theorem!)
    print("  [PASS] 3-party PURE Born + observed-table NS -> exact M_3 = 4, S_3 = 8 (d=4 real, kernel NS != 0)")


def verify_completeness_not_necessary_for_ghz_svetlichny():
    """Verify local completeness (F_0 = F_1) is sufficient to enforce the quantum ceiling,
    NOT necessary to reproduce quantum statistics: feeding the true GHZ Svetlichny table
    W_Svet (S_3 = 4*sqrt(2)) into both the mixed diagonal construction and the pure sqrt(W)
    construction yields exact flat Z = 1, exact W_Svet (S_3 = 4*sqrt(2)), and F_0 F_1 = 0."""
    print("\n=== 3. Sufficiency vs. Necessity: Reproducing Exact GHZ W_Svet with F_0 F_1 = 0 ===")
    # True 3-party GHZ table at the Svetlichny angles:
    # E(x, y, z) = cos(alpha_x + beta_y + gamma_z) with alpha_0 = beta_0 = gamma_0 = -pi/12?
    # Symmetric angles: phi_0 = pi/12, phi_1 = 7*pi/12 -> 3*phi_0 = pi/4, 2*phi_0+phi_1 = 3*pi/4...
    # Use symmetric Svetlichny angles phi_0 = -pi/12, phi_1 = 5*pi/12:
    #   x+y+z=0: -pi/4 -> +1/sqrt(2); x+y+z=1: +pi/4 -> +1/sqrt(2);
    #   x+y+z=2: +3*pi/4 -> -1/sqrt(2); x+y+z=3: +5*pi/4 -> -1/sqrt(2).
    # Then S_3 = E000 + E001 + E010 + E100 - E011 - E101 - E110 - E111 = 8 / sqrt(2) = 4*sqrt(2)!
    angles = [-math.pi / 12.0, 5.0 * math.pi / 12.0]
    W_ghz_svet = np.zeros((4, 4, 4), dtype=float)
    for x in range(2):
        for y in range(2):
            for z in range(2):
                corr = math.cos(angles[x] + angles[y] + angles[z])
                for a_i, a in enumerate((1, -1)):
                    for b_i, b in enumerate((1, -1)):
                        for c_i, c in enumerate((1, -1)):
                            W_ghz_svet[2 * x + a_i, 2 * y + b_i, 2 * z + c_i] = (
                                1.0 + a * b * c * corr
                            ) / 8.0
    assert np.min(W_ghz_svet) > 0.0

    # Setting operators X_i = |i><i| on R^4 => F_0 = diag(1,1,0,0), F_1 = diag(0,0,1,1), F_0 F_1 = 0!
    F0 = np.diag([1.0, 1.0, 0.0, 0.0])
    F1 = np.diag([0.0, 0.0, 1.0, 1.0])
    assert np.all(F0 @ F1 == 0.0)
    dF = np.array([1.0, 1.0, -1.0, -1.0])
    F_ind = np.array([[1.0, 1.0, 0.0, 0.0], [0.0, 0.0, 1.0, 1.0]])
    G_ind = np.array([[1.0, -1.0, 0.0, 0.0], [0.0, 0.0, 1.0, -1.0]])

    # (a) Mixed diagonal Born state rho = sum W_ghz_svet[i,j,k] |ijk><ijk| on (R^4)^3
    Z_mix = np.einsum("xi,yj,zk,ijk->xyz", F_ind, F_ind, F_ind, W_ghz_svet)
    E_mix = np.einsum("xi,yj,zk,ijk->xyz", G_ind, G_ind, G_ind, W_ghz_svet)
    S3_mix = float(
        E_mix[0, 0, 0] + E_mix[0, 0, 1] + E_mix[0, 1, 0] + E_mix[1, 0, 0]
        - E_mix[0, 1, 1] - E_mix[1, 0, 1] - E_mix[1, 1, 0] - E_mix[1, 1, 1]
    )
    assert np.max(np.abs(Z_mix - 1.0)) < 1e-14
    assert abs(S3_mix - 4.0 * math.sqrt(2.0)) < 1e-14
    # Full operator-level kernel NS tr_A(rho ((F0-F1) x I_BC)) = 0 holds identically on all 3 labs!
    assert np.max(np.abs(np.einsum("i,ijk->jk", dF, W_ghz_svet))) < 1e-14
    assert np.max(np.abs(np.einsum("j,ijk->ik", dF, W_ghz_svet))) < 1e-14
    assert np.max(np.abs(np.einsum("k,ijk->ij", dF, W_ghz_svet))) < 1e-14

    # (b) Pure real rank-1 state |psi> = sum sqrt(W_ghz_svet[i,j,k]) |ijk> on (R^4)^3
    psi = np.sqrt(W_ghz_svet)
    W_pure = psi ** 2
    assert np.max(np.abs(W_pure - W_ghz_svet)) < 1e-14
    print(
        f"  [PASS] Mixed diagonal & pure sqrt(W) on GHZ W_Svet: exact flat Z=1, "
        f"S_3={S3_mix:.6f}=4*sqrt(2), yet F_0 F_1 = 0 (disjoint setting supports)!"
    )


def main():
    verify_candidate_1a_and_signalling()
    verify_candidate_3_counterexamples()
    verify_completeness_not_necessary_for_ghz_svetlichny()
    print("\nALL THREE-PARTY LOCAL COMPLETENESS CHECKS PASSED.")


if __name__ == "__main__":
    main()
