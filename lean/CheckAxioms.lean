import BellCeilings

/-!
# Axiom Audit for `BellCeilings`

Run from `lean/` with:
```bash
lake env lean CheckAxioms.lean
```
Every main theorem below must depend only on Lean/Mathlib's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero custom axioms.
-/

-- T6 QCA Arithmetic No-Go
#print axioms BellCeilings.T6.elimination_identity
#print axioms BellCeilings.T6.t6_rational_nogo
#print axioms BellCeilings.T6.t6_rational_open_interval_nogo
#print axioms BellCeilings.T6.t6_conjugate_N_bound
#print axioms BellCeilings.T6.t6_sqrt2_minus_1_unique
#print axioms BellCeilings.T6.t6_trace_W
#print axioms BellCeilings.T6.t6_trace_W_sq
#print axioms BellCeilings.T6.t6_matrix_rational_nogo
#print axioms BellCeilings.T6.t6_no_integer_similarity
#print axioms BellCeilings.T6.t6_no_complex_integer_similarity

-- Jordan's Lemma & 2x2 Schmidt Decomposition
#print axioms BellCeilings.Jordan.JordanDecomp.parseval
#print axioms BellCeilings.Jordan.jordan_lemma
#print axioms BellCeilings.TwoQubit.schmidt_two_qubit
#print axioms BellCeilings.TwoQubit.schmidt_max_product_overlap
#print axioms BellCeilings.TwoQubit.two_qubit_matrix_chsh_bound

-- Fixed-Angle n >= 3 Fully-Separable Mermin Ceiling
#print axioms BellCeilings.FixedAngleMermin.binomial_am_gm_bound
#print axioms BellCeilings.FixedAngleMermin.product_overlap_am_gm
#print axioms BellCeilings.FixedAngleMermin.secular_bound
#print axioms BellCeilings.FixedAngleMermin.cauchy_schwarz_dual_bound
#print axioms BellCeilings.FixedAngleMermin.fixed_angle_mermin_ceiling
#print axioms BellCeilings.FixedAngleMermin.fixed_angle_mermin_tight

-- CHSH Analytic Core, Cone Lift, Contraction Hull & Multipartite Algebra
#print axioms BellCeilings.CHSH.chshCeil_jensen
#print axioms BellCeilings.CHSH.egLowerBound_of_chsh
#print axioms BellCeilings.CHSH.two_qubit_chsh_bound
#print axioms BellCeilings.CHSH.two_qubit_chsh_tight
#print axioms BellCeilings.CHSH.cone_projection_le_residual
#print axioms BellCeilings.CHSH.chsh_arbitrary_dim_lift
#print axioms BellCeilings.CHSH.chsh_mixed_state_lift
#print axioms BellCeilings.CHSH.contraction_convex_hull_involutions
#print axioms BellCeilings.CHSH.mabk_bipartition_chsh
#print axioms BellCeilings.CHSH.svetlichny_bipartition_chsh
#print axioms BellCeilings.CHSH.mabk_gme_ceiling
#print axioms BellCeilings.CHSH.svetlichny_gme_ceiling
#print axioms BellCeilings.CHSH.mabk_gme_EG_lower_bound
#print axioms BellCeilings.CHSH.svetlichny_gme_EG_lower_bound
#print axioms BellCeilings.CHSH.mabk_r_pocket_scale
#print axioms BellCeilings.CHSH.mabk_r_pocket_cap

-- End-to-End Arbitrary-Dimension POVM QuantumStrategy CHSH & Matrix-Level GME
#print axioms BellCeilings.Strategy.arbitrary_dim_involution_chsh_bound
#print axioms BellCeilings.Strategy.hermitian_contraction_convex_hull
#print axioms BellCeilings.Strategy.arbitrary_dim_contraction_chsh_bound
#print axioms BellCeilings.Strategy.QuantumStrategy.quantum_strategy_chsh_ceiling
#print axioms BellCeilings.Strategy.QuantumStrategy.quantum_strategy_EG_lower_bound
#print axioms BellCeilings.Strategy.mabk_matrix_gme_ceiling
#print axioms BellCeilings.Strategy.svetlichny_matrix_gme_ceiling

-- End-to-End Kronecker-Product Multipartite MABK & Svetlichny GME Ceilings
#print axioms BellCeilings.Multipartite.mabk_norm_bound
#print axioms BellCeilings.Multipartite.mabk_rescaled_contractions
#print axioms BellCeilings.Multipartite.svetlichny_rescaled_contractions
#print axioms BellCeilings.Multipartite.mabk_append_split
#print axioms BellCeilings.Multipartite.kronecker_mabk_gme_ceiling
#print axioms BellCeilings.Multipartite.kronecker_svetlichny_gme_ceiling

-- Mixed states: spectral decomposition + Jensen (overlap with a pure product state)
#print axioms BellCeilings.Mixed.mixed_lift
#print axioms BellCeilings.Mixed.mixed_contraction_chsh_bound
#print axioms BellCeilings.Mixed.mixed_kronecker_mabk_gme_ceiling
#print axioms BellCeilings.Mixed.mixed_kronecker_svetlichny_gme_ceiling

-- T6: no finite order, no finite-order dilation (ancillas)
#print axioms BellCeilings.T6.trace_isIntegral_of_pow_eq_one
#print axioms BellCeilings.T6.t6_no_finite_order
#print axioms BellCeilings.T6.t6_no_finite_order_real
#print axioms BellCeilings.T6.pow_eq_one_of_isometric_intertwining
#print axioms BellCeilings.T6.t6_no_finite_order_dilation
#print axioms BellCeilings.Mixed.ensemble_contraction_chsh_bound
#print axioms BellCeilings.T6.pow_eq_smul_one_of_isometric_intertwining
#print axioms BellCeilings.T6.t6_no_phase_finite_order
#print axioms BellCeilings.T6.t6_no_phase_dilation

-- Correlation budget: entropy deficit bounds the measurement dependence of Bell trials
#print axioms CorrelationBudget.gibbs
#print axioms CorrelationBudget.entropy_le_log_card
#print axioms CorrelationBudget.entropy_comp_equiv
#print axioms CorrelationBudget.entropy_le_bistochastic
#print axioms CorrelationBudget.deficit_comp_equiv
#print axioms CorrelationBudget.deficit_bistochastic_le
#print axioms CorrelationBudget.deficit_embed
#print axioms CorrelationBudget.entropy_add_le
#print axioms CorrelationBudget.sum_mutualInfo_le_deficit
#print axioms CorrelationBudget.bell_trials_le_deficit

-- Entanglement price of a CHSH violation (pure states, any dimension)
#print axioms BellCeilings.Price.binEntropy_le_entropy
#print axioms BellCeilings.Price.eigenvalue_eq_overlap
#print axioms BellCeilings.Price.entanglement_entropy_price

-- Superdeterministic price of a CHSH trial (Hall–Branciard I_R), and the unconditional trial count
#print axioms CorrelationBudget.exists_loss
#print axioms CorrelationBudget.chshValue_le
#print axioms CorrelationBudget.fano_loss
#print axioms CorrelationBudget.fano_bound_mono
#print axioms CorrelationBudget.trial_price
#print axioms CorrelationBudget.chsh_trials_le_deficit

-- General Bell-game price D(p_win || p_loc) and the GHZ instance
#print axioms CorrelationBudget.game_price_chernoff
#print axioms CorrelationBudget.chernoff_opt
#print axioms CorrelationBudget.game_price_kl
#print axioms CorrelationBudget.game_price_perfect
#print axioms CorrelationBudget.game_trials_le_deficit
#print axioms CorrelationBudget.game_trials_perfect_le_deficit
#print axioms CorrelationBudget.ghz_loses_one
#print axioms CorrelationBudget.ghz_trials_le_deficit

-- Uniform start on a macrostate (Boltzmann form of a low-entropy start)
#print axioms CorrelationBudget.uniformOn_isDist
#print axioms CorrelationBudget.entropy_uniformOn
#print axioms CorrelationBudget.deficit_uniformOn
#print axioms CorrelationBudget.chsh_trials_le_macrostate
#print axioms CorrelationBudget.ghz_trials_le_macrostate

-- Local purity ceiling and the mixed-state marginal entropy price (Neon's Theorem 3.1)
#print axioms BellCeilings.Price.quad_ptraceB
#print axioms BellCeilings.Price.exists_prod_overlap
#print axioms BellCeilings.Price.mixed_local_ceiling
#print axioms BellCeilings.Price.mixed_eigen_ceiling
#print axioms BellCeilings.Price.mixed_marginal_entropy_price

-- Counting the configurations of one world that win adaptive trials (Neon's Theorem 5.1(1))
#print axioms CorrelationBudget.sum_prod_adaptive_le
#print axioms CorrelationBudget.adaptive_count_le
#print axioms CorrelationBudget.world_count_le
#print axioms CorrelationBudget.world_count_log
#print axioms CorrelationBudget.world_macrostate_le
#print axioms CorrelationBudget.chsh_memory_count_le
#print axioms CorrelationBudget.ghz_memory_count_le

-- Settings computed by a function: the circuit-evaluation reduction (Neon's Theorem F2.2(1))
#print axioms CorrelationBudget.fibreChsh_eq
#print axioms CorrelationBudget.chshAt_excess
#print axioms CorrelationBudget.circuit_reduction
#print axioms CorrelationBudget.circuit_agreement
#print axioms CorrelationBudget.balanced_xorAll
#print axioms CorrelationBudget.sum_noisyNear_sign
#print axioms CorrelationBudget.noisy_access_chsh_le
#print axioms CorrelationBudget.noisy_access_chsh_le_pow

-- CHSH under measurement dependence, distance form
#print axioms CorrelationBudget.chsh_le_min_pair
#print axioms CorrelationBudget.chsh_le_mdl
#print axioms CorrelationBudget.chsh_le_one_sided
#print axioms CorrelationBudget.chsh_le_product

-- The local price on the lab cut
#print axioms CorrelationBudget.cutInfo_pushCut_le
#print axioms CorrelationBudget.cutInfo_labJoint
#print axioms CorrelationBudget.same_cut_price
#print axioms CorrelationBudget.condInfo_le_log_card
#print axioms CorrelationBudget.isoTable_chsh
#print axioms CorrelationBudget.isotropic_same_cut_price
#print axioms CorrelationBudget.tsirelson_same_cut_price

-- Two-sided noisy access (diamond bound) and attainment of the game price
#print axioms CorrelationBudget.diamond_chsh_le
#print axioms CorrelationBudget.two_sided_noisy_access_le
#print axioms CorrelationBudget.game_price_attained
#print axioms CorrelationBudget.chsh_price_attained

-- The normaliser over all pairs of settings (certified all-pairs bound)
#print axioms CorrelationBudget.sqrt_sum_sq_add_le
#print axioms CorrelationBudget.l1_change_le
#print axioms CorrelationBudget.chsh_le_all_pairs

-- Reflection positivity gives Tsirelson's bound for mirror-symmetric positive laws
#print axioms CorrelationBudget.crossForm_le_of_abs_le
#print axioms CorrelationBudget.chsh_le_of_posSemidef
#print axioms CorrelationBudget.crossForm_nonneg_of_posSemidef
#print axioms CorrelationBudget.reflection_positive_chsh_le

-- Rotor coupling 1 + V cos D on N angles: completely positive for V <= 1/(2 cos^2(pi/N))
#print axioms BellCeilings.RotorThreshold.rotor_cp_le_threshold

-- Exact laws with an invertible boundary reading: a PSD coarse-grained coupling is completely positive
#print axioms CorrelationBudget.zeroOne_psd_isCP
#print axioms CorrelationBudget.isCP_conj
#print axioms CorrelationBudget.psd_conj_zeroOne_isCP
#print axioms CorrelationBudget.cp_chsh_le_two
#print axioms CorrelationBudget.exact_law_invertible_reading_chsh_le_two

-- History cost of exact mirror-symmetric laws approaching Tsirelson's bound
#print axioms CorrelationBudget.two_mul_sq_ne_sq
#print axioms CorrelationBudget.eight_mul_sq_ne_sq
#print axioms CorrelationBudget.eight_mul_sq_sub_sq_ge_one
#print axioms CorrelationBudget.rational_tsirelson_gap_ge
#print axioms CorrelationBudget.rational_history_cost_ge
#print axioms CorrelationBudget.even_tsirelson_gap_ge
#print axioms CorrelationBudget.crossFormInt_parity
#print axioms CorrelationBudget.exact_mirror_law_tsirelson_gap_ge
#print axioms CorrelationBudget.exact_mirror_law_history_cost_ge
#print axioms CorrelationBudget.pell_pythagorean_gap_eq
#print axioms CorrelationBudget.pell_pythagorean_gap_le

-- Pairwise reflection-positive triangle no-go & 3-way CP ceilings for Mermin M3 and Svetlichny S3
#print axioms CorrelationBudget.trace_posSemidef_mul_sq_nonneg
#print axioms CorrelationBudget.posSemidef_mul_eq_zero_of_trace_mul_sq_eq_zero
#print axioms CorrelationBudget.posSemidef_eq_of_flat_cubic_trace
#print axioms CorrelationBudget.mermin_trace_sos_identity
#print axioms CorrelationBudget.psd_triangle_mermin_le_two
#print axioms CorrelationBudget.psd_triangle_svetlichny_le_four
#print axioms CorrelationBudget.psd_flat_triangle_mermin_le_two
#print axioms CorrelationBudget.psd_flat_triangle_svetlichny_le_four
#print axioms CorrelationBudget.pairwise_rp_triangle_mermin_le_two
#print axioms CorrelationBudget.pairwise_rp_triangle_svetlichny_le_four
#print axioms CorrelationBudget.three_way_cp_cubic_identity
#print axioms CorrelationBudget.three_way_cp_mermin_le_two
#print axioms CorrelationBudget.three_way_cp_svetlichny_le_four

-- Minimum boundary dimension (N_min = 7 general, 8 unbiased) & strict Tsirelson gap for N <= 6
#print axioms CorrelationBudget.crossForm_cauchy_schwarz
#print axioms CorrelationBudget.tsirelson_boundary_dim_bounds
#print axioms CorrelationBudget.tsirelson_boundary_dim_ge_seven
#print axioms CorrelationBudget.tsirelson_boundary_dim_ge_eight_of_unbiased
#print axioms CorrelationBudget.strict_tsirelson_gap_of_le_six
#print axioms CorrelationBudget.strict_tsirelson_gap_unbiased_of_le_seven

-- Three-party positivity cones: SlicePSD local no-go & 1-vs-2 CutDNN quantum ceilings
#print axioms CorrelationBudget.triApply_mermin_sos_identity
#print axioms CorrelationBudget.slice_psd_mermin_le_two
#print axioms CorrelationBudget.slice_psd_svetlichny_le_four
#print axioms CorrelationBudget.cut_rp_mermin_le_four
#print axioms CorrelationBudget.cut_rp_svetlichny_le_four_sqrt2
#print axioms CorrelationBudget.cut_rp_pair_sym_svetlichny_le_four
#print axioms CorrelationBudget.cut_rp_product_mermin_le_four
#print axioms CorrelationBudget.cut_rp_product_svetlichny_le_four_sqrt2

-- Three-party local completeness: 1-vs-2 cut RP, same-lab mirror flatness, and pure kernel-level NS
#print axioms CorrelationBudget.psd_zero_self_orthog
#print axioms CorrelationBudget.cut_rp_enforces_kernel_completeness
#print axioms CorrelationBudget.cut_rp_enforces_observed_ns
#print axioms CorrelationBudget.born_self_overlap_flat_eq_on_supp_real
#print axioms CorrelationBudget.born_self_overlap_flat_eq_on_supp_complex
#print axioms CorrelationBudget.pure_born_kernel_ns_enforces_completeness

-- Maximality and the cosine: no-kink chain violation, slowest response, CP Hadamard closure, finite-Z chains
#print axioms CorrelationBudget.local_chain_disagreement_le
#print axioms CorrelationBudget.zero_kink_violates_chain
#print axioms CorrelationBudget.covariant_odd_curvature_ge_one
#print axioms CorrelationBudget.covariant_odd_curvature_eq_one_iff
#print axioms CorrelationBudget.isCP_hadamard
#print axioms CorrelationBudget.isCP_hadamard_pow
#print axioms CorrelationBudget.finite_Z_chain_local_disagreement_ge
#print axioms CorrelationBudget.finite_Z_strict_chain_requires_Z_gt
#print axioms BellCeilings.ChainCosine.fan_identity
#print axioms BellCeilings.ChainCosine.arc_le
#print axioms BellCeilings.ChainCosine.twisted_chain_stable
#print axioms BellCeilings.ChainCosine.FlatRPLaw.chain_gap
#print axioms BellCeilings.ChainCosine.FlatRPLaw.chain_le
#print axioms BellCeilings.ChainCosine.FlatRPLaw.arc_theorem
#print axioms BellCeilings.ChainCosine.FlatRPLaw.recurrence_null
#print axioms BellCeilings.ChainCosine.FlatRPLaw.arc_stable
#print axioms BellCeilings.ChainCosine.FlatRPLaw.cosine_of_continuous
#print axioms BellCeilings.ChainCosine.FlatRPLaw.lipschitz_bound
#print axioms BellCeilings.ChainCosine.FlatRPLaw.lipschitz_stable
#print axioms BellCeilings.ChainCosine.FlatRPLaw.rotorLaw_maximal
#print axioms BellCeilings.ChainCosine.kernel_arc_theorem
#print axioms BellCeilings.ChainCosine.card_settings_le
#print axioms BellCeilings.ChainCosine.maximal_chain_le_card

-- Hard-exclusion taboo source for 1 + cos Δ
#print axioms CorrelationBudget.pathTransfer_mulVec_pathMode
#print axioms CorrelationBudget.pathMode_orthonormal
#print axioms CorrelationBudget.pathMode_sum_even_eq_zero
#print axioms CorrelationBudget.top_mode_sq_eq_one_add_cos
#print axioms CorrelationBudget.pathEigval_strict_gap_three
#print axioms CorrelationBudget.pathTransfer_pow_mulVec_eq
#print axioms CorrelationBudget.taboo_normalized_coupling_rate
#print axioms CorrelationBudget.taboo_normalized_coupling_tendsto
#print axioms CorrelationBudget.one_sided_taboo_chsh_eq
#print axioms CorrelationBudget.one_sided_taboo_chsh_lt_two

-- Born-crossing theorem, circle/SO(3)/partly-entangled applications, wide-zone failure, 3D twist average
#print axioms CorrelationBudget.born_crossing_of_signed_gram
#print axioms CorrelationBudget.born_crossing_of_signed_posSemidef
#print axioms CorrelationBudget.born_crossing_quadForm_nonneg
#print axioms CorrelationBudget.not_signed_psd_of_neg_quadForm
#print axioms CorrelationBudget.flat_born_sum_eq
#print axioms CorrelationBudget.flat_born_readout_is_quantum
#print axioms CorrelationBudget.circle_taboo_born_crossing
#print axioms CorrelationBudget.so3_taboo_born_crossing
#print axioms CorrelationBudget.partly_entangled_born_crossing
#print axioms CorrelationBudget.partly_entangled_flat_Z
#print axioms CorrelationBudget.wide_zone_n8_w1_not_signed_psd
#print axioms CorrelationBudget.so3_twist_average_two_point
#print axioms CorrelationBudget.so3_twist_average_integral
#print axioms CorrelationBudget.circle_sharp_readout_rigidity
-- SharedMapSimplex
#print axioms SharedMapSimplex.sharedMap_inner_eq
#print axioms SharedMapSimplex.sharedMap_sum_sq_eq
#print axioms SharedMapSimplex.sharedMap_slater_det_eq
#print axioms SharedMapSimplex.orthonormalSimplex_det_sq
#print axioms SharedMapSimplex.sharedMap_slater_det_eq_zero_iff
#print axioms SharedMapSimplex.simplex2_isOrthonormalSimplex
#print axioms SharedMapSimplex.simplex3_isOrthonormalSimplex
#print axioms SharedMapSimplex.det_second_partial_eq_zero
#print axioms SharedMapSimplex.det_euler_homog
#print axioms SharedMapSimplex.sharedMap_groundState_eigenvalue
#print axioms SharedMapSimplex.sharedMap_groundState_eigenvalue_2d
#print axioms SharedMapSimplex.sharedMap_groundState_eigenvalue_3d
-- DysonWeylSource
#print axioms DysonWeylSource.weyl_vandermonde_sq
#print axioms DysonWeylSource.sin_sq_half_eq
#print axioms DysonWeylSource.s3Chart_norm_sq
#print axioms DysonWeylSource.s3Chart_hasDerivAt_psi
#print axioms DysonWeylSource.s3Chart_hasDerivAt_theta
#print axioms DysonWeylSource.s3Chart_hasDerivAt_phi
#print axioms DysonWeylSource.s3_metric_gram_eq_diag
#print axioms DysonWeylSource.s3_metric_gram_det
#print axioms DysonWeylSource.relabeled_unitary_coupling
#print axioms DysonWeylSource.unitary_coupling_flat_Z
#print axioms DysonWeylSource.unitary_coupling_relabeled_correlator
#print axioms DysonWeylSource.unitary_coupling_chsh_tsirelson
#print axioms DysonWeylSource.doob_dyson_intertwining
#print axioms DysonWeylSource.su2_character_eigenvalue
#print axioms DysonWeylSource.setting_independent_of_distant_angle
#print axioms DysonWeylSource.mobiusBloch_unit
#print axioms DysonWeylSource.partly_entangled_from_haar_u2
#print axioms DysonWeylSource.partly_entangled_mobius_flat_Z
#print axioms DysonWeylSource.stereoInv_unit
#print axioms DysonWeylSource.stereoInv_chordal_identity
#print axioms DysonWeylSource.sphere_singlet_flat_Z_and_correlator
#print axioms DysonWeylSource.u3_global_pi_shift
#print axioms DysonWeylSource.u3_correlator_zero_and_normalizer
-- LocalChainModel
#print axioms LocalChainModel.avgAbsCos_zero
#print axioms LocalChainModel.avgAbsCos_succ
#print axioms LocalChainModel.avgAbsCos_one
#print axioms LocalChainModel.chainWeight_nonneg
#print axioms LocalChainModel.chain_flat_Z
#print axioms LocalChainModel.chain_no_signalling_A
#print axioms LocalChainModel.chain_no_signalling_B
#print axioms LocalChainModel.chain_correlator_eq
#print axioms LocalChainModel.chain_chsh_eq
#print axioms LocalChainModel.chain_chsh_zero_lt_two
#print axioms LocalChainModel.chain_chsh_one_gt_two
#print axioms LocalChainModel.sin_pow_shift_equiv
#print axioms LocalChainModel.undoubled_chain_nonflat_Z
#print axioms LocalChainModel.sphere_chain_vis
#print axioms LocalChainModel.sphere_chsh_thresholds
-- LocalChainSaturation
#print axioms LocalChainSaturation.avgAbsCos_ge_ratio
#print axioms LocalChainSaturation.avgAbsCos_le_one
#print axioms LocalChainSaturation.avgAbsCos_tendsto_one
#print axioms LocalChainSaturation.avgAbsCos_sq_lower
#print axioms LocalChainSaturation.avgAbsCos_sq_upper
#print axioms LocalChainSaturation.chain_chsh_sandwich
#print axioms LocalChainSaturation.chain_chsh_shortfall_tendsto
#print axioms LocalChainSaturation.chain_chsh_tendsto_tsirelson
#print axioms LocalChainSaturation.qrf_u1_opt_shortfall_tendsto
#print axioms LocalChainSaturation.qrf_small_m_separation
#print axioms LocalChainSaturation.qrf_3d_vs_sphere_chain_shortfall
#print axioms LocalChainSaturation.ghzChainWeight_nonneg
#print axioms LocalChainSaturation.ghzChain_flat_Z
#print axioms LocalChainSaturation.ghzChain_no_signalling_1
#print axioms LocalChainSaturation.ghzChain_no_signalling_2
#print axioms LocalChainSaturation.ghzChain_correlator_eq
#print axioms LocalChainSaturation.ghzChain_mermin_eq
#print axioms LocalChainSaturation.ghzChain_svetlichny_eq
#print axioms LocalChainSaturation.ghzChain_mermin_one_gt_two
#print axioms LocalChainSaturation.ghzChain_svetlichny_two_gt_four
#print axioms LocalChainSaturation.ghzChain_saturation_and_shortfall
-- ExactQrfAndCorrelatedContacts
#print axioms ExactQrfAndCorrelatedContacts.totalSpin_spectral_gap
#print axioms ExactQrfAndCorrelatedContacts.qrfProbPlus_eq
#print axioms ExactQrfAndCorrelatedContacts.qrfProbMinus_eq
#print axioms ExactQrfAndCorrelatedContacts.qrfProb_nonneg
#print axioms ExactQrfAndCorrelatedContacts.qrfExpectedOutcome
#print axioms ExactQrfAndCorrelatedContacts.qrfBias_add_quality
#print axioms ExactQrfAndCorrelatedContacts.sphereChain_quality_exact
#print axioms ExactQrfAndCorrelatedContacts.sphereChain_eq_qrfQuality_at_odd_N
#print axioms ExactQrfAndCorrelatedContacts.spinHalfOverlap_norm
#print axioms ExactQrfAndCorrelatedContacts.spinHalfOverlap_dipole
#print axioms ExactQrfAndCorrelatedContacts.spinHalfOverlap_mean
#print axioms ExactQrfAndCorrelatedContacts.chainWeight_ne_spinHalfOverlap_at_equator
#print axioms ExactQrfAndCorrelatedContacts.qrf_chsh_minus_N3
#print axioms ExactQrfAndCorrelatedContacts.qrf_chsh_plus_N5_gt_two
#print axioms ExactQrfAndCorrelatedContacts.sphere_bias_quality_identity
#print axioms ExactQrfAndCorrelatedContacts.sphere_bias_quality_diamond
#print axioms ExactQrfAndCorrelatedContacts.sphere_smooth_strict_gap
#print axioms ExactQrfAndCorrelatedContacts.sphere_antipodal_exact_qrf_match
#print axioms ExactQrfAndCorrelatedContacts.smoothNL_symmetric
#print axioms ExactQrfAndCorrelatedContacts.sphere_smooth_NL_tendsto_qrf
#print axioms ExactQrfAndCorrelatedContacts.corrContact_shortfall_sandwich
#print axioms ExactQrfAndCorrelatedContacts.sineStatePoly_nonneg
#print axioms ExactQrfAndCorrelatedContacts.sineStatePoly_integral
#print axioms ExactQrfAndCorrelatedContacts.sineStatePoly_cos_integral
#print axioms ExactQrfAndCorrelatedContacts.sineCoeff_eigenvalue_identity
#print axioms ExactQrfAndCorrelatedContacts.sineState_cos_moment_eq
#print axioms ExactQrfAndCorrelatedContacts.sineState_corrContact_heisenberg_bound
#print axioms ExactQrfAndCorrelatedContacts.staggered_m2_beats_indep
#print axioms ExactQrfAndCorrelatedContacts.sphere_corr_m2_vis_eq
#print axioms ExactQrfAndCorrelatedContacts.sphere_corr_m2_beats_two
#print axioms ExactQrfAndCorrelatedContacts.circleCoherent_symmetric_quality
#print axioms ExactQrfAndCorrelatedContacts.circleCoherent_antipodal_quality_and_bias
#print axioms ExactQrfAndCorrelatedContacts.circle_second_order_match_at_odd_N
-- GhzLocalSplits
#print axioms GhzLocalSplits.inplane_tree_split_invariant
#print axioms GhzLocalSplits.inplane_marginal_uniform
#print axioms GhzLocalSplits.inplane_chain_flat_Z
#print axioms GhzLocalSplits.inplane_chain_proper_marginal_zero
#print axioms GhzLocalSplits.inplane_chain_correlator_eq
#print axioms GhzLocalSplits.inplane_device_scaling_lower
#print axioms GhzLocalSplits.inplane_device_scaling_upper
#print axioms GhzLocalSplits.inplane_m1_gt_inv_sqrt2
#print axioms GhzLocalSplits.ghzSplit_normSq_eq
#print axioms GhzLocalSplits.ghzSplit_A_nonneg
#print axioms GhzLocalSplits.ghzSplit_norm_eq_weight
#print axioms GhzLocalSplits.ghzSplit_stereographic_mult
#print axioms GhzLocalSplits.evalTree_root_eq_ghz_formula
#print axioms GhzLocalSplits.ghzBorn_eq_bloch_formula
#print axioms GhzLocalSplits.isometry_one_to_two_split
#print axioms GhzLocalSplits.isometry_overlap_eq_bloch
#print axioms GhzLocalSplits.ghz3d_finite_device_flat_Z
#print axioms GhzLocalSplits.ghz3d_finite_device_no_signalling
#print axioms GhzLocalSplits.ghz3d_no_depth_indep_forward_split
#print axioms GhzLocalSplits.product_bell_overlap_le_half
#print axioms GhzLocalSplits.bellWitnessBloch_nonneg
#print axioms GhzLocalSplits.cnot_no_positive_local_rule
#print axioms GhzLocalSplits.entangling_gate_no_equatorial_positive_rule
#print axioms GhzLocalSplits.local_and_swap_preserve_products
-- DysonClasses
#print axioms DysonClasses.even_of_contDiffAt_abs_rpow
#print axioms DysonClasses.classKernel_injective
#print axioms DysonClasses.chsh_le_two_of_common_weight
#print axioms DysonClasses.Table.flat
#print axioms DysonClasses.Table.no_signalling
#print axioms DysonClasses.Table.chsh_le_two
#print axioms DysonClasses.Table.chsh_lt_tsirelson
#print axioms DysonClasses.sharpTable_chsh
#print axioms DysonClasses.tsirelson_iff_complex
#print axioms DysonClasses.sharp_flat_iff_complex
-- ProvedGaps
#print axioms ProvedGaps.Blocks.half_weight
#print axioms ProvedGaps.Blocks.second_level
#print axioms ProvedGaps.temple
#print axioms ProvedGaps.Blocks.energy_floor
#print axioms ProvedGaps.weight_below_half_fails
