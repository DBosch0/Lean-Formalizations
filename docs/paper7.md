# Paper VII · Lean claim map

The [statement audit](../../notes/paper7_statement_audit.md) links each numbered result to the corresponding Lean source and records the scope of the comparison.

The [paper](../../papers/paper7/paper7.tex) uses exact sample gradients on a single reused Gaussian design. The [first module](../FrozenCGMT/Attention/Proportional.lean) proves deterministic implications in namespace FrozenCGMT.Attention.Proportional. No theorem below assumes an axiom about the attention model.

| Manuscript | Lean declaration | What the proof takes as input |
|---|---|---|
| After 6.1 | cone_step | Relative perpendicular lower bound and total norm upper bound for a nonzero state |
| 6.3 | response_gap, opposite_rankings | The projected polynomial responses, ordering of the gains, signs of the return terms and positive teacher factor |
| 6.4 | duration_lower | The four real inequalities on P, H and U used to bound the population coefficient |
| 6.4 | ratio_step | A symmetric map and two norm bounds on consecutive defects in a real inner product space |
| 6.4 | persistent_growth | Apply to norms starting at the fast step, with C equal to the row remainder constant times d and r equal to b/√d. persistent_growth_rate proves the invariant for any gain g and sustained rate l with 20l² ≥ 22 and 21Cr² < g − l. |
| Auxiliary estimates | shadow_bound, escape_by | One-step comparison to a reference trajectory and a terminal margin for the exit test. The growing-time argument uses ratio_step and persistent_growth_rate. |

## Verification boundary

All 29 numbered results have analytical proofs in Lean. Of these, 26 are proved without external numerical certificates. Three use the following explicit hypotheses. Neither hypothesis is declared as an axiom.

- **5.1 and 5.2** use [LogisticTable](../FrozenCGMT/Attention/ShortcutLogisticTable.lean). The three axial interval rows, five endpoint signs and four transverse bounds come from [the interval computation](../../code/p7_logistic.cpp) recorded in [logistic.txt](../../paper7_data/logistic.txt). The kernel checks the first lower sign via positional_left, mesh_M_left and verified_inputs. LogisticTable.checks supplies LogisticChecks. LogisticTable.basins supplies BasinData and SpectrumBounds with the same roots. Apply logistic_duration, logistic_matched and logistic_ceil to that BasinData. The comparison population_after_switch following 8.1 uses the same input.
- **9.3** uses [PassageTable](../FrozenCGMT/Attention/ShortcutPassageTable.lean). The [external program](../../code/p7_tube.sh) checks nine single paths and four suppression/restoration pairs under the stated arithmetic assumptions. [tube.txt](../../paper7_data/tube.txt) is a summary. Replaying the program requires the full designs and intermediate calculations. PassageStep contains the centre defect, field, block, matrix and factor inequalities. PassageTable.checks turns these, the radii, terminal tests and ranking margins into CaptureChecks. PassageTable.capture, CaptureChecks.outcomes and CaptureChecks.open_positive prove the reported table, sharper tail indices and open positive-probability persistence.

The empirical tables are reproducibility results. Eventual capture with high probability along growing-dimensional Gaussian designs remains an open question. The dated or incremental entries below describe stages of the proof. The table and verification boundary give the current status.

### Repeating the audit

From the lean directory, run

~~~bash
lake build && lake lean scratch/Axioms.lean > .lake/paper7-axioms.log && python3 scratch/paper7_audit.py .lake/paper7-axioms.log
~~~

The final run matched 29 labels, 395 imported modules and 2,771 public Paper VII theorems and lemmas. The project audit checked 6,967 declarations, including two with no axioms. The only dependencies were propext, Classical.choice and Quot.sound. The script checks label order, the source registration convention, placeholders and Lean output. Matching paper statements to Lean signatures still requires mathematical review.

## Statement inventory

[ShortcutClaims](../FrozenCGMT/Attention/ShortcutClaims.lean) defines eight propositions in FrozenCGMT.Attention.Shortcut. [ShortcutProofs](../FrozenCGMT/Attention/ShortcutProofs.lean) proves six with swap_gap, optimal_order, clock_gap, tube_bound, energy_bound and axial_return, and proves energy_increments. MatchedClaim follows from matched_wide. DurationClaim follows from the stronger duration_wide. OrderClaim restricts swaps to the specified length. EnergyClaim admits an additive constant and an unbounded subsequence of horizons. Both files are registered in the root and all public proofs are listed in scratch/Axioms.lean.

This inventory uses stable LaTeX labels. Theorems 2.2, 3.2, 4.1, 4.2, 6.1, 6.2, 6.3, 6.4, 7.1, 7.2, 7.3, 8.1, 9.1, 10.1, 10.2, 10.4 and D.1 and Propositions 2.1, 2.3, 3.1, 8.2, 8.3, 9.2, 10.3, A.1 and C.1 are proved end to end. The other three rows are proved under the external certificate hypotheses above. Eventual high-probability Gaussian capture is a research question outside the inventory.

| Number | Label | Claim | Status and remaining scope |
|---|---|---|---|
| 2.1 | prop:expansion | Expansion | **Proved** by population_integral and population_expansion for arbitrary opposite shifts. |
| 2.2 | thm:order | Local ordering at fixed exposure | **Proved** by local_order, local_order_alpha and linear_tie for the exact Gaussian updates. |
| 2.3 | prop:rank | Rank-two perturbation | **Proved** by actual_hessian, hess_zero, hess_shift, rank_two, swap_deriv and rank_four. |
| 3.1 | prop:reversal | Reversal on an open set | **Proved** by open_reversal and gaussian_reversal. |
| 3.2 | thm:growing | Growing horizons in a many-sample regime | **Proved** by growing_horizons. uniform_growing and sampling_order_epsilon prove the comparison and probability bound from finite tests. empirical_growing constructs the tests. growing_under_reference handles Gaussian integrability and the penalty. five_margins proves the estimates for the scalar candidates. reference_eventually verifies both update maps. |
| 4.1 | thm:basins | Opposite limits at matched exposure | **Proved** by matched_linear and matched_wide. The original MatchedClaim follows by matched. |
| 4.2 | thm:duration | Duration boundary with a bounded transition band | **Proved** by duration_wide. The original DurationClaim follows by duration. |
| 5.1 | thm:logistic | Logistic basin selection and duration | **Conditional on LogisticTable.** LogisticTable.basins supplies both conclusions needed below. AxisBounds.iterate and LogisticAxes.cycle verify the axial argument given the enclosures. LogisticAxes.limits connects these to the full gradient. relative_step gives the off-axis local estimate. logistic_exit_band proves the losing-coordinate estimates. logistic_duration, logistic_matched and logistic_ceil prove the conclusions under BasinData. logistic_reduction supplies BasinData from the remaining scalar inequalities. |
| 5.2 | prop:logistic | Axial and transverse bounds | **Conditional on LogisticTable.** shiftedAxis_deriv and semanticAxis_deriv prove the integral formulas. LogisticChecks.roots reduces all three root claims to signed endpoints and slope checks. transverse_integral gives the full expectation. pos_spectrum and sem_spectrum give the four scalar integrals. ShortcutEnvelope verifies all real tails. mesh_analytic proves removability on each panel. mesh_lower and mesh_upper bound the horizontal errors. mesh_panel proves the one-cell estimate. MeshControl.quadrature proves the full one-dimensional estimate. MeshSlices.total proves the product error including tails. StripPair.edge_decay and the logit bounds establish the rectangle geometry. moment_slices covers all preliminary moments. shifted_error and semantic_error give all axial quadrature estimates. semantic_slices and residual_slices cover independent perturbations. transverse_mesh and semantic_mesh prove the remaining analytic bounds. MeshHull.Has.times verifies the signed products. mesh_sig_range verifies the endpoint sigmoid enclosures. lookup_node handles every grid sign and shift. meshDensity_sound and meshTeacher_sound establish the weighted grid data. batch_valid and TeacherBatchCert.join cover aggregation. RowCert.scaled connects the weighted integer sums to the integral bounds. axis_batch proves the student evaluator. AxisBatchCert.cell combines finite sums and analytic errors. AxisRange.checks assembles the axial table. AxisBox.Valid.tests checks the integrands. TestBatchCert.cell and TestRange.join assemble the transverse table. mesh_teacher_verified verifies the preliminary sums. verified_inputs supplies all MeshInputs. The left M endpoint is checked. Other student bounds are external. |
| 6.1 | thm:cone | Separation from the teacher--position plane | **Proved** by gaussian_cone and gaussian_stationary for α > 0, uniformly over scalar shifts in [−1,1]. Includes the explicit distance estimate. |
| 6.2 | thm:propstate | Fixed-time overlap limit | **Proved** by `fixed_time_joint` and `fixed_time_linear_joint`. See `gaussian_matrix_limit`, `training_transfer`, `exact_overlap_limit` and `linear_overlap_limit` for the main intermediate results. |
| 6.3 | thm:three | Matched exposure, opposite overlap rankings | `response_gap`, `opposite_rankings`, `fixed_time_right` and `fixed_ranking` cover algebraic ordering and small-scale persistence. `blockMoment_swap` and `moment_fresh` give the moment calculus. `test_first` gives the first return. `test_second` proves cancellation at the next return. The scalar formulas and gap are proved. Gaussian decoupling is proved. All three cubic moments are strictly positive analytically. **Proved** by `three_limits`, `gain_signs` and `three_rankings`. |
| 6.4 | thm:escape | Earlier empirical escape with position off | **Proved** by `population_escape` and `paper_separation` for every bounded deterministic transverse component. `central_verified` verifies the four inputs using `grid_shell_check` and `integer_verified`. |
| 7.1 | thm:phase | A sample criterion for eventual selection | `Departure.iter_lip` and `Departure.iter_error` prove the local iterate estimates. `Departure.limit` constructs the curve. `Departure.joint` proves off-axis convergence given a linear limit. `leading_strict` and `Leading.floor` establish the linear assertions. `Departure.cone` proves uniform basin transfer. `PhaseMap.selection` proves the duration law. **Proved** by `sample_selection` for bounded target deviations with arbitrary real row weights. |
| 7.2 | thm:two | Empirical duration and matched exposure | Scalar force, roots and axial convergence proved by `active_root_exists` and `ActiveRoot.converges`. `CentredFrame.side` proves the signed sample sum. `CentredFrame.iter_plane` proves the exact planar dynamics. `simplex_frame` proves the frame construction. `SimplexFrame.normal_deriv` gives the transverse block. `CentredFrame.signal_deriv` gives the signal block. `StablePair.ambient` and `ActiveRoot.near_stable` give uniform derivative bounds. `continue_at` and `Continues.compact_basin` supply the general perturbation argument. `SignedAxis.branch`, `SignedAxis.segment` and `StablePair.attracts_update` give persistent attracting points. `signed_secants` proves the exact matrix representation. `simplex_exit` and `OnPrefix.cost` give growth and cumulative error control. `SmallOn.upper_step` and `SmallOn.lower_step` give signed weights. `loss_lower`, `loss_upper` and `loss_forced` give the general finite comparison. `Compared.coordinates`, `Compared.positive_lower` and `Compared.signed_lower` prove the post-restoration estimates. `Compared.fast_exit_bound` and `Compared.slow_exit_bound` turn the clock into exit separation. `BranchBasin.positive` and `BranchBasin.signed` prove uniform capture from the clock. `ActiveRoot.suppressed_log` and `ActiveRoot.off_signed_upper` control the off block. `RateTriple.band` and `mainScale_linear` prove the switching-time algebra. `SignedBranches.duration_dimension` proves the planar duration law. `SignedBranches.strong_band` proves the ambient duration result and rankings. `StrongBand.open_band` proves parameter openness. `StrongBand.raw_open` proves positive-probability raw neighbourhoods for the whole band. `StrongSink.compact_rate` proves uniform geometric entry and rates. `SignedBranches.initial_on` proves uniform estimates after the first on block. `SignedBranches.signed_box` and `SimplexRates.reverse_exponents` prove the reverse clock test. `SignedBranches.matched_dimension` proves the planar matched schedules. `StrongBand.raw_schedules` proves simultaneous raw sample openness given the schedule tests. **Proved** by `SignedBranches.two`, with `SignedBranches.strong_band` and `StrongBand.raw_open` for the unconditional band. |
| 7.3 | thm:cancel | Separated reversals | `RateTriple.cancel_interval` proves the interval and imbalance exponent. `tuned_derivatives` and `SimplexRates.tuned_gap` verify the eigenvectors and cubic gap. `SimplexRates.tuned_track` and `TunedTrack.fast_projection` prove cubic tracking. `SignedBranches.tuned_capture` proves uniform semantic capture on the slow line. `SignedBranches.second_switch` proves the rounded second switch for any 0 < x < p/H. `SmallOn.flip_step`, `reaches.flip` and `BranchReady.flip` control reflection. `SignedBranches.first_switch` and `last_switch` give both endpoints. `SignedBranches.third_switch` proves the third switch throughout ξ < y < k₂. `FourLimits.raw` and `FourLimits.band_lower` verify openness and width. **Proved** by `SignedBranches.cancel_plane` and `CancelPlane.samples`. |
| 8.1 | thm:hp | Selection at fixed-radius exit | `MarginInputs.trace_law` proves the normalized trace bounds. `TraceLaw.root` and `TraceLaw.end_bound` control the interpolated score. `TraceLaw.root_band` and `score_dimension` give uniform distances for every p > 0. `gaussian_score_root` proves the full Gaussian score conclusion. `local_track` and `cubic_tracking` prove the local recurrence and conditional induction. `diagonal_trace` gives a mean-square comparison with the trace for bounded rotation-invariant operators. `safePower_law` gives the required rotational invariance for bounded powers. `window_probable` gives the uniform probability transfer. `window_start` controls the positional projection with uniform absolute error. `window_projections` proves both projections jointly, including the signed column. `gaussian_trace_growth` proves the all-time trace ratio lower bound. `gaussian_sign_limits` bounds the signed column and mean. `gaussian_mode_tests` proves mode orthogonality and cancellation on the transverse start. `FieldMoments.add` and `PowerFields.iter` transfer field estimates through linear combinations. `correction_fields`, `correction_projection` and `correction_perp` give the restored contributions from insertion estimates. `injection_bounds` supplies all three hypotheses on individual insertions. `gaussian_exit_inputs` supplies the joint event. `switchLinear_next` and `exitScale_step` cover the switch. `ExitInputs.linear_fields` and `linear_position` control the switched linear path. `ExitInputs.tracking` proves uniform nonlinear tracking. `score_compare` gives an explicit band. `horizon_event` and `envelope_passage` give the time budget and abstract stopping argument. `PassageShape.covers` and `ranking` control the passage geometry. `decay_window` and `decay_teacher` give both time cutoffs. `ExitInputs.orbit_shape` proves the geometric hypotheses from tracking and time cutoffs. `ExitInputs.select` proves deterministic first passage and all J subsequent rankings. `gaussian_selection` proves the full random-centre exit and ranking conclusions with margin 0.03. `ordered_comparison` proves the required interlacing tool. `clip_delete`, `clip_replace` and `clip_exact` settle the clipped trace comparison. `gaussian_log_trace` replaces the trace uniformly. `test_pair_change` controls one changed pair. `RegularMode.lip` proves the design comparison. `design_concentration` proves the restricted Gaussian tail. `median_tail` transfers to medians. `topStep_tail` proves the finite median bound. `gaussian_mode_rates` proves both replacements on the log scale. `expected_law` supplies the surrogate slopes. `score_error` bounds the time and score changes. `centre_error` and `Selected.move` give the root perturbation and ranking transfer. **Proved** by `gaussian_centres` and `gaussian_deterministic_selection` jointly with `gaussian_score_root` and `gaussian_selection`. The subsequent empirical comparison follows from `gaussian_before_switch`. `logistic_radius_band` gives the population first-passage estimates. `logistic_clock_lower` and `population_after_switch` give the comparison under BasinData. |
| 8.2 | prop:hpgap | Spectral margins | **Proved** by `gaussian_margins` using `spectral_moments`. `Compression.upper`, `lower`, `overlap`, `interlace` and `spectral_witness` give deterministic estimates. `MarginInputs.off_mode` and `on_mode` give strengthened numerical margins. `gaussian_opposite` proves both opposite-overlap conclusions on the spectral event. `teacher_margin_tests` handles the teacher axis given the Section 6 enclosures. `gaussian_position_tests` handles the position axis given rawU 2 + rawG 2 ≤ .0178. `ShortcutEdgeCells` defines the integer recurrence. `edge_moment_upper` verifies the upward-rounded Newton and cost operations. `edge_field_upper` covers field rounding. `edge_density_bound` verifies density rounding. `edge_node_bound` gives pointwise upper bounds. `edge_cover` and `edge_patch_bound` give the complete cover. `edge_integral_sum` bounds the two square integrals. `edge_moments_of_sums` gives both estimates from the explicit row certificate. `gaussian_bulk_lower` gives the lower bound. `joint_margins_of_tests` combines these estimates. `paired_slepian` supplies the Gaussian comparison. `bulk_split` covers the auxiliary cost of each block. `bulk_comparison` handles all sparse masks jointly. `split_mean` gives the auxiliary expectation. `primary_law` and `aux_fields_law` identify the laws. `aux_bad_limit` proves the auxiliary limit. `gaussian_bulk_transfer` handles the exact Gaussian design. `gaussian_robust_bulk` proves the 1.05241 upper bound with Gram weights. `gaussian_modes_of_edge` supplies oriented eigenvectors. `gate_split` and `sign_bounds` cover the rank-two identity. `sign_average` verifies the sign estimate. `edge_shell_check` verifies the remaining sums. |
| 8.3 | prop:hpfields | Fields along the linear paths | `DeletedPath.all_times` and `DeletedPath.mode` prove deterministic control from short deleted paths. `delete_cost_bound` gives the logarithmic tail. `SubsetTail.all_moments` proves the summation step. `subset_family` proves the entropy bound. `deleted_prefix_probability` supplies Gaussian row estimates. `shifted_read_prefix` covers shifts of norm at most one. `insertion_bound` and `sign_removed` control exact sample deletions. `sample_deleted_path` gives the power comparison for all observation shifts. `query_power_fields` assembles all moments for one seed. `gaussian_path_fields` proves the full joint all-time field statement. `local_update`, `effective_bound` and `adjusted_change` give the nonlinear identity and coefficient bounds. `near_mode_upper` controls perturbations from a residual. `changed_upper` and `changed_lower` settle the modified bulk. `changed_column` proves the square-root residual estimate. **Proved** by `gaussian_uniform_fields` with an explicit square-root modulus. |
| 9.1 | thm:rough | Expansion inside every sufficiently large ball | `grad_line`, `curve_large` and `pair_curve_bound` control pair derivatives. `dominant_pair`, `adverse_slope` and `segment_gain` give the deterministic expansion test. `segment_cost` controls the other pairs under fixed cross-field bounds. `PairLift.expand` gives explicit finite-sample separation. `RoughDesign.lifts` constructs the right inverses and proves the frame inequality. `RoughDesign.expand` completes the deterministic argument. `gaussian_row_checks` controls the raw array. `CleanArray.rough` covers all bounded shifts. **Proved** by `gaussian_expansion`, `RoughBalls.small` and `gaussian_no_modulus`. |
| 9.2 | prop:tube | Path to a contracting ball | **Proved** by path_error, path_capture and late_restoration, with orthogonal_ranking for the overlap test. |
| 9.3 | prop:capture | Computer-assisted capture | **Conditional on PassageTable.** BallTrace.Hit.sound and BallTrace.Finish.sound verify the passage and terminal rules. SingleWitness.sound and TailWitness.sound assemble finite and arbitrarily late switches. passageDesign fixes the four arrays and passage_rounding verifies the initial enclosure. CaptureChecks.table proves the full CaptureClaim conditionally. tube_variation supplies the two scalar derivative bounds. tube_row_gap checks the field estimate. TubeDesign.passage_step supplies the local derivative bound. StableRank.uniform checks uniform persistence of a ranked tail. CaptureChecks.open_positive handles the open-neighbourhood and positive Gaussian probability claims. passageWord makes input lookup reducible in the kernel. token_int_eq proves the conversion to fixed-point arithmetic. PassageBounds.design reduces the row bounds to integer tests. pack_table_entry checks the packed arithmetic for matrix products. passage_bounds verifies all input words and row norms. cache_test checks the packed-row hints. CacheBatch.gram reduces each Gram row bound to integer arithmetic. cache_verified checks all packed rows. GramChecks.stack proves the unshifted operator bound from row sums. GramChecks.tube gives the shifted estimate. tube_factor_derivative proves the factorisation rule. TubeDesign.block_error controls the block approximation. gram_verified proves every Gram row test. passage_design_bound and PassageStep.sound discharge all design and local curvature bounds. PassageTable.checks assembles all nine single and four tail witnesses from the external centre tests. |
| 10.1 | thm:generic | Generic fixed points and capture | **Proved** by gaussian_generic_gate and paper_generic_gate for n > 3d+4. GateConclusions covers both gates, all finite prefixes and the prescribed-start score. |
| 10.2 | thm:delay | Delayed entry | **Proved**. Conditional accumulation proved by FreshSteps.accumulate. AllFresh.outside proves the two-gate test. AllFresh.budget gives exclusion at cumulative squared radius ≤ B log d. window_sum proves both lengths under early passage. gaussian_early_passage gives the uniform 20 p log d bound. gaussian_delay_reduction assembles both windows. score_slab and score_subset_union prove the abstract small-ball and union estimates. vector_slab lifts the scalar partition to scaled isometries. logistic_slab proves the exponential estimate for both logistic scores under scaled isometry and retention. SparseLower.pullback proves the difference-row reduction and projected_noise bounds the conditional norm. coefficient_dichotomy removes the lower field cutoff. separated_net provides the covering of separated directions. NearResponsive.many transfers the derivative estimate to all separated directions. teacher_exceptions and teacher_fraction prove the teacher counts. small_responds and saturated_responds check the scalar cases. gaussian_responsive proves the complete responsive-row event for every real radius ≥ 1. adaptive_bound proves the Gaussian history induction for QueryRun. split_bound and tangent_norm justify slicing on a retained subset. exposed_slab proves the fixed-subset estimate. score_union handles the data-dependent choice of rows. diff_restrict identifies the sparse transpose. channel_update and logisticRun identify the true trajectory with QueryRun. projected_update proves the conditional projection identity. innovation_risk controls the row query. fixed_risk combines both queries. trial_risk integrates the adaptive history. trial_measurable handles the varying span. sample_trial_risk transfers the estimate to training samples. path_failure controls all gate strings. gaussian_uniform, UniformFresh.accumulate and gaussian_delayed_entry finish both assertions, without the radius cutoff. |
| 10.3 | prop:forbidden | Field exclusion | `lift_adjoint` and `readMap_shift` give the deterministic right-inverse and perturbation steps. `sparse_test` proves the pointwise Gaussian bound. `sparse_union` gives the finite uniform lower tail. `gaussian_sparse` and `SparseDesign.isolate` give simultaneous right inverses. `SparseDesign.block_control` bounds every directional block test. `SparseDesign.block_norm_le` proves the operator bound. `gaussian_exclusion` proves the block and strip statements. `gaussian_traps` covers every trap and bounds displacement as needed for 10.2. `bump_strip` and `bump_pos` give the positive limiting test. `gaussian_matrix_bump` proves positive empirical mass on the matrix path. `occupancy_separates` quantifies separation. `fixed_distance` gives positive separation for the exact iterate. **Proved** by `fixed_derivative_neighbourhood`, `fixed_divergence` and `fixed_trap_distance` together with `gaussian_exclusion` and `gaussian_traps`. |
| 10.4 | thm:increments | Accumulated changes | **Proved** by gaussian_accumulated for α > 3. Includes all costs dominating clippedChange, both gates, every orbit and the almost-everywhere implication after every finite prefix. The following example is proved in gaussian_bad_start, including a bound on the full clipped first cost. |
| A.1 | prop:cert | Parameter certificate | **Proved** by `strict_verified`, `paper_ridge` and `paper_parameters`. |
| C.1 | prop:exposure | Conditional Gaussian exposure | **Proved** by adaptive_exposure and conditional_exposure, with SimCorrect.axis for initialization and ExposureChart.reveal, ExposureChart.skip and ExposureChart.draw for the exact coordinate transition. |
| D.1 | thm:ident | Typical exact recovery | **Proved** by typical_recovery, unique_orientation and the decoding results below. |

## Cubic basin lemmas

[ShortcutBasin](../FrozenCGMT/Attention/ShortcutBasin.lean) proves 13 results under FrozenCGMT.Attention.Shortcut.

- geometric, attracts.local_reaches, shift_reaches and attracts.open_basin propagate contraction towards a point and allow a finite prefix.
- diagonal_attracts, pos_attracts, sem_attracts and off_attracts control the exact polynomial maps by continuous row sums. The hypotheses allow negative transverse eigenvalues.
- axis_below and axial_lift prove monotone convergence on the positive half-axis up to the root.
- common_basin, semantic_near and positional_near give neighbourhoods of axial points, with every off prefix allowed in the semantic case. The paragraph after Theorem 4.1 records the wider parameter ranges.

## Theorem 4.2

[ShortcutEscape](../FrozenCGMT/Attention/ShortcutEscape.lean) proves duration_wide for 0 < e < b < a ≤ 1/2, a < 8b and b < 8a/31. There is no hypothesis on N/M. The result quantifies one band width before the small-scale neighbourhood and all natural switch counts. It uses the exact polynomial maps and convergence of their iterates.

The proof uses mass equal to the sum of positive coordinates. track_path charges the log errors to increments in mass. first_escape gives a finite stopping time, compare_clocks eliminates time from the log inequalities and exit_band bounds the losing coordinate. basin_sizes converts the two compact axial segments to uniform neighbourhoods. restore_after and restore_any account for both possible orders of passage and restoration.

## Theorem 4.1

[ShortcutMatched](../FrozenCGMT/Attention/ShortcutMatched.lean) proves opposite limits for all integer lengths with K ≥ κ* log(1/ε) + D and J ≥ (2/P + 1) log(1/ε) + LK. The return condition is (31/16) N (M + N) < 1, equivalent to a(N/M)(1 + N/M) < 1. No ordering of the two roots is necessary.

- axial_above and axial_cycle handle both orders of the roots.
- uniform_entry, orbit_tube and reverse_budget give a common entry time on a compact segment and a sufficient number of contraction steps before the perturbation.
- log_scale, on_exit and reverse_linear control the time spent reaching the segment.
- critical_range, matched_linear, matched_wide and matched prove the threshold comparison, the general statement, its ceiling schedule consequence and the original theorem.

## Proposition 9.2

[ShortcutTube](../FrozenCGMT/Attention/ShortcutTube.lean) proves the derivative and path estimates in real normed spaces, assuming completeness for terminal capture. StepTest.lip and StepTest.advance use the convex mean value inequality. StepTest.invariant permits equality in the displacement bound. StepTest.capture proves uniqueness and convergence for every point in the closed ball. path_error and path_capture handle finite, time-dependent maps. late_restoration uses only invariance of the off ball and includes zero additional steps. ranking and orthogonal_ranking give the Hilbert space criteria. This theorem does not check the binary64 witnesses of Proposition 9.3.

## Proposition 2.3

[ShortcutHessian](../FrozenCGMT/Attention/ShortcutHessian.lean) uses the actual shift vector (zero or u) and ridge coefficient ρ = λ/α. This local ρ is the penalty coefficient, distinct from the linear multiplier used elsewhere. diagonal_softmax and output_loss reduce the output error to the loss in Example. empirical_gradient and actual_hessian connect the calculation to Mathlib’s gradient and Fréchet derivative. comm_image exhibits the four spanning vectors. The proof allows arbitrary fixed deviations and weights in a real Hilbert space.

## Proposition 3.1

[ShortcutReversal](../FrozenCGMT/Attention/ShortcutReversal.lean) proves the strict comparison for all sufficiently small positive scales on a nonempty open set of samples. The scale threshold can depend on the sample. gaussian_reversal uses independent coordinate normals of variance 1/4. The only count restriction besides nonemptiness is through the penalty bound λ/α ≤ 1/2.

## Theorem D.1

[ShortcutIdent](../FrozenCGMT/Attention/ShortcutIdent.lean) proves observe_target and decode_target directly from noiseless outputs, fits_iff for separated fields, and underdetermined for every design with 2n < d. unique_orientation and square_count count one representative per sign class under bijectivity. identifiable uses injectivity and exclusion of mixed signed columns. constraint_teacher and estimation use an arbitrary nonzero null vector and any one pair for scale recovery when the true constraint kernel is the teacher line.

[ShortcutGeneric](../FrozenCGMT/Attention/ShortcutGeneric.lean) proves generic_injective by the determinant of a fixed left inverse composed with the random map. It applies to quadratic entries along lines through the witness. ae_separated, ae_design_injective and ae_square_count allow arbitrary surjective linear images of independent Gaussian coordinates.

[ShortcutRecovery](../FrozenCGMT/Attention/ShortcutRecovery.lean) proves ae_identifiable and ae_estimation under the same surjectivity hypothesis. typical_recovery collects the results for independent variance-1/4 coordinates reshaped by any bijection. The estimator is specified by its linear constraints and scaling rule. Every nonzero solution works.

## Theorem 2.2

[ShortcutOrder](../FrozenCGMT/Attention/ShortcutOrder.lean) tracks the linear position and teacher terms, squared residual and cubic teacher term. fixed_order proves strict absolute comparison uniformly over lists of length T. bounds_propagate and initial_jet justify its application to a scaled start and pointwise local remainders. The criterion permits negative multipliers when the signed gap stays positive.

## Proposition 2.1

[ShortcutTaylor](../FrozenCGMT/Attention/ShortcutTaylor.lean) proves the exact row decomposition and global bounds J/4 and J/2 times the sixth and fifth powers of the norm for the expected remainder and its Fréchet derivative. J is the third moment of the product of the two vector norms. mean_deriv differentiates the integral by local domination.

[ShortcutMoments](../FrozenCGMT/Attention/ShortcutMoments.lean) proves tau_lower and beta_lower for independent draws from a common symmetric real law, with a finite second moment for beta_lower. teacher_moments specialises to variance 1/4 Gaussian coordinates. gaussian_order_from_bounds uses both inequalities in the uniform comparison.

[ShortcutGaussian](../FrozenCGMT/Attention/ShortcutGaussian.lean) proves field_fourth by differentiating the shifted Gaussian moment generating function. field_weighted integrates the residual fields, then averages the two simultaneous teacher signs. field_split derives the independent scalar laws from the covariance of the vector Gaussian, allowing zero residual variance.

[ShortcutExpansion](../FrozenCGMT/Attention/ShortcutExpansion.lean) models the two independent tokens as standard Gaussian vectors scaled by one half. population_weighted and population_fourth compute the exact coefficients. token_moment proves the required integrability and population_integral relates the sum of row averages to a single joint expectation. population_expansion gives global bounds with the same explicit constant as Proposition 2.1.

[ShortcutLocal](../FrozenCGMT/Attention/ShortcutLocal.lean) differentiates the expansion, projects the update and proves population_bounds. local_order permits any penalty in [0, 27/800), and local_order_alpha uses α > 8/27 with λ = 0.01. linear_tie gives the schedule-independent leading teacher coefficient for any real penalty. These are sufficient conditions.

## Theorem 3.2

[ShortcutGrowing](../FrozenCGMT/Attention/ShortcutGrowing.lean) proves track_gain, tracks_list, growing_order and uniform_growing. Only the scalar teacher cubic correction is propagated. A common margin between the reference linear norm and the radius growth factor absorbs the sampling error without a horizon factor. The threshold is uniform over sample maps satisfying LocalControl and the bounds on the starting projections and swap gain.

[ShortcutSampling](../FrozenCGMT/Attention/ShortcutSampling.lean) proves average_variance and average_tail for independent draws on an arbitrary probability space. sampling_order_epsilon gives failure probability at most the sum of test variances times ε^0.004 for n ≥ ε^−5. It requires that closeness of the finite sample averages implies LocalControl for the empirical maps.

[ShortcutEmpirical](../FrozenCGMT/Attention/ShortcutEmpirical.lean) proves empirical_step_error for the exact gradient and Gram weight. The tests are basis coordinates of the pair Hessian contribution, the trilinear cubic term and the error envelope for each gate. empirical_growing constructs the probability bound under square integrability and the reference identities and margins in Growing.

[ShortcutIntegrability](../FrozenCGMT/Attention/ShortcutIntegrability.lean) proves gaussian_coefficients for every finite exponent. growing_under_reference gives the failure bound for the exact Gram-weighted Gaussian update at penalty 0.01/(n/d). Its deterministic assumption referenceReady is discharged below. The arguments construct the commuting linear maps of the expected data, prove the position and oriented teacher projection laws and the common norm margins, and verify a strictly positive cubic swap coefficient uniformly over the penalty interval [0,0.01]. The reference is defined by integrals of the Hessian, cubic tensor and envelope, independent of the sample.

[ShortcutReference](../FrozenCGMT/Attention/ShortcutReference.lean) proves the scalar moment upper bounds, diagonal operator estimates, cubic commutator identity and uniform gain for errors at most 0.0001. reference_reduction proves referenceReady from referenceCoefficients.

[ShortcutTilt](../FrozenCGMT/Attention/ShortcutTilt.lean) proves weighted_projection in Theorem 3.2 for arbitrary integrable responses whose products with the two squared differences are integrable. third_law gives the joint Gaussian factorisation for an omitted axis. gram_sum and orthogonal_contribution give the exact correction gramCorrection F / d. The limit is independent of the axes.

[ShortcutResponse](../FrozenCGMT/Attention/ShortcutResponse.lean) proves tiltQ and tiltU by coordinate reflections and polynomial identities. The mixed fourth moment is 7/2. five_limits and five_margins give the required estimates for tiltA, tiltB, tiltC, tiltD and tiltJ.

[ShortcutPotentials](../FrozenCGMT/Attention/ShortcutPotentials.lean) proves the exact scalar expectations potQ_mean and potU_mean, including collinear directions. polarizeQ and polarizeU recover both updates before integration. reference_linear_form and reference_cubic_form complete the hypotheses of reference_reduction. growing_horizons has a single dimension threshold over all finite-dimensional real inner product spaces in the given universe, with the sample drawn once for the whole trajectory.

## Section 5

[ShortcutAxial](../FrozenCGMT/Attention/ShortcutAxial.lean) defines the exact logistic integrals, proves their derivatives by domination and identifies the three gains at zero. LogisticChecks lists the scalar inequalities required from quadrature. AxialChecks.solve uses these to locate a unique root for each penalty. AxisBounds.iterate proves a geometric rate with no overshoot. LogisticAxes.cycle gives both transfers between the positional roots. The interval inputs are explicit hypotheses, with no trust placed in the external executable.

[ShortcutSymmetry](../FrozenCGMT/Attention/ShortcutSymmetry.lean) proves popStep_rotate, popStep_mem, popStep_flip and popStep_zero_coordinate for the actual population gradient. The row identity position_row separates the constant teacher variance. popStep_position and popStep_semantic give the vector updates on both axes without numerical hypotheses. LogisticAxes.limits lifts the convergence conclusions, conditional on the scalar checks. The contraction of transverse perturbations is a separate obligation.

[ShortcutCurvature](../FrozenCGMT/Attention/ShortcutCurvature.lean) proves logisticMap_deriv by two dominated differentiations. popJac_origin identifies the derivative by uniqueness from the cubic error estimate. popJac_diff and logistic_deviation control its variation and the error over a segment. relative_step is the simultaneous multiplicative error estimate for position, teacher and residual length, valid also for zero coordinates. logistic_lipschitz supplies a uniform Lipschitz constant on each bounded ball.

[ShortcutLogTrack](../FrozenCGMT/Attention/ShortcutLogTrack.lean) proves logistic_increment, logistic_track, logistic_first_exit and logistic_exit_band. The stopped quantity is the sum of the two projections and residual norm. The error bound telescopes against its square, also for an initially vanishing residual. The exit comparison uses only GainOrder and the explicit ExitScale supplied by GainOrder.scale. The metric-space lemmas in ShortcutBasin, ShortcutEscape and ShortcutMatched now apply beyond the plane, with reverse_budget_of_tube taking a direct bound on orbit errors.

[ShortcutSelection](../FrozenCGMT/Attention/ShortcutSelection.lean) combines the exact axial limits and stopping estimates with local contractions. logistic_duration is simultaneous over all suppression lengths. logistic_reverse gives a sufficient on budget of R/P + T + LK for every sufficiently large integer K. logistic_matched and logistic_ceil allow suppression just beyond the critical band, below the earlier 1/H restriction. BasinData requires the two on attractions, off semantic attraction, scalar solutions and gain ordering.

[ShortcutContraction](../FrozenCGMT/Attention/ShortcutContraction.lean) proves transverse_eigen by differentiating equivariance, axial_eigen by differentiating the restricted map, and diagonal_attraction from the two multipliers and a uniform bound in the residual space. LogisticChecks.gains uses only the axial checks and elementary moment bounds. logistic_reduction now needs LogisticChecks and Transverse at bracketed roots. transverse_integral expresses every tested multiplier as a Gaussian expectation. The numerical inequalities have yet to be proved. Proposition 5.2 also requires positivity of the transverse eigenvalues, whereas absolute values below one suffice for the basin theorem.

[ShortcutTransverse](../FrozenCGMT/Attention/ShortcutTransverse.lean) proves the Gaussian reductions used by the transverse tests. The positional teacher direction uses the three weighted moments targetXX, targetXY and targetYY. The positional residual direction integrates out a third independent field pair. The semantic calculation handles both shifts in a single formula. pos_spectrum and sem_spectrum include every transverse eigenvector, including mixed directions. TransverseNumerics.bounds gives the common interval [0.84897, 0.99910] from the four scalar enclosures. logistic_of_integrals reduces the conclusions of 5.2 and the inputs to 5.1 to LogisticChecks and TransverseNumerics. Both numerical propositions still require proofs.

[ShortcutTail](../FrozenCGMT/Attention/ShortcutTail.lean) proves pair_density and tail_compare using a change of variance. teacher_truncation bounds both errors outside the radius-four square by 10⁻¹¹ using variance four. logistic_truncation proves the radius-five square error below 10⁻¹¹ for integrable inputs with the stated exterior bound using variance two. quartic_tail allows more precise estimates for explicit polynomial majorants.

[ShortcutCertificate](../FrozenCGMT/Attention/ShortcutCertificate.lean) proves moments_of_quadrature, reducing MomentBox to two finite-box error bounds and two midpoint checks. ridge_range and basin_ridge_range give the necessary and sufficient inequalities for the coefficient hypotheses in 4.2 and 4.1 respectively. parameter_box verifies the stronger margins for the entire closed ratio interval [2,4]. The equivalences concern the hypotheses, not the necessity of those hypotheses for selection.

[ShortcutEnvelope](../FrozenCGMT/Attention/ShortcutEnvelope.lean) proves shifted_envelopes and semantic_envelopes for every real q. moment_envelopes covers all preliminary teacher moments. semantic_test_envelope, residual_envelope and position_envelope cover the transverse tests for |q| ≤ 1, including the dependence between the target and teacher increments. RealEnvelope.tail and RealEnvelope.scaled_tail bound the truncation errors before and after the external factors. The analytic strip and finite arithmetic arguments still require verification.

[ShortcutEscapeRates](../FrozenCGMT/Attention/ShortcutEscapeRates.lean) proves the lower bound 1.05379 for the limiting Rayleigh test from the moment enclosures by using the same second moment twice. escape_clocks proves the bounds on H, H − U, P − U, 1/H and the critical duration coefficient for all ratios in [2,4]. fast_exit combines symmetry and the cubic remainder with persistent_growth_rate at rate 1.0536. fast_clock and exit_budget verify the 19.2 coefficient.

[ShortcutProjectedExit](../FrozenCGMT/Attention/ShortcutProjectedExit.lean) proves observed_exit from a scalar observation controlled by the norm and expanding up to the one-step defect. projection_step specialises this to a contractive linear projection. escape_scale and projected_exit give a common dimension cutoff for exit at b/√d by the ceiling of 19.2(p − 1/2)log d. An initial projected norm of at least a d⁻ᵖ, an initial norm at most K d⁻ᵖ, a symmetric linearisation expanding by at least 1.05375 on the projected component, and the pre-exit cubic defect estimate are required. The high-probability inputs and population exit asymptotics remain open.

[ShortcutSpectral](../FrozenCGMT/Attention/ShortcutSpectral.lean) constructs highPart by eigenbasis coordinates. spectral_intertwine handles rotations without requiring simple eigenvalues. high_norm, high_expansion, high_pair and high_idempotent give the projection properties. high_rayleigh uses K − s for the fast mass. rayleigh_observation gives a quantitative bound from a test vector near the span of v and Mv. initial_observation allows one-sided control of the residual overlap.

[ShortcutMeasurable](../FrozenCGMT/Attention/ShortcutMeasurable.lean) proves measurable_high via polynomial approximation of continuous ramps on expanding intervals. The cutoff includes the threshold even for a law with atoms. Measurability of M applied to each fixed vector suffices. The input vector may also depend measurably on the same sample.

[ShortcutRotation](../FrozenCGMT/Attention/ShortcutRotation.lean) proves the quarter bound for the transverse mass of a projected unit vector. rotation_average and high_overlap give the dimension-dependent second moment. initial_failure controls the joint event of sufficient teacher mass and insufficient initial mass. Its hypotheses include pointwise measurability and a measure-preserving implementation of rotations fixing v.

[ShortcutOffOperator](../FrozenCGMT/Attention/ShortcutOffOperator.lean) identifies the derivative of update at zero and proves symmetry, measurability and rotational invariance for the sample law. gaussian_overlap and gaussian_initial_failure include the exact Gram factor and require no independence between the projector and the reused data.

[ShortcutDesign](../FrozenCGMT/Attention/ShortcutDesign.lean) uses the squared field energy of both tokens and their difference. design_remainder gives K n B² times the cubed norm when K bounds the absolute sample weights. off_remainder uses the design bound again to control each exact Gram weight and obtains A²B³ d times the cubed norm whenever n ≤ A d.

[ShortcutEscapeEvent](../FrozenCGMT/Attention/ShortcutEscapeEvent.lean) proves RayleighTest.mass, design_exit, late_exit_probability and gaussian_escape_of_tests. The finite bound uses the sum of the test failure probability and the explicit rotation bound. The asymptotic implication allows any sequence of penalties, ambient spaces of dimension d and sample sizes eventually bounded above by A d. It still requires the probability of failedTest to tend to zero. No random-matrix limit is assumed as an axiom.

[ShortcutUniformOff](../FrozenCGMT/Attention/ShortcutUniformOff.lean) proves the global bound 3‖w‖³/4 for the population off update relative to its linearisation. Polarisation reduces a mixed logit to three pure fourth moments, avoiding the dimension-dependent curvature bound. off_comparison gives the teacher and full-norm estimates.

[ShortcutTeacherGap](../FrozenCGMT/Attention/ShortcutTeacherGap.lean) proves the centred Gaussian moment recurrence and E[ℓ⁴] = 51/64, a global sigmoid lower estimate after multiplication by the logit, and β ≥ 2029/51200. off_gain_gap gives a gap larger than .01025 and teacher gain above 1.02962 whenever twice the penalty is at most .01. This requires no numerical certificate.

[ShortcutOffTrack](../FrozenCGMT/Attention/ShortcutOffTrack.lean) proves a stopped comparison using the teacher fraction and a telescoping multiple of its squared amplitude. scaled_population_exit gives explicit finite-dimensional bounds. population_escape gives a common cutoff, an O(1) time error and an O(1/d) teacher log error for every fixed radius coefficient b > 0, twice the penalty in [0,.01], and bounded initial directions with fixed positive teacher component. No population quadrature or Gaussian design limit is used.

[ShortcutGaussianRows](../FrozenCGMT/Attention/ShortcutGaussianRows.lean) constructs the training row law by decoding independent Gaussian entries in an arbitrary orthonormal basis. design_failure_le transfers a finite matrix tail to both token arrays. design_probability proves that the design fails with probability tending to zero whenever α B > 3(√α + 1)²/2. design_constant permits B = 4.4 for all limiting ratios at least two.

[ShortcutLinearNorm](../FrozenCGMT/Attention/ShortcutLinearNorm.lean) proves the operator bound |1−2ρ| + A B²/2 on the same design event. test_polynomial_identity and test_of_score use a vector (s−C)v + Mv with deterministic coefficients. test_polynomial_limit gives the margin from just three moments in the teacher direction. This avoids estimating a normalised random residual.

[ShortcutThreeTests](../FrozenCGMT/Attention/ShortcutThreeTests.lean) defines ThreeLimits for the exact Gaussian reused design. ThreeLimits.tests implies vanishing test failure, ThreeLimits.escape gives the deadline for every sufficiently small fixed radius coefficient, and ThreeLimits.empirical uses the paper's moment boxes to verify the strict margin. These implications do not require rates of convergence.

[ShortcutSeparation](../FrozenCGMT/Attention/ShortcutSeparation.lean) proves deadline_gaps, population_gaps and ThreeLimits.separation. The joint event includes minimal crossing indices for both trajectories and lower bounds 6.77(p−1/2) log d and 1.29p log d on the respective time differences. The proof keeps the O(1) time error and integer rounding until the final comparison.

[ShortcutGramControl](../FrozenCGMT/Attention/ShortcutGramControl.lean) proves gram_change for two arbitrary row weight arrays with sup error ε on the same design. The linearisation changes by at most ε B/2 in operator norm. testMoments_change bounds the resulting moment errors by three times the squared common norm bound times the operator error. half_moments specialises this to exact versus constant weights.

[ShortcutGramTail](../FrozenCGMT/Attention/ShortcutGramTail.lean) proves the one-row chi-square tail and the finite bound 2n exp(−dη²/16) for maximum deviation above η/2, 0 < η ≤ 1. gram_probability gives uniform convergence for n = O(d). HalfLimits.exact_weights transfers all three constant-weight limits. The two existing lemmas chisq_two_sided_tail and measurePreserving_diffMap in Model.lean are now public and audited.

[ShortcutFirstMoment](../FrozenCGMT/Attention/ShortcutFirstMoment.lean) proves paired_moments, the exact scalar identity half_first, the bound first_tail and convergence first_limit. The residual uses only the teacher direction. recovered_moments and half_of_contractions show that its squared norm and quadratic form suffice for the two remaining constant-weight moments.

[ShortcutResidual](../FrozenCGMT/Attention/ShortcutResidual.lean) proves the block pairing and the two exact residual identities, including the projection away from the teacher. injectDesign_law and split_probability realise the joint law on an independent pair of teacher fields and Gaussian arrays, without conditioning on a null event. The remaining concentration step concerns residualStats under splitLaw.

[ShortcutResidualLaw](../FrozenCGMT/Attention/ShortcutResidualLaw.lean) proves residualSum_law by characteristic functions for every deterministic teacher array. residual_norm_probability gives the exact law of the squared residual, including degenerate arrays. It is the average of blockEnergy divided by 4n times the squared norm of an independent projected standard Gaussian.

[ShortcutResidualNorm](../FrozenCGMT/Attention/ShortcutResidualNorm.lean) proves the projected Gaussian radius and block-energy concentration bounds and residual_norm_limit for every positive limiting ratio. half_of_quadratic assembles the three moment limits given the second contraction under splitLaw. The integral energyMean is the paper's I₂.

[ShortcutRegression](../FrozenCGMT/Attention/ShortcutRegression.lean) represents arbitrary continuous linear tests of the training array and evaluates their joint characteristic function. refresh_law preserves the entire paired array law for any deterministic row direction of unit mass. residual_refresh identifies the residual after replacing the normalised direction given by D(z)z, when its total energy is positive. The complementary case must be handled when passing to probability limits.

[ShortcutReturn](../FrozenCGMT/Attention/ShortcutReturn.lean) proves noise_correction and refreshed_read for the reused rows. return_stats and scalar_return_identity express the quadratic contraction through the projected radius and five averages. scalar_return_target evaluates the expression at the candidate limits. The formula requires positive total energy and nonzero projected noise.

[ShortcutReturnMeans](../FrozenCGMT/Attention/ShortcutReturnMeans.lean) establishes finite moments, the mean vector (I₂, 0, τ/4, 0, I₃), measurability of the joint box and returnBox_limit for any diverging sample count.

[ShortcutRefreshLaw](../FrozenCGMT/Attention/ShortcutRefreshLaw.lean) proves safeRows_law, freshFields_law, mixedRows_law, refresh_vector_law and refreshed_probability. It retains the original rows at zero energy and uses the teacher axis at zero radius. Both choices preserve the required marginal laws. contraction_transfer uses a union bound without assuming independence between the two errors.

[ShortcutQuadratic](../FrozenCGMT/Attention/ShortcutQuadratic.lean) proves return_neighbourhood, returnBox_bounds, quadratic_limit, half_gaussian_limits, exact_gaussian_limits and gaussian_separation. The first two probability limits hold for positive limiting ratio, positive I₂, diverging sample size and converging scalar decay. The exact-weight result uses the paper's ratios and penalties. The explicit scalar inputs to gaussian_separation are the only outstanding obligations for 6.4. There are no conditional concentration assumptions.

[ShortcutBlockBounds](../FrozenCGMT/Attention/ShortcutBlockBounds.lean) proves I₂ ≥ 2β² > 0 by completing the square and using the analytic teacher bound. teacher_three_limits and teacher_constant_limits have no numerical inputs. block_norm_bound and block_form_bound give both block truncation errors below 10⁻¹¹ on the same box as the first two teacher moments.

[ShortcutTeacherStrip](../FrozenCGMT/Attention/ShortcutTeacherStrip.lean) verifies agreement with the real formulas and holomorphy on each coordinate disc. TeacherStrip.extension_bound gives the common bound 10, and TeacherIndex.cauchy controls every order by 10 k! 8ᵏ. The finite numerical summation is a separate obligation.

[ShortcutPanel](../FrozenCGMT/Attention/ShortcutPanel.lean) proves the geometric remainder at arbitrary order, boole_exact, boole_distance, boole_error and TeacherIndex.panel_bound. The last result uses 11·8⁶ times the sixth power of the distance to the centre for spacing at most 1/384.

[ShortcutComposite](../FrozenCGMT/Attention/ShortcutComposite.lean) proves the telescoping composite bound for arbitrary admissible step size and both orders of integration. On the 768-panel grid, teacher_rule_error bounds the exact-real tensor error by 2.3·10⁻⁶. teacher_rule_total includes the tails and gives a strict 2.31·10⁻⁶ bound for all four observables. This excludes arithmetic rounding and does not assert the values of the finite sums.

[ShortcutLattice](../FrozenCGMT/Attention/ShortcutLattice.lean) proves the degree-seven base approximation, both levels of integer powers and all quotient and remainder products through exponent 2·1536². grid_target_error and grid_pi_error cover signed logits and the rational approximation used by code/p7_certificate.py. The integrand error, summation and exact certificate values are separate obligations.

[ShortcutNode](../FrozenCGMT/Attention/ShortcutNode.lean) bounds all density and matrix product errors at once. node_accuracy proves absolute error at most 10⁻¹⁸ for every integer pair with both coordinates in [−1536,1536].

[ShortcutDiscrete](../FrozenCGMT/Attention/ShortcutDiscrete.lean) reindexes the two panel sums on the integer lattice. rounded_error controls the total rounding contribution by 64·10⁻¹⁸ and rounded_total includes truncation and quadrature. moment_from_lattice reduces all four numerical premises of gaussian_separation to LatticeChecks. Evaluating these sums in Lean remains open.

[ShortcutInteger](../FrozenCGMT/Attention/ShortcutInteger.lean) proves integer_rule_exact and checks the four explicit numerators with the Lean kernel in candidate_check. moments_of_numerators takes only the sum equalities ∀ k, integerRule k = candidateNumerator k. These still need verification. The two asymmetric observables use the original ordered grid in Lean and half the symmetrised sum in Python.

[ShortcutDirection](../FrozenCGMT/Attention/ShortcutDirection.lean) checks both cubic bounds on the slope, the high-target improvement, the four corners of the quadratic form, and the weighted bound 0.571 under the stack hypotheses. For nonvanishing squared steps, direction_divergent proves divergence of E and the eventual strict ratio inequality for every lower threshold. direction_cofinal permits every coefficient below the threshold.

[ShortcutLogitLoss](../FrozenCGMT/Attention/ShortcutLogitLoss.lean) proves logit_curvature, logit_taylor and logit_clipped, then row_increment using the exact quadratic logit remainder. Every cost above min(d²,470|d|/101) is covered, including the unclipped square.

[ShortcutEmpiricalEnergy](../FrozenCGMT/Attention/ShortcutEmpiricalEnergy.lean) derives the pair and empirical estimates from the actual update. With nonnegative ridge, valid teacher pairs and stackBound, path_cofinal proves the norm of the step tends to zero and path_divergent proves the ratio lower bound when the step norm fails to tend to zero. The connection to convergence requires the fixed point argument.

[ShortcutCluster](../FrozenCGMT/Attention/ShortcutCluster.lean) proves isolated_cluster_limit for a sequence eventually in a compact metric set, finite_fixed_limit for continuous updates, and update_radial with explicit constant. The last two path theorems in the file use positive ridge and finitely many fixed points. No Gaussian genericity or capture assumption is inferred from the path bounds.

[ShortcutTrap](../FrozenCGMT/Attention/ShortcutTrap.lean) defines a trap by positive radius, invariance and strict contraction. trap_derivative includes the boundary. trap_at_fixed proves existence at every scale under strict derivative contraction. empirical_trap_score only excludes derivative norm one at fixed points in the orbit closure. The time origin is the last gate switch. fixed_isolated and radial_finite require only absence of eigenvalue one at fixed points.

[ShortcutGateSpectrum](../FrozenCGMT/Attention/ShortcutGateSpectrum.lean) verifies the C² objective, the symmetric gate derivative, and the consequences of excluding Hessian eigenvalues zero and one at critical points. symmetric_norm_gap uses norm attainment on a compact ball and a direct proof that an extremising vector for a symmetric map of norm one is fixed by its square.

[ShortcutExpanding](../FrozenCGMT/Attention/ShortcutExpanding.lean) constructs the expanding spectral projection and its complement. difference_step and survivor_cone prove separation for all pairs staying in a small ball. unstable_survivors_null uses Steinhaus and allows neutral directions. regular_gate_capture gives the stable-limit equivalence on every regular design.

[ShortcutAnalyticNull](../FrozenCGMT/Attention/ShortcutAnalyticNull.lean) uses one-dimensional isolated zeros and Fubini along rays to prove analytic_null_origin. Local inverse maps and a countable cover prove regular_preimage_null. simultaneous_gate_capture proves the two-gate arbitrary finite prefix assertion outside one null set for any valid design satisfying both Hessian exclusions and the two origin Jacobian tests.

[ShortcutDesignNull](../FrozenCGMT/Attention/ShortcutDesignNull.lean) proves the analytic test for arbitrary products of standard Gaussian token pairs. origin_affine_det covers any fixed affine Hessian combination nonsingular at zero tokens. gaussian_gate_reduction applies to both gates simultaneously and only requires AwayRegular as the remaining design event. The radial and capture proofs use teacherPair with nonnegative weights and no upper cutoff. The 0.501 cutoff remains in the separate accumulated-change estimate.

[ShortcutIncidence](../FrozenCGMT/Attention/ShortcutIncidence.lean) proves the local implicit chart bound using Hausdorff measure. countable_zero_projection applies to any countable family of regular equations with more scalar constraints than nuisance parameters. The construction of those equations for the nonzero critical points is a separate obligation.

[ShortcutGaussianIncidence](../FrozenCGMT/Attention/ShortcutGaussianIncidence.lean) proves absolute continuity of sampleLaw, smoothness of the two-vector system, surjectivity after adding the unit sphere equation, and null projection of the regular part of that system. gate_of_rank uses DesignRankEvent only at nonzero critical eigenpairs.

[ShortcutAnalyticSlices](../FrozenCGMT/Attention/ShortcutAnalyticSlices.lean) establishes gaussian_analytic_exclusion for any jointly real analytic scalar family on one token pair and a finite-dimensional parameter. For every parameter where the function is nonzero somewhere, at least one training pair witnesses nonvanishing almost surely, simultaneously over all parameters when n exceeds the parameter dimension. The proof uses a countable dense set of directions and all finite orders of directional differentiation.

[ShortcutPairTest](../FrozenCGMT/Attention/ShortcutPairTest.lean) proves the pair test formula, the common translation identity and a uniform nonvanishing witness for its scalar coefficient. [ShortcutPairSpan](../FrozenCGMT/Attention/ShortcutPairSpan.lean) proves that almost surely for n > 3d+4 every such test with zero pair gradient at each sample and w nonzero vanishes identically. The identity is excluded below. The rank link is verified below.

[ShortcutPairWitness](../FrozenCGMT/Attention/ShortcutPairWitness.lean) obtains nonconstancy using the two probes y and 2y. gaussian_pair_separation excludes every nonzero left null candidate with vanishing sample gradients, simultaneously for nonzero w and q at n > 3d+4.

[ShortcutGenericGate](../FrozenCGMT/Attention/ShortcutGenericGate.lean) identifies the derivative pairing with the sum of pair tests. test_null_gradient isolates one sample and gaussian_full_design_rank gives full design rank simultaneously over nonzero w and q and all ridge and spectral parameters. gaussian_generic_gate allows any positive ridge coefficient other than 1/2 and 1 and any two shifts perpendicular to the teacher. paper_generic_gate specialises to the stated model. The exceptional initial-state set is a Haar-null set. No conclusion about membership of a particular prescribed start in that set is needed for the score equivalence.


[ShortcutStack](../FrozenCGMT/Attention/ShortcutStack.lean) combines the Gram tail and two Gaussian operator bounds with the exact law of the antisymmetric mean (weightedSum_law). stack_probability proves the 3.33 bound simultaneously for both gates. accumulated_of_generic uses the finite fixed point set and the null-set conclusion of 10.1. The lower ratio bound exceeds 4.2 eventually. The separate example of a sample-dependent starting direction after 10.4, including its clipped contribution estimate, remains open in Lean.

[ShortcutCone](../FrozenCGMT/Attention/ShortcutCone.lean) proves the high-probability stack estimate for every shift of norm at most one, and bounds all stationary points for arbitrary shifts by any fixed R with λR² > 2α. The geometric implication uses the lower estimate on the plane and the change in the projected update between nearby directions of equal radius. The stability input is proved below. The planar lower estimate is established in ShortcutLeakUpdate.

[ShortcutModulus](../FrozenCGMT/Attention/ShortcutModulus.lean) proves the deterministic perturbation estimate of Theorem 6.1. A relative perturbation of size t² changes the update by at most a constant times t times the reference norm, uniformly for 0 ≤ t ≤ 1. The sixth moment enters only at the reference point.

[ShortcutPlanar](../FrozenCGMT/Attention/ShortcutPlanar.lean) proves sixth_probability using the law of the four projections. planar_controls puts the Gram, stack and sixth moment estimates on one event. PlanarControls.modulus gives the quantitative estimate in the manuscript. cone_scale chooses a single positive aperture for every dimension and sample size given a uniform planar lower bound and a bound on the linear coefficient.

[ShortcutLeakEnergy](../FrozenCGMT/Attention/ShortcutLeakEnergy.lean) proves leak_positive via explicit fields (δ,0), leak_continuous by a Gaussian integrable envelope, and uniform_leak_mean for all radii in [0,R], scalar shifts in [−1,1] and all unit planar directions. The mean is the squared norm of the normalized row score averaged over four independent Gaussian fields.

[ShortcutLeakLaw](../FrozenCGMT/Attention/ShortcutLeakLaw.lean) proves the joint law with the two observed axes and the pointwise limit in 6.1. leak_joint_law gives the full projected vector conditional on the four fields per pair. leak_pointwise proves convergence of its squared norm to leakMean/(4α) for every fixed parameter and positive limiting sample ratio.

[ShortcutLeakNet](../FrozenCGMT/Attention/ShortcutLeakNet.lean) proves uniform convergence of the constant-weight leakage norm over the full parameter set. leak_uniform uses a finite net and compact sublevel sets of the four-field envelope. weighted_difference controls arbitrary changes to the two coefficients per pair.

[ShortcutLeakUpdate](../FrozenCGMT/Attention/ShortcutLeakUpdate.lean) completes Theorem 6.1 for all positive limiting aspect ratios and all scalar gates in [−1,1]. exact_projected_update identifies the Gram-weighted gradient and exact_leak_uniform proves the uniform approximation. gaussian_cone allows every bounded linear coefficient simultaneously. gaussian_stationary gives a positive distance bound from every nonzero point in the plane for any fixed positive ridge. update_growth, cone_successor and eventual_gate_fixed check the accompanying trajectory implications.

[ShortcutExposure](../FrozenCGMT/Attention/ShortcutExposure.lean) proves the two projection updates and the exact block decomposition in C.1. initial_block and expose_block check both decompositions. query_coordinate proves the new coefficient and column_query_zero handles a redundant query. P and Q project onto the unseen weight and row directions.

[ShortcutExposureRank](../FrozenCGMT/Attention/ShortcutExposureRank.lean) proves the rank decrement and chi law in C.1. radius_column_law gives the joint law of the half-chi variable and an independent Gaussian column. reconstruct_law rebuilds a standard Gaussian array by first injecting the column in the sampled weight direction and then refreshing the queried row.

[ShortcutExposureStep](../FrozenCGMT/Attention/ShortcutExposureStep.lean) proves the one-step reconstruction invariant and measurability in C.1. append_old and append_new check zero padding and the new column. exposeQuery_answer tests the transpose against arbitrary weight vectors. step_rebuild_law and step_rebuild_ae include redundant queries and exhaustion.

[ShortcutExposureLaw](../FrozenCGMT/Attention/ShortcutExposureLaw.lean) proves the adaptive Gaussian invariant in C.1. ExposureLaw.axis and ExposureLaw.query preserve the joint law of the independent seed and one completed design. Recorded.field and Recorded.query show how to retain the full history for every completion. Recorded.law transfers any such history to the original design.

[ShortcutSimulator](../FrozenCGMT/Attention/ShortcutSimulator.lean) proves equality of output laws at every finite adaptive horizon in C.1. SimCorrect.axis installs independent Gaussian columns, and SimCorrect.query computes the transpose answer and its forward image. adaptive_exposure allows the memory to contain all schedules and all previous answers. The current simulator retains the sampled ambient directions.

[ShortcutExposureCoords](../FrozenCGMT/Attention/ShortcutExposureCoords.lean) completes Proposition C.1 for finite adaptive transcripts, including the reduction to coordinates. conditional_exposure maintains an orthonormal representation at every finite step and gives the output law for an arbitrary measurable program. ExposureChart.draw identifies the independent coordinate transition and its forward response. ExposureChart.skip covers exhaustion and redundant queries. The formalization uses the paper’s s = 1/2 and prepends each new coordinate. The paper now spells out the ambient reconstruction and the scope of direction-free queries.

[ShortcutInnovation](../FrozenCGMT/Attention/ShortcutInnovation.lean) proves strict positivity of the new score residual and the zero-scale block identity. The score varies for every teacher pair. The exclusion of equality with a past vector holds for any independent full-support pair. The Gaussian specialization gives finite moments and positive residual norm for arbitrary previous score combinations.

[ShortcutScoreBasis](../FrozenCGMT/Attention/ShortcutScoreBasis.lean) proves preservation of orthonormality for the score list. The product extension preserves all score inner products. Gram–Schmidt removes the previous span and normalizes the actual residual using its strictly positive norm.

[ShortcutLimitState](../FrozenCGMT/Attention/ShortcutLimitState.lean) constructs the entire deterministic limit recursion and proves it never divides by zero. `limitRun` stores the newest column first and updates the two named indices. `limit_nondegenerate` works for nonzero initial position, arbitrary real teacher coefficient, scale and gates, and positive aspect ratio. `LimitState.field` verifies the input to the query and `LimitState.zero_query` identifies its linear specialization.

[ShortcutChiLimit](../FrozenCGMT/Attention/ShortcutChiLimit.lean) proves concentration and the proportional limit of the half-chi factor. `halfChi_limit` allows arbitrary divergent remaining rank with a convergent positive sample-to-rank ratio. `halfChi_exposed` specializes this to removal of a fixed number of directions.

[ShortcutFreshProjection](../FrozenCGMT/Attention/ShortcutFreshProjection.lean) identifies the exact marginal distribution of each discarded Gaussian projection jointly with its history. For any measurable unit direction based on the past, the scalar projection is independent of the past and Gaussian with variance 1/4. The coefficient of its normalized score has tail bounded by 1/(4nε²) and tends to zero in probability.

[ShortcutProbability](../FrozenCGMT/Attention/ShortcutProbability.lean) proves a law of large numbers and simultaneous convergence for finitely many schedules on changing spaces. `probable_iff` characterizes the filter by tail probabilities. `probable_pull` transfers convergence along measure-preserving draws, `probable_sample` applies to independent row copies inside larger simulations, and `probable_finite` needs no independence across schedules.

[ShortcutArray](../FrozenCGMT/Attention/ShortcutArray.lean) proves an entrywise error bound preserved by the actual nonlinear score. `ArrayApprox` uses a single envelope with all finite moments and an arbitrarily small multiplicative error with high probability. `PairApprox.query`, `PairApprox.dot` and `ArrayApprox.error_moment` propagate the normalized score, inner products and every positive integer empirical error moment, given a law of large numbers for the underlying rows.

[ShortcutArrayStep](../FrozenCGMT/Attention/ShortcutArrayStep.lean) propagates the array bound through empirical Gram–Schmidt. `PairApprox.nonzero` excludes a zero residual with high probability when the limit norm is positive. `PairApprox.extend` uses the exact square-root-of-sample-size normalization and `PairApprox.newCoeff` gives convergence of the added coefficient.

[ShortcutArrayState](../FrozenCGMT/Attention/ShortcutArrayState.lean) proves the full one-step coupling of the empirical and limiting coordinate recursions. `start_approx`, `StateApprox.advance` and `StateApprox.overlaps` include all columns and coefficients. The step requires convergence of the scale and fresh radial coefficient and laws of large numbers for the row histories before and after the draw. Orthogonality of a centered fresh pair to lifted scores follows by integration.

[ShortcutArrayRun](../FrozenCGMT/Attention/ShortcutArrayRun.lean) proves fixed-horizon convergence of all three observables for the Gaussian coordinate recursion. `coordinate_limit` requires a row law of large numbers and convergence of the radial coefficients. `gaussian_coordinates` verifies these from the joint row sample law and each half-chi marginal, allowing arbitrary dependence among the radii and rows. `ArrayRun.Valid.nonzero` excludes a redundant query asymptotically at each fixed prefix. The original training-matrix identification and exact-Gram comparison remain separate.

[ShortcutChartStep](../FrozenCGMT/Attention/ShortcutChartStep.lean) identifies the constant-Gram matrix trajectory pathwise in exposure coordinates. `arrayPath_start` initializes the three axes. `ArrayPath.step` proves the correspondence for every completion after a nonredundant query with nonzero fresh component. `ArrayPath.observe` gives exactly the two overlaps and norm. The query uses the raw score and applies division by sample count to the returned vector.

[ShortcutConditional](../FrozenCGMT/Attention/ShortcutConditional.lean) proves the adaptive chi limit under a high-probability rank condition. `conditional_chi` bounds the tail by the conditional chi tail plus the probability of exceptions. `StateApprox.pull` passes prior convergence to an enlarged draw space and `probable_push` transfers convergence back to the original law.

[ShortcutMatrixQuery](../FrozenCGMT/Attention/ShortcutMatrixQuery.lean) proves measurability of the adaptive matrix query and the initial three-axis exposure law. `ArrayPath.history` identifies the query computed using a zero completion with the coordinate query on good histories. `three_law` and `firstRows_law` prove the matrix and row marginals for the same initialization.

[ShortcutJointLaw](../FrozenCGMT/Attention/ShortcutJointLaw.lean) proves the constant-Gram fixed-time overlap theorem directly under the Gaussian matrix law. `gaussian_matrix_limit` jointly proves both signed overlaps and the norm at arbitrary fixed time. The adaptive exposure uses the conditional rank bound only on histories with an intact chart. Arbitrary real deterministic gates and scales, nonzero initial position and arbitrary real teacher and third-axis coefficients are allowed for this scaled algorithm.

[ShortcutMatrixMoment](../FrozenCGMT/Attention/ShortcutMatrixMoment.lean) proves the sixth-moment bound for fields along the constant-Gram trajectory. `JointLaw.transfer` identifies scalar observations of the coupled path under the original Gaussian law. `JointLaw.moment` gives the limit of the empirical sixth field moment and `gaussian_matrix_sixth` bounds it with high probability at each fixed step.

[ShortcutScaledStep](../FrozenCGMT/Attention/ShortcutScaledStep.lean) identifies the matrix step with the scaled constant-Gram empirical update. `flat_scaled_update` matches the step size, shift derivative and shrinkage coefficient for every finite design. `sixth_of_matrix` supplies the exact scaling of the empirical reference field moment.

[ShortcutScaledModulus](../FrozenCGMT/Attention/ShortcutScaledModulus.lean) proves stability of the exact update at an external scale. `scaled_modulus` allows the reference vector to vanish. `transfer_step` combines field perturbation, uniform Gram error and a change in the regularization coefficient into an explicit one-step error.

[ShortcutExactTransfer](../FrozenCGMT/Attention/ShortcutExactTransfer.lean) proves the exact nonlinear fixed-time overlap limit. `training_transfer` bounds the scaled weight error at each fixed horizon. `exact_overlap_limit` applies to all positive limiting aspect ratios, nonzero initial position, arbitrary real gates, convergent regularization and any eventually positive convergent scale. The initial residual uses its coefficient on an arbitrary deterministic orthogonal third axis.

[ShortcutLinearLimit](../FrozenCGMT/Attention/ShortcutLinearLimit.lean) identifies the exact linearized trajectory limit by a diagonal argument. `iter_slope` differentiates the entire empirical path at zero. `diagonal_zero` combines convergence in probability at each dimension with convergence along every positive null sequence. `linear_overlap_limit` follows without uniform differentiability in dimension.

[ShortcutFixedTime](../FrozenCGMT/Attention/ShortcutFixedTime.lean) completes Theorem 6.2 for the original empirical updates. `fixed_time_joint` and `fixed_time_linear_joint` handle any fixed finite list of schedule and time pairs on the same design. They allow any positive aspect ratio, nonzero initial position and arbitrary real teacher coefficient and gates. The third axis is constructed even at zero residual. The manuscript states the stronger result and gives the external-scale comparison and diagonal argument.

[ShortcutScaleContinuity](../FrozenCGMT/Attention/ShortcutScaleContinuity.lean) proves right continuity at zero and persistence of every strict limiting overlap ranking. `fixed_time_right` uses a slow diagonal selection with the all-sequences convergence theorem. `fixed_ranking` applies to any fixed horizon and any gate sequence with a strict zero-scale gap.

[ShortcutBlockProbe](../FrozenCGMT/Attention/ShortcutBlockProbe.lean) proves symmetry and linearity of the teacher block moments against random fields. `moment_fresh` removes a fresh independent pair from every moment against an earlier probe. `probe_score` connects the zero-scale score and the teacher block.

[ShortcutResponseStep](../FrozenCGMT/Attention/ShortcutResponseStep.lean) proves the one-step response identity against any earlier probe. `LimitState.coeff_test` writes each coefficient using the shifted column. `test_advance` expresses the next response through the residual and `test_first` yields the first return term without the normalizing denominator.

[ShortcutSecondReturn](../FrozenCGMT/Attention/ShortcutSecondReturn.lean) proves the cancellation of the previous score projection at the second return. `test_second` derives the response after two updates from moments of the starting columns and the independent noise moment. The cancellation holds for arbitrary real gates and arbitrary probe order.

[ShortcutThreeResponse](../FrozenCGMT/Attention/ShortcutThreeResponse.lean) derives the three-step response for a decoupled axis and both gate strings. `IsolatedAxis.third` only requires the mixed moments through order three to vanish. `response_011`, `response_101`, `response_sem` and `three_gap` recover the displayed formulas algebraically.

[ShortcutAxisLaw](../FrozenCGMT/Attention/ShortcutAxisLaw.lean) verifies Gaussian decoupling of both initial axes. `contrast_teacher` uses simultaneous sign reversal at every order. `isolated_pos`, `isolated_sem` and `start_noise` supply all hypotheses of the scalar reduction including arbitrary residual amplitude.

[ShortcutBlockTrace](../FrozenCGMT/Attention/ShortcutBlockTrace.lean) identifies the trace and first moments and proves cubic positivity analytically. `iter_trace` integrates the quadratic form at any order. `cubic_bound` uses the sign of the mixed term in sum and difference coordinates. `rawC_three` follows from sigmoid monotonicity without a numerical certificate.

[ShortcutThreeLimit](../FrozenCGMT/Attention/ShortcutThreeLimit.lean) proves Theorem 6.3 end to end. `three_limits` proves joint convergence on one design at all positive aspect ratios. `gain_signs` and `three_rankings` need only B,C ≥ 0 and the strict interval for the absolute ratio. `paper_gains` checks the original range.

[ShortcutDeparture](../FrozenCGMT/Attention/ShortcutDeparture.lean) bounds nonlinear growth, path sensitivity and linearization error before departure. `Departure.growth`, `Departure.iter_lip` and `Departure.iter_error` hold through the last n with L^n r ≤ b. The explicit barrier K(L³−L) ≥ 8C and Kb² ≤ 1 controls all three estimates.

[ShortcutFlight](../FrozenCGMT/Attention/ShortcutFlight.lean) constructs departure limits on the full leading eigenspace. `Departure.split` compares a run to an initial normalized linear segment followed by j nonlinear steps, with error ≤ 2K‖x‖³L⁻²ʲ. `Departure.limit` proves global convergence along each expanding eigenvector.

[ShortcutDepartureLimit](../FrozenCGMT/Attention/ShortcutDepartureLimit.lean) proves convergence with varying inputs given convergence of normalized linear iterates. `Departure.joint` handles all filters. `depart_shift`, `depart_neg`, `depart_bound` and `curve_cont` give the functional equation, oddness, cubic approximation and continuity on each leading ray.

[ShortcutLeading](../FrozenCGMT/Attention/ShortcutLeading.lean) derives geometric convergence of normalized powers and the finite projection test. `leading_strict` obtains a spectral ratio below one from a simple dominant eigenvalue. `Leading.finite_test` and `Leading.floor` bound every normalized projection away from zero.

[ShortcutArc](../FrozenCGMT/Attention/ShortcutArc.lean) transfers the compact arc hypotheses to a whole cone of inputs. `Departure.uniform_on` proves uniform convergence on every compact set. `StablePoint.stays` and `Departure.cone` give all later restoration times using local stability without a contraction hypothesis.

[ShortcutPhaseScale](../FrozenCGMT/Attention/ShortcutPhaseScale.lean) proves the duration law for two maps with the verified departure bounds. `PhaseMap.early` and `PhaseMap.late` provide scale thresholds R,S. `phase_scale` converts them into the explicit half-width max(0,−log R,log S)/log L used by `PhaseMap.selection`.

[ShortcutPhaseGate](../FrozenCGMT/Attention/ShortcutPhaseGate.lean) proves Theorem 7.1 for all finite logistic designs with bounded target deviations. `cubic_update`, `update_symmetric`, `odd_update` and `update_phase` supply the gate assumptions. `sample_selection` gives convergence to the designated fixed points up to sign and `wins.order` gives their rankings. `sample_targets` verifies the deviation bound for the manuscript model.

[ShortcutGridShell](../FrozenCGMT/Attention/ShortcutGridShell.lean) defines a square-shell evaluation of the four quadrature sums. `shell_checked` converts a kernel equality into a residue certificate for a consecutive group of radii. `ShellCert.join` combines adjacent groups. The evaluation and equivalence to the original sums are separate obligations.

[ShortcutShellNode](../FrozenCGMT/Attention/ShortcutShellNode.lean) verifies the signed integrands represented by the modular computation. `shell_value_cast` proves the swapped pair formula, including the two asymmetric observables. `shell_total_cast` identifies each evaluated row with an integer boundary sum.

[ShortcutShellSquare](../FrozenCGMT/Attention/ShortcutShellSquare.lean) proves the exact reduction from ordered panel sums to square shells. `panel_weight` accounts for shared nodes and endpoints. `square_step` counts the corners only once, and `square_shells` retains the zero-field centre separately.

[ShortcutNoWrap](../FrozenCGMT/Attention/ShortcutNoWrap.lean) proves uniqueness of all four signed integer sums from their residues. `integer_bound` gives an absolute bound of 10^185 for each sum. `candidate_unique` uses the same bound on each candidate and 2·10^185 < 2^640. `rule_of_shells` reduces equality to the checked shells and the centre correction.

[ShortcutSimplexForce](../FrozenCGMT/Attention/ShortcutSimplexForce.lean) proves scalar root uniqueness, stability margins and monotone convergence for Sections 7.2–7.3. `active_root_exists` works for 0.99 ≤ ρ < 1 and 9/16 ≤ η ≤ 1. `ActiveRoot.unique` excludes all other positive roots and `ActiveRoot.converges` proves convergence on the entire positive interval up to the root.

[ShortcutSimplexPair](../FrozenCGMT/Attention/ShortcutSimplexPair.lean) computes exact sample gradients for the two signs of the simplex construction. `anti_example` and `anti_grad` recompute both labels and the Gram coefficient from the raw tokens. `CentredFrame.side` cancels all transverse terms on the plane.

[ShortcutSimplexMap](../FrozenCGMT/Attention/ShortcutSimplexMap.lean) proves the exact padded empirical iteration on the signal plane. `gram_weights_exist` works for d ≥ 18, any positive side size and padding, and absolute imbalance at most 1/2. `GramWeights.cardinal` verifies the mean weight, `CentredFrame.iter_plane` and `off_iter` handle all iterates.

[ShortcutSimplexFrame](../FrozenCGMT/Attention/ShortcutSimplexFrame.lean) constructs the regular simplex in the signal complement. `simplex_frame` starts from an orthonormal basis in the teacher complement, aligns its sum with the positional direction by reflection, and proves centring, unit lengths, pairwise angles and the transverse second moment.

[ShortcutSimplexDerivative](../FrozenCGMT/Attention/ShortcutSimplexDerivative.lean) proves the transverse eigenvalue of the padded empirical Jacobian. At every planar point and for arbitrary real gates the normal action is scalar. The proof differentiates the actual signed sample sums along lines.

[ShortcutSimplexJacobian](../FrozenCGMT/Attention/ShortcutSimplexJacobian.lean) proves the signal Jacobian and bounds the coupled operator norm. The cross term costs at most twice its absolute coefficient in the ambient Hilbert norm and once in the planar maximum norm.

[ShortcutSimplexStability](../FrozenCGMT/Attention/ShortcutSimplexStability.lean) proves a uniform stability test around the active roots. The planar and full Jacobian norms are below (1+ρ)/2 throughout a common planar neighbourhood independent of dimension if d ≥ 18 and n ≤ 4d.

[ShortcutContinuation](../FrozenCGMT/Attention/ShortcutContinuation.lean) proves fixed point continuation and uniform capture near compact basin subsets. The parameter can range in any topological space. The displacement bound uses the one-step residual divided by one minus the common contraction factor.

[ShortcutSimplexBranch](../FrozenCGMT/Attention/ShortcutSimplexBranch.lean) specialises continuation to both signed axes and lifts convergence to the sample update. The branch displacement is O(|δ|), with a common neighbourhood of any compact positive axial interval below or including the active root. The lifted fixed points are attracting in the full space.

[ShortcutSimplexSecant](../FrozenCGMT/Attention/ShortcutSimplexSecant.lean) proves a global secant representation of the on update. Both secants differ from the zero-field gain by at most 28 times the squared maximum norm. The result allows either sign and includes vanishing coordinates.

[ShortcutSimplexStep](../FrozenCGMT/Attention/ShortcutSimplexStep.lean) proves quantitative growth and first exit for both signs of the simplex imbalance. For maximum norm at most 0.01 and imbalance at most 0.05 in magnitude, growth is between 1.08 and 1.23. The accumulated coefficient error is bounded by 170 times the squared terminal norm.

[ShortcutSimplexWeights](../FrozenCGMT/Attention/ShortcutSimplexWeights.lean) proves one-step weighted comparisons for signed and positive starts. The upper weight is |m| + 4|δ||c|. The lower weight m − 4|δ||c| is useful when positive. The correction per step is at most 28 times the squared maximum norm plus δ².

[ShortcutAccumulation](../FrozenCGMT/Attention/ShortcutAccumulation.lean) bounds finite products of perturbed growth factors and an inhomogeneous recurrence. The estimates retain explicit multiplicative constants when the total additive error is at most one half. The driven slow coordinate needs only a gap of 0.08.

[ShortcutSimplexCompare](../FrozenCGMT/Attention/ShortcutSimplexCompare.lean) proves the coordinate comparisons through the exit step. With nδ² ≤ 0.45 and exit norm at most 0.013 the fast and driven slow upper bounds have factor two. The positive-start lower bounds have factors 0.05 and 0.5. A signed lower bound controls the reverse schedule.

[ShortcutSimplexClock](../FrozenCGMT/Attention/ShortcutSimplexClock.lean) proves a dimension-free log comparison at first exit. The clock H log x − P log y is invariant under the two linear gains. Its sign with explicit margins bounds the losing coordinate. The time bound uses only the initial maximum norm.

[ShortcutSimplexCapture](../FrozenCGMT/Attention/ShortcutSimplexCapture.lean) proves eventual selection from explicit clock inequalities for signed and positive starts. A single tolerance works for both continued branches throughout a neighbourhood of zero imbalance. Starts need only the finite inequality controlling δ² times the negative log norm.

[ShortcutSimplexOff](../FrozenCGMT/Attention/ShortcutSimplexOff.lean) bounds the suppression orbit through and beyond the small-field regime. The positive teacher coordinate is monotone up to its root, bounded by its linear prediction and at least half that prediction when it is at most 0.01. The absolute upper estimate includes negative coordinates.

[ShortcutSimplexScales](../FrozenCGMT/Attention/ShortcutSimplexScales.lean) proves the two-scale algebra and a uniform additive margin. The log comparison is bounded below by the maximum of the two linear clocks and above by that maximum plus (P+H) log 2. The threshold is homogeneous in both negative log scales.

[ShortcutSimplexDuration](../FrozenCGMT/Attention/ShortcutSimplexDuration.lean) proves the entire planar duration law for polynomial scales and a finite non-power criterion. There is a common margin for every integer switch, including those after the teacher coordinate reaches the axial segment. The finite version takes independent positive ε, δ with a small log cost.

[ShortcutSimplexLift](../FrozenCGMT/Attention/ShortcutSimplexLift.lean) lifts the duration law and both rankings to the full empirical update. The theorem is uniform over ambient spaces and designs. It includes strict derivative bounds at all three roots, convergence of the off orbit and capture of its limit under restoration. The branch limits are part of SignedBranches.

[ShortcutSinkFamily](../FrozenCGMT/Attention/ShortcutSinkFamily.lean) proves uniform late capture and openness of the whole switch band for smooth parameter families. One neighbourhood controls every switch time, combining a common invariant ball around the off root with finite-time continuity for the remaining switches.

[ShortcutSampleOpen](../FrozenCGMT/Attention/ShortcutSampleOpen.lean) proves positive-probability open neighbourhoods for the duration band in raw sample space. The proof establishes joint smoothness of empirical training with labels and weights recomputed, plus Gaussian support by the orthonormal basis representation. The open event includes all switch times and arbitrary prescribed positive root tolerances.

[ShortcutCompactRate](../FrozenCGMT/Attention/ShortcutCompactRate.lean) proves finite entry and uniform geometric error from compact basin segments. After a common finite delay the error is bounded by a geometric term plus the one-step displacement divided by one minus the contraction ratio. The fixed parameter need only have a strict derivative bound at the attracting point.

[ShortcutSimplexFirstBlock](../FrozenCGMT/Attention/ShortcutSimplexFirstBlock.lean) controls every sufficiently long initial on block. Uniformly for J ≥ j₀ log d the positional coordinate belongs to [0.4,1] and the absolute teacher coordinate is at most a fixed multiple of the imbalance.

[ShortcutReverseClock](../FrozenCGMT/Attention/ShortcutReverseClock.lean) proves positional selection for signed starts between exponential bounds. The off block rounding estimates and upper condition on its duration imply the required strict separation of decay exponents.

[ShortcutScaleInterval](../FrozenCGMT/Attention/ShortcutScaleInterval.lean) proves the parameter intervals for reversal and cancellation. The crossing identity gives both orderings of the two thresholds and proves nonemptiness of the original matched-exposure interval.

[ShortcutSimplexMatched](../FrozenCGMT/Attention/ShortcutSimplexMatched.lean) proves matched planar limits without ordering the two thresholds. Every k strictly above the larger threshold and below the reverse cap works for every sufficiently long integer on block. Both manuscripts now state this strengthening.

[ShortcutRestorationOpen](../FrozenCGMT/Attention/ShortcutRestorationOpen.lean) proves simultaneous openness over all switch times and all sufficiently long reverse schedules. This uses uniform late capture twice. The second application requires the positional root itself to return after suppression, as verified by SignedBranches.reverse_root.

[ShortcutTwo](../FrozenCGMT/Attention/ShortcutTwo.lean) assembles Theorem 7.2 including the coupled duration and matched-order open sets. SignedBranches.two uses one positive-probability raw neighbourhood for the full duration band and every integer J above the threshold for fixed k. The auxiliary parameter, frame, padding and ranking lemmas verify the construction. SignedBranches.strong_band and StrongBand.raw_open also give the band alone with no condition on k.

[ShortcutTuned](../FrozenCGMT/Attention/ShortcutTuned.lean) proves the exact tuning and the strict cubic gap in Theorem 7.3. For positive ratios at most 0.05 the negative imbalance has magnitude between half and 0.6 of the ratio. Both eigenvectors are checked by differentiating the original planar map. The cubic gap exceeds 0.1.

[ShortcutTunedStep](../FrozenCGMT/Attention/ShortcutTunedStep.lean) proves weighted cubic tracking of the tuned line. The induction controls the first component after division by r, uniformly for every time with N^t c ≤ 0.001. The transverse projection has an additional factor of the imbalance.

[ShortcutTunedCapture](../FrozenCGMT/Attention/ShortcutTunedCapture.lean) proves semantic capture on the tuned line. The first step with N^t c ≥ 0.0005 lies in the segment tube uniformly for all 0 < c ≤ 0.0005 and sufficiently small r > 0.

[ShortcutTunedScale](../FrozenCGMT/Attention/ShortcutTunedScale.lean) proves the rounded second switch and imbalance bounds. For any exponent x strictly between 0 and p/H the suppress-and-restore ratio lies between exp(−x(H−U)L) and 2 exp(H−U) times that quantity. This proves the semantic result without requiring x < k₁.

[ShortcutReflect](../FrozenCGMT/Attention/ShortcutReflect.lean) proves reflection of trajectories, stability and one-step sign reversal. The sign-reversing step for m ≤ 0.01 |δ| c gives reflected position between 0.1 |δ| c and |δ| c, and teacher coordinate between c and 2c.

[ShortcutTunedEnds](../FrozenCGMT/Attention/ShortcutTunedEnds.lean) proves the first and last cancellation switches. The initial positional result holds for all imbalances bounded by a decaying power. Every switch with KH ≥ pL + log 2 is semantic for any imbalance tending to zero.

[ShortcutThird](../FrozenCGMT/Attention/ShortcutThird.lean) proves the third, reflected positional switch. Every fixed y strictly between ξ and k₂ suffices. A direct lower bound on the reflected log clock grows with slope (P−H)(p−yH)−Hγ.

[ShortcutFour](../FrozenCGMT/Attention/ShortcutFour.lean) proves joint openness of four limits and the minimum transition width. The shared semantic limit continues once for both switches. FourLimits.raw gives positive measure for the same raw neighbourhood, and FourLimits.band_lower bounds twice the half-width below by the switch gap for any separating predicate.

[ShortcutCancel](../FrozenCGMT/Attention/ShortcutCancel.lean) completes Theorem 7.3 on the wider interval ξ < y < k₂. SignedBranches.cancel_plane supplies the simultaneous limits and polynomial imbalance bounds for every large dimension. CancelPlane.samples preserves all strict rankings and three sinks on one positive-probability raw neighbourhood for each fixed y. The switch gap is at least (y−ξ) log d / 2.

[ShortcutFixedCone](../FrozenCGMT/Attention/ShortcutFixedCone.lean) proves fixed positive imbalance capture and duration. SmallOn.fixed_step and OnPrefix.fixed_growth control c − 4δm at all times before exit. BranchBasin.fixed_capture covers the small positive quadrant, and fixed_duration gives the constant-width law without a shrinking imbalance.

[ShortcutFixedSpectrum](../FrozenCGMT/Attention/ShortcutFixedSpectrum.lean) proves the fixed-imbalance spectral bounds and positive projections. The transverse bound holds already for d ≥ 18. For 0 < δ ≤ 0.025 the exact eigenvectors are (1,r) and (−r,1) with 0 < r ≤ 0.05. Every off power has strictly positive projection.

[ShortcutCompression](../FrozenCGMT/Attention/ShortcutCompression.lean) proves deterministic compression bounds for Proposition 8.2. Compression.upper and lower give quadratic form bounds. Compression.overlap and interlace bound the leading projection and all orthogonal modes. spectral_witness obtains an eigenvalue from a strict Rayleigh test.

[ShortcutMargins](../FrozenCGMT/Attention/ShortcutMargins.lean) proves the deterministic spectral margins of Proposition 8.2. The two leading modes have overlaps above .05 and .92. The off eigenvalue exceeds 1.05375 and is at most 1.070, the on eigenvalue is at most 1.165, and the cubic gap exceeds .005 under MarginInputs.

[ShortcutOpposite](../FrozenCGMT/Attention/ShortcutOpposite.lean) proves the opposite-overlap implication via teacher reversal. gaussian_mixed_path gives convergence to zero for every fixed mixed gate schedule started at u. gaussian_mixed_modes controls the overlap product for every leading mode with any fixed spectral ratio below one. gaussian_opposite specializes to the two modes.

[ShortcutMarginTests](../FrozenCGMT/Attention/ShortcutMarginTests.lean) derives teacher and rank-two tests for Proposition 8.2. ThreeLimits.axis_tests uses the Rayleigh test and teacher residual norm. AxisTests.margins assembles MarginInputs from teacher and position tests, a lower bound and the orthogonal compression estimate.

[ShortcutPositionTests](../FrozenCGMT/Attention/ShortcutPositionTests.lean) proves the Gaussian position column tests conditional on the additional second moment. The joint column inner product limit covers any two real gate strengths. For the on gate the diagonal lies in (1.1521,1.1523) and the squared cross norm is below .001142 with high probability given the moment bounds.

[ShortcutEdgeCells](../FrozenCGMT/Attention/ShortcutEdgeCells.lean) defines the integer evaluator for the two additional spectral moments. The proposed upper sum uses half-width 1/1536. Each row certificate checks both sums, with natural arithmetic and two upward-rounded Newton steps for the square root. The sums and analytic error estimates are separate obligations.

[ShortcutEdgeNewton](../FrozenCGMT/Attention/ShortcutEdgeNewton.lean) proves the integer upper bounds for both spectral functions. The upward Newton step dominates the exact square root for every positive seed. The clipped eigenvalue and integer quotient give a one-sided bound for the transformed trace.

[ShortcutEdgeError](../FrozenCGMT/Attention/ShortcutEdgeError.lean) bounds both teacher deviations on an entire spectral grid cell. The proof includes the rounding of the logit to the existing exponential lattice, the global sigmoid derivative bound, and both signs of the within-cell changes. It uses the order only at the centre.

[ShortcutEdgeDensity](../FrozenCGMT/Attention/ShortcutEdgeDensity.lean) proves uniform spectral ranges and an upper Gaussian density bound. Both observables are nonnegative and at most 1.04. The weight uses the closest point of the cell to the origin and includes the exponential lattice error.

[ShortcutEdgeIndex](../FrozenCGMT/Attention/ShortcutEdgeIndex.lean) proves the pointwise cell enclosure for both spectral integrands. edge_node_bound includes the sign of the smaller coordinate, integer division in the exponent, and the Gaussian weight. edge_node_eq tracks the multiplicity at the two ends of each row.

[ShortcutEdgeCover](../FrozenCGMT/Attention/ShortcutEdgeCover.lean) proves the spectral grid covers the square. Rounding, simultaneous negation and coordinate exchange put each point of the closed square of radius 2.5 in a patch. The patch bound handles both symmetries and both corners.

[ShortcutEdgeArea](../FrozenCGMT/Attention/ShortcutEdgeArea.lean) bounds both integrals over the square by finite integer sums. The patch areas are bounded by subadditivity, so boundary overlaps and the extra copy of the origin are harmless. The sum is over radii 0 through 1920 inclusive.

[ShortcutEdgeTail](../FrozenCGMT/Attention/ShortcutEdgeTail.lean) proves the spectral Gaussian tail and exact reduction to row totals. The four Gaussian exponential moments bound the total discarded contribution by .000026. edge_position_identity identifies the first integrand. edge_moments_of_sums gives upper bounds .017796 and .024649 conditional only on the explicit integer sums.

[ShortcutStackNorm](../FrozenCGMT/Attention/ShortcutStackNorm.lean) proves the Gaussian lower spectral bound and its modified-block version. Splitting the two row stacks gives squared operator norm divided by n at most 1.14 with high probability. The lower bounds are .794 for the original operator and .423 for arbitrary replacements of norm at most .5 on the same event.

[ShortcutJointMargins](../FrozenCGMT/Attention/ShortcutJointMargins.lean) combines the spectral tests for both gates. joint_margins_of_tests proves that, with probability tending to one, the single UpperBulk inequality implies simultaneous oriented modes, cubic separation and arbitrarily small opposite overlaps, given the scalar moment bounds.

[ShortcutSlepian](../FrozenCGMT/Attention/ShortcutSlepian.lean) proves the joint Gaussian comparison. paired_slepian allows arbitrary paired vectors and offsets. A compact subset of the strict failure event is covered by finitely many witnesses, allowing singleton rows in Gordon comparison without any compactness assumption on the index set.

[ShortcutGridCheck](../FrozenCGMT/Attention/ShortcutGridCheck.lean) checks all 1536 shells in the kernel. The generator code/p7_grid_check.py emits decidable equalities checked by the Lean kernel and joined by ShellCert.join. No native oracle is used.

[ShortcutCertified](../FrozenCGMT/Attention/ShortcutCertified.lean) closes 6.4 and A.1. integer_verified removes modular reduction. central_verified encloses all four expectations to 0.00000232. paper_separation permits arbitrary uniformly bounded deterministic transverse components. paper_ridge and paper_parameters discharge the parameter tests.

[ShortcutPositiveBlock](../FrozenCGMT/Attention/ShortcutPositiveBlock.lean) bounds the positive part of each block. top_dominates and bulk_self give the quadratic witness. bulk_split bounds the auxiliary cost simultaneously for original and replacement blocks, using a fourth moment penalty of 0.00001 per squared field energy and 4100000 per replaced block.

[ShortcutBulkNoise](../FrozenCGMT/Attention/ShortcutBulkNoise.lean) proves the finite-dimensional uniform comparison. bulk_comparison bounds the probability of a .05725 exceedance with any sparseMask by twice the probability of a .0572 auxiliary exceedance, at every fixed teacher array and every sample size and dimension.

[ShortcutBulkMean](../FrozenCGMT/Attention/ShortcutBulkMean.lean) evaluates the auxiliary expectation. mean_projected gives unit expected projected energy. mean_energy_sq gives 8. split_mom and split_mean certify all finite moments and the exact surcharge of 0.00008.

[ShortcutBulkLaw](../FrozenCGMT/Attention/ShortcutBulkLaw.lean) identifies the Gaussian laws in the comparison. aux_fields_law, aux_vector_law, primary_law and primary_read give the product measures and coordinate identities.

[ShortcutBulkLimit](../FrozenCGMT/Attention/ShortcutBulkLimit.lean) proves convergence of the auxiliary tail probability. aux_bad_limit holds for every limiting ratio at least 3.9 given the spectral moment bound. prod_section_twice lifts the conditional comparison through a product measure.

[ShortcutBulkTransfer](../FrozenCGMT/Attention/ShortcutBulkTransfer.lean) transfers the comparison to the original design. gaussian_bulk_transfer combines independent teacher fields, projected token pairs, the conditional comparison and the auxiliary law of large numbers. bulk_control gives the homogeneous bound simultaneously for every transverse vector and sparse mask.

[ShortcutUpperBulk](../FrozenCGMT/Attention/ShortcutUpperBulk.lean) certifies the upper compression bound from the scalar spectral integral. gaussian_robust_bulk proves 1.05241 for simultaneous replacements of up to n/82000000000 blocks. Only a one-sided form bound is needed. RobustBulk.upper specializes to the original derivative.

[ShortcutOrientation](../FrozenCGMT/Attention/ShortcutOrientation.lean) assembles the oriented spectral conclusion. SeparatedMode.rest gives the complementary operator norm. gaussian_modes_of_edge assumes just the two scalar bounds beyond the Gaussian hypotheses and needs no supplied third vector.

[ShortcutTraceLaw](../FrozenCGMT/Attention/ShortcutTraceLaw.lean) bounds all normalized trace powers. MarginInputs.trace_law gives positivity, growth factors in [0.4,l] and the bound l^k/d + 1.0525^k by summing the projected trajectory errors.

[ShortcutTraceInterpolation](../FrozenCGMT/Attention/ShortcutTraceInterpolation.lean) proves global score slopes and a trace endpoint estimate. TraceLaw.root gives uniqueness on the positive half-line and endpoint distances under opposite signs. TraceLaw.end_bound needs no concentration estimate for the trace.

[ShortcutScoreRoot](../FrozenCGMT/Attention/ShortcutScoreRoot.lean) proves a logarithmic distance from both endpoints for any fixed p > 0. TraceLaw.root_band gives explicit constants for all sufficient dimensions specified by score_dimension. This extension concerns the trace score only.

[ShortcutSignBlock](../FrozenCGMT/Attention/ShortcutSignBlock.lean) proves the rank-two gate identity and coefficient bounds. gate_split and sign_row_pair identify the exact cross term. sign_bounds gives squared norm at most .573 and absolute scalar at most 1.001 on the stack and Gram event.

[ShortcutSignAverage](../FrozenCGMT/Attention/ShortcutSignAverage.lean) verifies independent pair flips and the sign estimate. signed_law and signed_tokens_off preserve the design law and off operator. sign_average gives the exact finite sign average bound .573 times squared direction norm divided by n.

[ShortcutEdgeCheck](../FrozenCGMT/Attention/ShortcutEdgeCheck.lean) checks all spectral cells in the kernel. Generated by code/p7_edge_check.py. edge_shell_check assembles the 1920 positive radii with the exact natural number totals for both costs.

[ShortcutEdgeCertified](../FrozenCGMT/Attention/ShortcutEdgeCertified.lean) closes Proposition 8.2 and the score part of Theorem 8.1. spectral_moments proves the .017796 and .024649 bounds with no numerical hypotheses. gaussian_margins and gaussian_score_root require only the Gaussian design assumptions. The trajectory part of Theorem 8.1 remains open in Lean.

[ShortcutDeletedPath](../FrozenCGMT/Attention/ShortcutDeletedPath.lean) removes the need to control eigenvectors of deleted operators. DeletedPath.power compares normalized powers under an insertion bound only on the deleted path. DeletedPath.all_times and DeletedPath.mode control every time and the full leading direction using a finite prefix.

[ShortcutDeleteRate](../FrozenCGMT/Attention/ShortcutDeleteRate.lean) bounds the finite deletion prefix and the resulting field estimate. delete_cost_bound uses a prefix of length ceil(1000 log(e/δ)) and gives a uniform constant times sqrt(δ) log(e/δ)^(3/2).

[ShortcutFieldSummation](../FrozenCGMT/Attention/ShortcutFieldSummation.lean) proves every fixed field moment from subset bounds. SubsetTail.all_moments removes one minimum at a time and telescopes square roots of cardinalities, giving the explicit constant 2 B^p sqrt(3 (6p)!).

[ShortcutSubsetEntropy](../FrozenCGMT/Attention/ShortcutSubsetEntropy.lean) proves the entropy and simultaneous tail calculation. subset_chi bounds the Gaussian quadratic tail by exp(-7 m log(en/m)). subset_family gives a bound 2004/n^4 after taking the union over every nonempty subset and all prefix indices.

[ShortcutSubsetRead](../FrozenCGMT/Attention/ShortcutSubsetRead.lean) proves the conditional row and uniform prefix bounds. deleted_prefix_probability gives failure probability at most 2004/n^4 for every measurable family invariant under replacing the selected rows, including the zero-vector case.

[ShortcutSubsetNorm](../FrozenCGMT/Attention/ShortcutSubsetNorm.lean) provides shifted design and deletion constants. selected_lip and selected_scale control the normalized Euclidean field norm. shifted_stack_three supplies Lipschitz constant 3 and shifted_read_prefix bounds it by 6 times the deletion radius on every selected vector.

[ShortcutInsertion](../FrozenCGMT/Attention/ShortcutInsertion.lean) bounds the effect of deleting sample rows. insertion_bound controls the difference of shifted derivatives on a test vector by six times its selected field norm. sign_removed bounds the seed perturbation by sqrt(m/n).

[ShortcutDeletionEvent](../FrozenCGMT/Attention/ShortcutDeletionEvent.lean) specializes deletion to the actual powers and seeds. query_probability uses unnormalized deleted powers, avoiding dependence on the full leading eigenvalue. sample_deleted_path controls every measurement shift of norm at most one from the same event.

[ShortcutPowerFields](../FrozenCGMT/Attention/ShortcutPowerFields.lean) assembles all-time power and mode moment estimates. query_power_fields gives FieldMoments along every normalized power and, under an overlap of .05, for the leading mode. FieldMoments.sum holds for arbitrary even orders.

[ShortcutJointFields](../FrozenCGMT/Attention/ShortcutJointFields.lean) covers both gates, both leading directions, all four seeds and every integer time. Only boundedness is required of the deterministic third seed.

[ShortcutEffective](../FrozenCGMT/Attention/ShortcutEffective.lean) identifies the exact nonlinear step operator. local_update and local_zero identify the matrix action and linearization. effective_bound covers the larger symmetric target window [.12,.88]. adjusted_change gives the explicit minimum of 1 and four times squared field size.

[ShortcutApproxMode](../FrozenCGMT/Attention/ShortcutApproxMode.lean) bounds symmetric operators from an approximate leading direction. The compression argument costs at most 440 times the residual for overlap at least 0.05. Polarisation and the shifted lower bound control the opposite sign.

[ShortcutLocalBulk](../FrozenCGMT/Attention/ShortcutLocalBulk.lean) proves both modified off-gate bulk bounds. At radius 10⁻¹⁰, total_change implies the exceptional mask is sparse. RobustBulk gives 1.0525 on the semantic orthogonal complement and the global lower bound is 0.423.

[ShortcutLocalColumn](../FrozenCGMT/Attention/ShortcutLocalColumn.lean) bounds perturbed columns by a constant times the square root of the radius. The row estimate and duality give changed_column_sq with coefficient 144. Cauchy–Schwarz uses only a fourth moment of the tested direction, and the measurement gate can differ from the gate defining the perturbation.

[ShortcutLocalNorm](../FrozenCGMT/Attention/ShortcutLocalNorm.lean) completes Proposition 8.3 with an explicit square-root modulus. gaussian_uniform_fields combines spectral margins, all powers, and both nonlinear operator bounds on the same event. changed_norm even permits a different gate for computing the effective coefficients.

[ShortcutLocalTrack](../FrozenCGMT/Attention/ShortcutLocalTrack.lean) proves the one-step tracking bound for 8.1. local_track gives an error coefficient of the local operator norm plus 144/k for any k ≥ 4. cubic_tracking propagates it conditionally on a growing envelope and a gap of 0.003.

[ShortcutMixedRotation](../FrozenCGMT/Attention/ShortcutMixedRotation.lean) proves mixed and diagonal mean-square estimates under rotations fixing the teacher. mixed_rotation averages over the common orthogonal complement of two vectors. Polarisation and an adapted orthonormal basis give diagonal_trace with constant 20 divided by dimension minus two times the squared norm bound.

[ShortcutSafePower](../FrozenCGMT/Attention/ShortcutSafePower.lean) constructs measurable, bounded off-gate powers for 8.1. safePower agrees with the exact matrix power on the norm event and vanishes outside it. safePower_law preserves rotations fixing the teacher for every time, including zero.

[ShortcutLogWindow](../FrozenCGMT/Attention/ShortcutLogWindow.lean) controls an entire logarithmic window by second moments. window_failure gives probability at most 326 C divided by ε² d^0.05 for an absolute error exceeding ε up to floor(6.5 log d). window_probable passes to the Gaussian training filter.

[ShortcutWindowTrace](../FrozenCGMT/Attention/ShortcutWindowTrace.lean) proves the off-path positional projection estimate. window_start gives uniform absolute error up to floor(6.5 log d) for any bounded deterministic residual orthogonal to u, on the 1.07 norm event, for any deterministic ridge.

[ShortcutSignedWindow](../FrozenCGMT/Attention/ShortcutSignedWindow.lean) proves both uniform projections of the reused off path. window_projections combines rotation, signed averaging and spectral margins. Both absolute errors vanish in probability up to floor(6.5 log d) without a trace lower bound.

[ShortcutTraceGrowth](../FrozenCGMT/Attention/ShortcutTraceGrowth.lean) proves convergence of the average eigenvalue and all-time trace growth. gaussian_trace_mean follows from window_trace at one step and the position column limit. gaussian_trace_growth proves log convexity and Z(i+1) ≥ 1.012 Z(i) simultaneously for every i.

[ShortcutSignLimits](../FrozenCGMT/Attention/ShortcutSignLimits.lean) bounds the sign column and identifies the gate coefficient limit. The odd part of the two opposite gate columns controls twice the column norm, giving the strict bound 0.034. The even part gives convergence to twice the teacher mean.

[ShortcutModeTest](../FrozenCGMT/Attention/ShortcutModeTest.lean) establishes vanishing overlap between modes. gaussian_mode_tests holds simultaneously for every pair of separated eigenvectors and covers the bounded transverse start. It uses finite powers against the signed column and a direct eigenvalue-gap inequality.

[ShortcutFieldAlgebra](../FrozenCGMT/Attention/ShortcutFieldAlgebra.lean) proves field estimates for linear combinations. fieldMoments_iff turns subset tail control into bounds for linear images. The resulting constants add under superposition and scale with absolute coefficients. FieldMoments.six gives the input for local_track.

[ShortcutRestored](../FrozenCGMT/Attention/ShortcutRestored.lean) proves the correction estimates across restoration. correction_next expands from the first insertion. correction_fields bounds the field moments by 13 times the initial coefficient bound times Z(k) L^j. correction_projection bounds the leading component from below and correction_perp controls the remaining norm with factor j 1.070^j.

[ShortcutGateInjection](../FrozenCGMT/Attention/ShortcutGateInjection.lean) establishes explicit insertion constants. With both projection errors below 0.01m, the leading increment is at least 0.075mZ, its norm is at most 0.20mZ, and its normalised iterates have field constant at most 1.2mZ times pathConstant.

[ShortcutPathEvent](../FrozenCGMT/Attention/ShortcutPathEvent.lean) assembles the Gaussian inputs for the first-passage argument. gaussian_exit_inputs supplies the same eigenvalues, eigenvectors, zero of the interpolated score, positive teacher amplitude, and insertion estimates on a single reused Gaussian design. The result holds for every p > 0 before imposing the time budget.

[ShortcutSwitchScale](../FrozenCGMT/Attention/ShortcutSwitchScale.lean) defines the linear path and its envelope for all switch times. The restored term includes m and starts only after the first on step. The total scale grows by a factor between l and 2+2m, even at the switch.

[ShortcutSwitchFields](../FrozenCGMT/Attention/ShortcutSwitchFields.lean) proves uniform field and projection bounds for the switched linear path. ExitInputs.linear_fields uses 16 times pathConstant times the envelope. ExitInputs.linear_position gives a lower bound of 0.06 times the restored scale and an explicit perpendicular bound.

[ShortcutSwitchTracking](../FrozenCGMT/Attention/ShortcutSwitchTracking.lean) proves cubic tracking of the exact nonlinear switched orbit. ExitInputs.tracking handles every K and every t in the window below the deterministic trackSmall radius, including switches before and after exit. It uses slack of 0.003 in the induction.

[ShortcutScoreCompare](../FrozenCGMT/Attention/ShortcutScoreCompare.lean) gives an explicit width around the empirical zero. score_compare works whenever the scaled envelope is at most one. For K below the band the teacher amplitude is below δ, and for K above it the restored amplitude is below δ, even before the switch.

[ShortcutHorizon](../FrozenCGMT/Attention/ShortcutHorizon.lean) proves a first-passage principle and improves the horizon condition. horizon_event permits every positive p strictly below 6 log(1.05375) and arbitrary fixed J. envelope_passage requires the lower bound only at the target scale, and returns the first time and all J following scales.

[ShortcutPassageGeometry](../FrozenCGMT/Attention/ShortcutPassageGeometry.lean) gives a direct lower bound through the transition and a ranking margin. PassageShape.covers eliminates the two amplitudes from simultaneous scalar inequalities. PassageShape.ranking guarantees a 0.03 relative margin if either contribution and the relevant perpendicular error are small.

[ShortcutPassageTimes](../FrozenCGMT/Attention/ShortcutPassageTimes.lean) proves that both spectral tails are small at the required times. decay_teacher uses a small initial amplitude. decay_window uses an early switch and a small teacher contribution at passage to force enough restored steps. passage_small fixes the nonlinear radius.

[ShortcutOrbitShape](../FrozenCGMT/Attention/ShortcutOrbitShape.lean) transfers the mode estimates to the nonlinear orbit. ExitInputs.orbit_shape separates the initial leading term from the correction. ExitInputs.orbit_upper works even at early times with no gap-tail hypothesis.

[ShortcutScaleRanking](../FrozenCGMT/Attention/ShortcutScaleRanking.lean) proves the deterministic selection theorem at first passage. ExitInputs.select covers every integer switch time at once. The same width and 0.03 ranking margin apply up to J further updates. It includes switches occurring after exit.

[ShortcutGaussianExit](../FrozenCGMT/Attention/ShortcutGaussianExit.lean) proves Gaussian selection at fixed-radius exit around the sample zero. gaussian_selection proves all switch-time and J-step rankings with margin 0.03 for 0 < p < 6 log(1.05375). The score root has both quantitative separations. The deterministic replacement of the random centre is still pending.

[ShortcutInterlacing](../FrozenCGMT/Attention/ShortcutInterlacing.lean) proves ordered eigenvalue interlacing and continuity. ordered_comparison uses a common orthogonal complement. It permits a quadratic perturbation δ outside a finite list of directions. The empty list gives a Lipschitz estimate.

[ShortcutClippedTrace](../FrozenCGMT/Attention/ShortcutClippedTrace.lean) sharpens clipped-trace interlacing. clip_delete bounds the change by 1.071^k/d using the row difference as one excluded direction, and clip_replace costs twice that. clip_exact proves inactivity on the joint spectral event.

[ShortcutTraceVariance](../FrozenCGMT/Attention/ShortcutTraceVariance.lean) proves variance control and uniform log-trace replacement. Efron–Stein yields n(1.071^k/d)^2. window_clipped gives simultaneous o(1.001^k) errors in probability and gaussian_log_trace controls all integer log traces through floor(6.5 log d).

[ShortcutRowVariation](../FrozenCGMT/Attention/ShortcutRowVariation.lean) bounds row variation under a change of design. gram_variation and test_pair_change include the recomputed Gram weight and both teacher targets. variation_sq separates sixth moments on the original design and second moments of the test vector on the other design.

[ShortcutDesignVariation](../FrozenCGMT/Attention/ShortcutDesignVariation.lean) proves the two-design leading eigenvalue bound. RegularMode.lip gives Lipschitz constant 2 sqrt(changeFactor B/n) in the unscaled Gaussian sample norm. It applies to both gates with any fixed shift of norm at most one.

[ShortcutFlatDesign](../FrozenCGMT/Attention/ShortcutFlatDesign.lean) proves Gaussian concentration on restricted design sets. The standard Gaussian coordinate map preserves the product law and unnormalised design distance. The two-sided bound adds only the outer probability of the exceptional set.

[ShortcutMedian](../FrozenCGMT/Attention/ShortcutMedian.lean) proves the two median inequalities and tail transfer. The lower median works with atoms. For exceptional probability δ ≤ 1/4 the radius (z+4)K has failure probability at most δ + 2 exp(−z²/2).

[ShortcutModeMedian](../FrozenCGMT/Attention/ShortcutModeMedian.lean) identifies the measured top eigenvalue and proves its median tail. The ordered eigenvalue is continuous even at ties and agrees with the rate of any Leading witness. The bound applies at finite n to either shift.

[ShortcutModeRate](../FrozenCGMT/Attention/ShortcutModeRate.lean) proves simultaneous log-scaled eigenvalue concentration. Both shifts use the same regular event from path moments, Gram control and field bounds. With z = log d the radius times log d tends to zero.

[ShortcutCutSlopes](../FrozenCGMT/Attention/ShortcutCutSlopes.lean) proves the expected clipped trace ratio bounds. Integrating the two pointwise inequalities gives positive moments with successive ratios in [0.4,1.071]. TraceLaw uses the trivial edge denominator one only for this deterministic surrogate.

[ShortcutScoreError](../FrozenCGMT/Attention/ShortcutScoreError.lean) bounds the interpolated score perturbation. For errors at most ε ≤ 0.001 on the scaled modes and log trace, the time error is at most 350 ε and the score error at most 365 ε. The deterministic slope has magnitude at least 0.04.

[ShortcutStableRoot](../FrozenCGMT/Attention/ShortcutStableRoot.lean) proves the deterministic root error and ranking transfer. When the sample root is eleven steps inside both endpoints, the surrogate has a unique positive root within 9125 ε. An error at most one increases the ranking width by one for all K.

[ShortcutDeterministicExit](../FrozenCGMT/Attention/ShortcutDeterministicExit.lean) completes Theorem 8.1 for the deterministic and random centres. gaussian_centres proves proximity for every tolerance independently of any trajectory. gaussian_deterministic_selection gives the simultaneous path conclusion with width D+1. The open eventual Gaussian capture question is separate.

[ShortcutFieldCurvature](../FrozenCGMT/Attention/ShortcutFieldCurvature.lean) proves the exact pair directional derivative and two curvature bounds. For absolute logit at most 0.04 the derivative of the doubled score is at least 1/16 uniformly over the full target range. The absolute pair bound uses the product of two field energies.

[ShortcutSegmentSlope](../FrozenCGMT/Attention/ShortcutSegmentSlope.lean) proves the adverse slope test and segment gain. The test combines the selected pair lower bound T²/200 with an off-pair cost at most T²/1000. The exact directional derivative and the real mean value theorem yield a finite separation.

[ShortcutSegmentCost](../FrozenCGMT/Attention/ShortcutSegmentCost.lean) controls all off-pair contributions along the constructed segment. The PairLift hypothesis needs only a fixed 10⁻⁷ cross-field bound in the two right inverse directions. The weighted sum along the segment costs at most T²/1000.

[ShortcutRoughSegment](../FrozenCGMT/Attention/ShortcutRoughSegment.lean) constructs the expanding segment inside the open ball. PairLift.expand gives separation at least r/40000000 with input distance at most 20/(nr) whenever the chosen pair passes the energy and cost tests.

[ShortcutDualRow](../FrozenCGMT/Attention/ShortcutDualRow.lean) constructs dual directions for every shifted pair. The 2×2 Gram inverse gives the exact reads, norm bounds and cross estimates. The difference of the dual rows satisfies a frame inequality with coefficient 12800.

[ShortcutRoughAverage](../FrozenCGMT/Attention/ShortcutRoughAverage.lean) proves deterministic expansion at every bounded centre. RoughDesign.pick averages the weighted costs over all candidate dual directions. RoughDesign.expand needs r√n ≥ 10⁸(1+‖w‖) and nonnegative ridge, without a radius upper bound.

[ShortcutAllRows](../FrozenCGMT/Attention/ShortcutAllRows.lean) proves simultaneous Gaussian checks over the full token array. Unpairing gives the full product law. A union bound over (2n)² ordered entries combines norm tails on the diagonal and exact Gram tails elsewhere.

[ShortcutShiftGram](../FrozenCGMT/Attention/ShortcutShiftGram.lean) transfers raw Gaussian bounds uniformly to bounded shifts. CleanArray.rough controls every teacher and every shift of norm at most one on the same event. The fixed numerical cutoffs serve only as sufficient asymptotic conditions.

[ShortcutGaussianRough](../FrozenCGMT/Attention/ShortcutGaussianRough.lean) completes Theorem 9.1 for arbitrary bounded shifts. On one event, all teachers, shifts of norm at most one, nonnegative ridge coefficients, centres and radii with r√d ≥ 10⁸(1+‖w‖) satisfy the expansion bound. Nonexpansive balls obey the same radius obstruction.

[ShortcutSparseRead](../FrozenCGMT/Attention/ShortcutSparseRead.lean) proves quantitative solvability from an adjoint lower bound. The selected field map is continuous linear. A shift of norm at most one changes it by at most √(2m) on m pairs. The lifting argument applies in arbitrary finite-dimensional real inner product spaces.

[ShortcutSparseLaw](../FrozenCGMT/Attention/ShortcutSparseLaw.lean) identifies the Gaussian law of a sparse row combination. Padding a unit vector on a subset preserves its mass. The adjoint applied to this vector is one half of a standard Gaussian vector, with lower tail at most 2 exp(−d/64) at √n/8.

[ShortcutSparseNet](../FrozenCGMT/Attention/ShortcutSparseNet.lean) proves the sparse lower tail uniformly over subsets. The net has at most 201^(2m) points. On the stack event, failure of a √n/20 adjoint lower bound for any shift of norm at most one and any 1 ≤ m ≤ 10⁻¹⁰ n costs at most 2004/n⁴.

[ShortcutSparseLift](../FrozenCGMT/Attention/ShortcutSparseLift.lean) proves simultaneous sparse isolation for Gaussian samples. SparseDesign.isolate prescribes arbitrary fields a,b at any chosen pair in a sufficiently small subset, zeros all other selected pairs and bounds n‖z‖² by 400(a²+b²). gaussian_sparse supplies the event for every bounded shift.

[ShortcutBlockTest](../FrozenCGMT/Attention/ShortcutBlockTest.lean) proves the uniform field Hessian quadratic-form bound. The isolated direction suppresses all other high-energy pairs. The remaining terms are controlled by the stack norm and the low-energy threshold, yielding blockCap.

[ShortcutBlockNorm](../FrozenCGMT/Attention/ShortcutBlockNorm.lean) bounds the operator norm of the actual field Hessian. The two-dimensional pair gradient has a symmetric derivative. Its quadratic form is exactly blockTest, so the Rayleigh quotient gives the same uniform cap.

[ShortcutForbidden](../FrozenCGMT/Attention/ShortcutForbidden.lean) proves simultaneous block control and strip exclusion. gaussian_exclusion holds on one event for every shift of norm at most one and all ridge coefficients r with |1−2r| ≤ 1. The excluded region has sum threshold 1000(1+blockCap) and product threshold 0.04.

[ShortcutTrapSize](../FrozenCGMT/Attention/ShortcutTrapSize.lean) bounds the radius and displacement of every trap. The radius inequality absorbs its own contribution to the centre norm, using a fixed point in the trap. gaussian_traps gives centre norm at most 51, point norm at most 52, radius at most 5.2·10⁹/√n and displacement at most twice that radius bound.

[ShortcutFieldBump](../FrozenCGMT/Attention/ShortcutFieldBump.lean) constructs a continuous test inside the forbidden strip. The test is nonnegative and Lipschitz. Every nondegenerate fresh field pair gives positive mean for every location and positive width, including after rescaling.

[ShortcutMatrixBump](../FrozenCGMT/Attention/ShortcutMatrixBump.lean) transfers the positive mean through the coupled matrix path. The test gate G is independent of the schedule used to generate the matrix path. The positive field mass holds at every fixed time under a positive limiting initial scale.

[ShortcutStripDistance](../FrozenCGMT/Attention/ShortcutStripDistance.lean) proves a quantitative distance from strip-excluding states. An empirical bump average at least m implies distance at least m/10 by Cauchy–Schwarz and the stack bound. matrix_occupancy converts the scaled matrix fields to actual reads.

[ShortcutExactDistance](../FrozenCGMT/Attention/ShortcutExactDistance.lean) transfers strip separation to the exact training trajectory. At any fixed time, for arbitrary fixed test gate |G| ≤ 1 and any fixed cap C, the exact iterate is with high probability at least δ away from every state satisfying Excludes for that cap.

[ShortcutFixedDivergence](../FrozenCGMT/Attention/ShortcutFixedDivergence.lean) completes Proposition 10.3 including neighbourhood divergence. For each fixed Q and fixed test gate |G| ≤ 1 there is a positive radius on which every derivative norm exceeds Q with high probability, simultaneously for tested ridge in [0,1]. The radius depends on Q. This yields fixed_divergence and fixed_trap_distance.

[ShortcutSphereProbe](../FrozenCGMT/Attention/ShortcutSphereProbe.lean) constructs two starting points of identical prescribed norm. The chord is parallel to the first shifted difference row. The midpoint is orthogonal to that direction and has equal large fields. Both endpoints have norm R exactly.

[ShortcutChordSlope](../FrozenCGMT/Attention/ShortcutChordSlope.lean) proves the negative slope −T²/(200000n) along the entire spherical chord for T = R√n ≥ 10¹¹.

[ShortcutChordChoice](../FrozenCGMT/Attention/ShortcutChordChoice.lean) chooses an endpoint with a large updated field difference. RoughDesign.sphere_start gives a start of exact norm R with difference at most one initially and at least R√n/10⁹ after one update. The result is deterministic and works for any chosen pair.

[ShortcutBadFirst](../FrozenCGMT/Attention/ShortcutBadFirst.lean) proves the raw first-step obstruction. RoughDesign.raw_large gives J₁ ≥ nR⁴/10³⁸ and a nonstationary start. RoughDesign.growth bounds the norm multiplier by 513 for valid pairs and ridge in [0,1].

[ShortcutBadOrbit](../FrozenCGMT/Attention/ShortcutBadOrbit.lean) bounds every prefix of the constructed orbit. RoughDesign.bad_orbit bounds the total clipped first cost by 27000000 R², the raw accumulated cost below by nR⁴/10³⁸ and positive prefix energies above by (1024ᴺR)².

[ShortcutLogRatio](../FrozenCGMT/Attention/ShortcutLogRatio.lean) proves the logarithmic obstruction. gaussian_bad_start gives uniform power bounds on the ratio and state for 3.9 ≤ α ≤ 4, all teachers, shifts of norm at most one and ridge in [0,1]. The choice of start may depend on these parameters.

[ShortcutDelayDistance](../FrozenCGMT/Attention/ShortcutDelayDistance.lean) proves accumulation in Theorem 10.2. FreshSteps.accumulate multiplies the one-step estimates for the exact distances to historySpace. novelty_step bounds this distance by displacement and novelty_initial uses the transverse coordinate of the prescribed start.

[ShortcutDelayGate](../FrozenCGMT/Attention/ShortcutDelayGate.lean) proves the two-gate displacement test. AllFresh uses the new distance for either hypothetical next update along all legal histories. AllFresh.outside excludes traps whenever the accumulated lower bound beats the trap displacement. radiusSum_controls bounds both time and maximum radius.

[ShortcutDelayBudget](../FrozenCGMT/Attention/ShortcutDelayBudget.lean) proves a sufficient cumulative radius bound. AllFresh.budget excludes both traps for every legal path with sum through the tested step ≤ B log d when B ≤ 1, p + CB ≤ 3/8 and the explicit dimension conditions hold. radiusSum_split separates the pre-passage and later costs.

[ShortcutDelayWindows](../FrozenCGMT/Attention/ShortcutDelayWindows.lean) proves both deterministic delay windows. window_sum allows log log d divided by 4 log 1024 after crossing, or B log d divided by 4M² when the running radius through the test is at most M. Only the pre-crossing bound one and growth factor 513 enter.

[ShortcutDelayPassage](../FrozenCGMT/Attention/ShortcutDelayPassage.lean) proves the high-probability early passage bound. gaussian_early_passage proves simultaneous first crossing by 20 p log d for every switch, 0 < p ≤ .3 and sufficiently small fixed b.

[ShortcutDelayAssembly](../FrozenCGMT/Attention/ShortcutDelayAssembly.lean) reduces both Gaussian exclusion windows to AllFresh. gaussian_delay_reduction assembles the two windows simultaneously over all switches, on a high probability event conditional only in the logical sense of implication. It does not establish the probability of AllFresh.

[ShortcutDelayBall](../FrozenCGMT/Attention/ShortcutDelayBall.lean) proves Gaussian small-diameter and large-radius bounds. gaussian_diameter projects away a point of the set at cost one dimension and gives exp(N−A(k−1)) for diameter exp(−A)√N in dimension k. gaussian_large_norm gives exp(−15N) outside radius 8√N for k ≤ N.

[ShortcutDelayCover](../FrozenCGMT/Attention/ShortcutDelayCover.lean) proves the score covering estimate. score_cover uses one net in the low-dimensional score subspace and a partition into inverse-Lipschitz pieces. Only pairwise differences matter, so no affine centre needs to be fixed in advance.

[ShortcutDelayEntropy](../FrozenCGMT/Attention/ShortcutDelayEntropy.lean) proves an exponential score concentration bound near affine subspaces. score_slab gives exp(−7N) by net and inverse Lipschitz constants on a labelled partition. score_subset_union allows both types and every row subset, leaving exp(−5n). The Gaussian training-path instantiation still requires the score and exposure estimates.

[ShortcutDelayPartition](../FrozenCGMT/Attention/ShortcutDelayPartition.lean) proves the inverse estimate on each scalar interval. ScoreSmooth.lower uses the derivative at retained endpoints and a Lipschitz bound on its variation. fieldPiece assigns at most floor(4BL/h)+1 labels and the inverse multiplier is 2/h.

[ShortcutDelayVector](../FrozenCGMT/Attention/ShortcutDelayVector.lean) proves the conditional vector estimate under a scaled isometry. vector_slab derives the exponential bound from row derivative estimates and pairwise proximity to a low-dimensional space. It handles any translation, scale τ/2 > 0 and singular ambient covariance.

[ShortcutDelaySlope](../FrozenCGMT/Attention/ShortcutDelaySlope.lean) proves smoothness of each logistic score term. term_smooth proves derivative magnitude and Lipschitz bounds 20B³ uniformly in the logit intercept. delay_slope_bound controls the variation of the logistic curvature globally.

[ShortcutDelayScores](../FrozenCGMT/Attention/ShortcutDelayScores.lean) proves the logistic score slab estimate for both score types. logistic_slab uses Z = 20B², a derivative threshold exp(−B²) and label count floor(160B⁴ exp(B²))+1. The score identities at zero and for the pure sum derivative are also checked.

[ShortcutDelayInverse](../FrozenCGMT/Attention/ShortcutDelayInverse.lean) proves the subspace pullback for difference rows. difference_formula identifies the adjoint for the normalised token difference. SparseLower.pullback loses no dimension and transfers distance nR/20 to R√n in score space.

[ShortcutDelayNoise](../FrozenCGMT/Attention/ShortcutDelayNoise.lean) proves an explicit conditional Gaussian norm bound. projected_noise lower bounds a translated projected Gaussian norm by exp(−40) times the sum of the mean norm and the noise scale times √d, except with probability exp(−5d). This includes zero noise.

[ShortcutDelayCoefficient](../FrozenCGMT/Attention/ShortcutDelayCoefficient.lean) proves a uniform teacher coefficient dichotomy. derivative_affine and coefficient_dichotomy give a coefficient of magnitude at least exp(−4B²)/(40000B²) in one of the two derivatives divided by the Gram weight for every field pair in the box B ≥ 1. No lower bound on the difference field is needed.

[ShortcutDelayTeacher](../FrozenCGMT/Attention/ShortcutDelayTeacher.lean) proves quantitative inversion of the teacher targets. teacherBox.recover bounds the sup-norm distance by 8M(1+M²) exp(4M²) times the diagonal displacement on either sign branch for bounded fields separated by 1/M.

[ShortcutDelayStrip](../FrozenCGMT/Attention/ShortcutDelayStrip.lean) proves the teacher strip probability bound. SquareBound.flat gives the explicit linear bound in h on a restricted teacher box for any law with quadratic diameter control. It needs neither a Jacobian argument nor an assumption on the student difference field.

[ShortcutDelayDensity](../FrozenCGMT/Attention/ShortcutDelayDensity.lean) proves the Gaussian teacher estimate for arbitrary conditional means. normal_flat bounds the restricted probability of both normalised derivatives being ≤ h by flatCost σ M times exp(5B²)h when the conditional standard deviation is at least σ.

[ShortcutDelayReplace](../FrozenCGMT/Attention/ShortcutDelayReplace.lean) proves the fixed-direction row probability on the original Gaussian tokens. flat_row_probability uses replacement along any unit e orthogonal to the student and with absolute teacher overlap ≥ 2σ. The bound is uniform over all fixed shifts of the difference field.

[ShortcutDelayRows](../FrozenCGMT/Attention/ShortcutDelayRows.lean) proves independent row and subset estimates. many_flat bounds the probability of simultaneous retention and flatness on three quarters of the sample by exp(−0.7Zn), with threshold 2 exp(−Z).

[ShortcutDelayNet](../FrozenCGMT/Attention/ShortcutDelayNet.lean) proves an exponential uniform net estimate. separated_net gives probability at most exp(−10n) for failure to find a non-flat net point within exp(−2Z) of each separated student of norm ≤ B, for any prescribed shift function.

[ShortcutDelayFieldLip](../FrozenCGMT/Attention/ShortcutDelayFieldLip.lean) controls changes of both derivatives in both fields. derivative_fields gives coefficients 40B³ and 128B³ for changes in the sum and difference fields. flat_transfer doubles the threshold for changes ≤ 100 exp(−2Z) when Z ≥ 1000B².

[ShortcutDelayStack](../FrozenCGMT/Attention/ShortcutDelayStack.lean) proves transfer of the separated-direction estimate. NearResponsive.many retains at least .238n responsive rows when under .01n teacher fields fail the box. The stack bound costs at most .001n for field size and .001n for field change.

[ShortcutDelayMass](../FrozenCGMT/Attention/ShortcutDelayMass.lean) proves teacher population and empirical mass bounds. teacher_mass and teacher_exceptions control the excluded fraction. teacher_fraction applies to every fixed nonempty open patch of the two teacher fields.

[ShortcutDelayCapSlope](../FrozenCGMT/Attention/ShortcutDelayCapSlope.lean) proves responsiveness at small and saturated fields. small_responds uses unequal teacher diagonals on a nonempty open set. saturated_responds only needs |y| ≥ 4, 2|x| ≤ |y| and |y| ≤ B for the field conditions.

[ShortcutDelayTrim](../FrozenCGMT/Attention/ShortcutDelayTrim.lean) proves the angle decomposition and row count after trimming. cap_decomposition controls the transverse part by 2σ times the student norm when no replacement direction exists. FieldBound.trim preserves half the mass of any patch under an explicit energy condition.

[ShortcutDelayCaps](../FrozenCGMT/Attention/ShortcutDelayCaps.lean) proves the cap and small-norm counts. FieldBound.cap_many uses the nonempty open patch with teacher sum below one in magnitude and teacher difference in (A,A+1). FieldBound.small_many uses the asymmetric patch.

[ShortcutDelayPlan](../FrozenCGMT/Attention/ShortcutDelayPlan.lean) combines all three responsiveness cases. response_plan supplies common constants. ResponsePlan.responds proves the uniform deterministic result given sample counts and the separated net at a specified radius.

[ShortcutDelaySeries](../FrozenCGMT/Attention/ShortcutDelaySeries.lean) proves simultaneous covering at all integer radii. The strengthened separated_net error exp(−Zn/10) sums to at most exp(−n)/(1−exp(−1)) over all positive integers for the chosen quadratic exponents. ResponsePlan.gaussian_nets removes the radius cutoff.

[ShortcutDelayResponsive](../FrozenCGMT/Attention/ShortcutDelayResponsive.lean) proves the full Gaussian responsiveness estimate without a radius cutoff. gaussian_responsive quantifies over every real R ≥ 1, all states of norm ≤ R and either gate, using the exact Gram weights and any fixed orthogonal shift of norm at most one.

[ShortcutDelayMatrix](../FrozenCGMT/Attention/ShortcutDelayMatrix.lean) proves exact row and column replacement laws. replace_row_law and replace_column_law preserve the unscaled standard Gaussian law on maps to the Euclidean row space. They reuse the rank-one replacements from Section 6.

[ShortcutDelayAxis](../FrozenCGMT/Attention/ShortcutDelayAxis.lean) proves the projection update including redundant queries. unseen_enlarge removes the normalised new component. unseen_distance and fresh_dot identify its coefficient with the exact distance to the past.

[ShortcutDelayBlock](../FrozenCGMT/Attention/ShortcutDelayBlock.lean) proves both unknown-block recursions. block_column and block_row update the unobserved block. column_answer and row_answer compute the new query answers, and revealed_transpose places the predictable term in the prescribed low-dimensional space.

[ShortcutDelaySlice](../FrozenCGMT/Attention/ShortcutDelaySlice.lean) proves the probability recursions for adaptive queries. block_column_risk and block_row_risk use slice_except to allow nonmeasurable exceptional sets of fresh answers while keeping the target event measurable.

[ShortcutDelayHistory](../FrozenCGMT/Attention/ShortcutDelayHistory.lean) proves the adaptive-query probability reduction. adaptive_bound reduces an unconditional event bound to the same bound on each fixed Past. Past.next preserves the earlier trajectory and exact history span and adds at most one score dimension.

[ShortcutDelayTangent](../FrozenCGMT/Attention/ShortcutDelayTangent.lean) proves the Gaussian orthogonal split and restriction geometry. split_bound integrates uniform bounds on translated subspaces. tangent_rank and tangent_norm control the supported directions invisible to earlier score queries.

[ShortcutDelaySliceScores](../FrozenCGMT/Attention/ShortcutDelaySliceScores.lean) proves the fixed-subset logistic probability bound. exposed_slab gives exp(−7n) for either projected score under the derivative, field, dimension and sparse lower bounds. exposed_support preserves the complementary coordinates exactly.

[ShortcutDelaySelect](../FrozenCGMT/Attention/ShortcutDelaySelect.lean) proves the adaptive row union bound. score_union chooses a common derivative and floor(βn) retained rows, proves measurability, and pays for all choices to obtain exp(−5n).

[ShortcutDelayChannels](../FrozenCGMT/Attention/ShortcutDelayChannels.lean) proves the rotated token identities. pair_read, sum_read and diff_read compute both channels. diff_restrict verifies that the difference transpose coincides with the sparse adjoint on supported vectors.

[ShortcutDelayGradient](../FrozenCGMT/Attention/ShortcutDelayGradient.lean) identifies the true logistic update with a QueryRun. channel_grad and channel_update give the exact normalized empirical gradient. logisticRun verifies the adaptive query conditions for every fixed sequence of shifts.

[ShortcutDelayKnown](../FrozenCGMT/Attention/ShortcutDelayKnown.lean) proves the conditional projection identity. known_rank and known_transpose give a subspace fixed before the column query. projected_update isolates the projected difference score and fresh Gaussian innovation.

[ShortcutDelayInnovation](../FrozenCGMT/Attention/ShortcutDelayInnovation.lean) proves the conditional row-query probability bound. innovation_risk uses n ≤ 9d and dim W ≤ d/2 to bound a failed empirical displacement by exp(−5d) whenever at least one projected score exceeds its cutoff.

[ShortcutDelayColumn](../FrozenCGMT/Attention/ShortcutDelayColumn.lean) proves the fixed-history failure bound. fixed_risk combines both conditional estimates, giving exp(−5n)+exp(−5d) for positive novelty and responsive rows, with no conditioning on future data.

[ShortcutDelayTrial](../FrozenCGMT/Attention/ShortcutDelayTrial.lean) proves the per-time adaptive trajectory bound. trial_risk integrates all past queries for each fixed difference array admitting a sparse witness. It covers zero novelty and unrestricted radius with rate 60+3200 C²/β and time t ≤ βd/100.

[ShortcutDelayBorel](../FrozenCGMT/Attention/ShortcutDelayBorel.lean) establishes measurability of the per-step violation. history_measurable handles changing ranks through the recursive projection formula. trial_measurable includes radius, derivative selection and the strict novelty test.

[ShortcutDelayRotation](../FrozenCGMT/Attention/ShortcutDelayRotation.lean) transfers the trajectory estimate to the original sample law. channelPairs_law proves the orthogonal rotation by duality. sample_trial_risk integrates over the difference rows using a witness on each nonempty measurable slice.

[ShortcutDelayPaths](../FrozenCGMT/Attention/ShortcutDelayPaths.lean) proves the uniform finite path estimate. PathTest.uniform covers every hypothetical next gate without a radius cap. path_failure pays the sparse-design failure once and at most exp(−d) for all times and binary strings.

[ShortcutDelayUniform](../FrozenCGMT/Attention/ShortcutDelayUniform.lean) completes Theorem 10.2 without a radius cutoff. gaussian_uniform gives positive constants for every deterministic start and ridge sequence. UniformFresh.accumulate gives the lower bound. gaussian_delayed_entry proves both exclusion windows for all sufficiently small positive powers. Both manuscripts now give explicit rates.

[ShortcutWitness](../FrozenCGMT/Attention/ShortcutWitness.lean) formalises passage and attracting limit tests for Proposition 9.3. BallTrace.Hit.sound proves the strict passage ranking. EndCheck.trap and EndCheck.interior turn the numerical terminal inequalities into invariance, contraction and interiority. BallTrace.Finish.sound gives convergence from a neighbourhood.

[ShortcutWitnessSwitch](../FrozenCGMT/Attention/ShortcutWitnessSwitch.lean) proves single-switch and indefinite suppression certificate rules. SingleWitness.sound combines the true switch trajectory with the passage and limit tests. TailWitness.sound holds for every switch at or after the certified index by invariance before starting the restored trace.

[ShortcutPassageInputs](../FrozenCGMT/Attention/ShortcutPassageInputs.lean) defines the four exact binary64 designs and verifies the initial enclosure. passage_rounding proves the 10⁻¹⁸ start bound using tenth powers. passage_tokens verifies the factor of two. The external exporter code/p7_passage_lean.py checks the archived digests and dyadic values for every coordinate.

[ShortcutCaptureTable](../FrozenCGMT/Attention/ShortcutCaptureTable.lean) states Proposition 9.3 with the archived designs and reduces it to trace checks. CaptureChecks.table uses nine single traces and four paired tail traces. CaptureChecks.outcomes retains the sharper off-ball indices. The trace hypotheses remain unproved.

[ShortcutStripKernel](../FrozenCGMT/Attention/ShortcutStripKernel.lean) proves the local analytic quadrature kernel. mesh_unique isolates the sole pole in a mesh rectangle. mesh_analytic removes it via the quotient of divided differences, avoiding a residue assumption.

[ShortcutStripEdges](../FrozenCGMT/Attention/ShortcutStripEdges.lean) bounds the quadrature kernel on all four edges. mesh_edge gives the same weight on both vertical edges. mesh_lower and mesh_upper give absolute horizontal errors of at most 2·10⁻¹¹ when the integrand is bounded by 10⁶.

[ShortcutStripRect](../FrozenCGMT/Attention/ShortcutStripRect.lean) proves the corrected one-cell quadrature error. mesh_balance uses Cauchy–Goursat twice. mesh_panel gives error 4·10⁻¹¹/64 including the vertical connector difference.

[ShortcutStripSum](../FrozenCGMT/Attention/ShortcutStripSum.lean) proves the one-dimensional trapezoidal error. MeshControl.quadrature sums all 641 panels, bounds the connectors and trims the half-mesh extensions for absolute error at most 5·10⁻¹⁰.

[ShortcutStripReal](../FrozenCGMT/Attention/ShortcutStripReal.lean) proves the product quadrature and tail estimate. MeshSlices.total gives absolute error below 5·10⁻⁸ after scaling by any coefficient of magnitude at most four. The hypotheses are a real envelope and the two families of analytic slices.

[ShortcutStripPair](../FrozenCGMT/Attention/ShortcutStripPair.lean) checks the logistic rectangle and Gaussian density bounds. StripPair.teacher and StripPair.student keep the imaginary logits in the safe half-plane. StripPair.edge_decay bounds the complexified density beyond either endpoint.

[ShortcutStripModel](../FrozenCGMT/Attention/ShortcutStripModel.lean) discharges the analytic slice checks for all four teacher moments. StripModel.slices combines a holomorphic extension with the density. moment_slices and moment_envelopes supply both hypotheses of MeshSlices.total for the preliminary integrals.

[ShortcutStripFactors](../FrozenCGMT/Attention/ShortcutStripFactors.lean) proves the full axial quadrature error. shifted_error and semantic_error give absolute errors below 5·10⁻⁸ for gains and slopes throughout the three parameter intervals.

[ShortcutStripAverage](../FrozenCGMT/Attention/ShortcutStripAverage.lean) establishes the independent-increment transverse slice bounds. semantic_slices handles every shift of magnitude at most one. residual_slices handles residual directions at the position root.

[ShortcutStripCorrection](../FrozenCGMT/Attention/ShortcutStripCorrection.lean) proves the remaining transverse quadrature error. target_magnitude bounds all three weighted moments. position_slices, transverse_mesh and semantic_mesh complete the product quadrature bounds for all four transverse multipliers.

[ShortcutHull](../FrozenCGMT/Attention/ShortcutHull.lean) proves signed fixed-point interval arithmetic. MeshHull.Has.times bounds all four endpoint products with upward rounding for the value and its negative. Natural-number subtraction can only enlarge these bounds.

[ShortcutMeshPower](../FrozenCGMT/Attention/ShortcutMeshPower.lean) verifies interval sigmoid lookup on the logistic mesh. MeshBase.uniform bounds accumulated error through one million powers. mesh_unit certifies the teacher and density base. mesh_sig_range encloses every intermediate student sigmoid from the two endpoint bases.

[ShortcutMeshNode](../FrozenCGMT/Attention/ShortcutMeshNode.lean) proves the signed grid lookup. nodeLogit converts the shifted logit to two natural numerators. lookup_node bounds the corresponding sigmoid on every cell, including sign reversal and zero.

[ShortcutMeshWeights](../FrozenCGMT/Attention/ShortcutMeshWeights.lean) checks the actual Gaussian weights, logits and targets at the grid nodes. weightIndex_eq and meshNorm_sound account for the exact grid scaling and 2/π. meshTeacher_sound includes the affine teacher calibration.

[ShortcutMeshFold](../FrozenCGMT/Attention/ShortcutMeshFold.lean) proves the finite row aggregation rules. batch_valid converts pointwise interval proofs to endpoint-weighted sums. TeacherBatchCert.join composes adjacent verified intervals of rows.

[ShortcutMeshSum](../FrozenCGMT/Attention/ShortcutMeshSum.lean) connects weighted row sums with Gaussian integrals. mesh_total proves the factor 16384 exactly. RowCert.integral and RowCert.scaled include quadrature and both tails with the correct sign for the external multiplier.

[ShortcutMeshAxis](../FrozenCGMT/Attention/ShortcutMeshAxis.lean) proves the interval evaluator for student gains and slopes. axis_batch verifies the two weighted sums for every q covered by the cell under MeshInputs. AxisBatchCert.join combines adjacent blocks.

[ShortcutMeshVerify](../FrozenCGMT/Attention/ShortcutMeshVerify.lean) proves the numerical cell verification rule. base_checked uses the degree-seven Taylor approximation. AxisBatchCert.cell combines checked integer totals with analytic error estimates, returning simultaneous bounds on the full interval.

[ShortcutAxisCover](../FrozenCGMT/Attention/ShortcutAxisCover.lean) assembles closed axial cells and signed endpoints. AxisCell.range and AxisRange.join retain both columns of the appendix table. AxisRange.checks derives the hypotheses of the root argument.

[ShortcutMeshTest](../FrozenCGMT/Attention/ShortcutMeshTest.lean) verifies the four transverse grid integrands. AxisBox.Valid.tests includes the moment correction for the distinguished positional direction and both semantic shift choices.

[ShortcutTestSum](../FrozenCGMT/Attention/ShortcutTestSum.lean) proves transverse cell assembly. TestBatchCert.cell intersects each gain enclosure with the allowed ridge range using the fixed point equation. TestRange.join covers all roots across cell boundaries.

[ShortcutBeforeSwitch](../FrozenCGMT/Attention/ShortcutBeforeSwitch.lean) proves the empirical comparison after Theorem 8.1. gaussian_before_switch covers every K at least floor(k p log d), for each fixed k greater than 19.3. It proves a strict pre-switch passage with teacher margin 0.03.

[ShortcutRadiusExit](../FrozenCGMT/Attention/ShortcutRadiusExit.lean) proves the population estimates at first Euclidean passage. logistic_radius_band obtains the signed coordinates, residual estimate and both losing-coordinate bounds at the first passage through each sufficiently small Euclidean radius.

[ShortcutClockGap](../FrozenCGMT/Attention/ShortcutClockGap.lean) proves the population comparison under BasinData. logistic_clock_lower gives the strict lower bound 20.49. population_after_switch gives strict post-restoration first passage with relative margin one half, and convergence for every nonnegative coefficient below logisticCritical.

[ShortcutMeshCheck](../FrozenCGMT/Attention/ShortcutMeshCheck.lean) checks the complete preliminary grid. mesh_teacher_verified recomputes all four weighted sums on 641 by 641 grid points. The hints are reproducible using code/p7_mesh_check.py.

[ShortcutMeshInputs](../FrozenCGMT/Attention/ShortcutMeshInputs.lean) proves all preliminary moment intervals. verified_inputs applies the analytic quadrature error and the checked grid totals for mean, XX, XY and YY.

[ShortcutTubeSlope](../FrozenCGMT/Attention/ShortcutTubeSlope.lean) bounds the logit derivatives for the tube test. tube_slope_bounds and tube_variation give the 0.1625 and 0.2 constants for any target in the unit interval.

[ShortcutTubeField](../FrozenCGMT/Attention/ShortcutTubeField.lean) proves the field Hessian variation estimate. tube_row_gap uses only the two endpoint gradient bounds and retains the coefficient 1.21875. gradient_cap_ball supplies those bounds from the centre.

[ShortcutTubeOperator](../FrozenCGMT/Attention/ShortcutTubeOperator.lean) proves the local operator variation bound. TubeDesign.operator_gap gives 4 M S (0.2 A³ + 1.21875 A) with arbitrary pair and stack bounds. TubeDesign.passage_step supplies the local derivative condition of the numerical test from the design and centre inequalities.

[ShortcutOpenRank](../FrozenCGMT/Attention/ShortcutOpenRank.lean) proves perturbation stability for restored limits. StableRank.uniform combines a strict off sink with the open restored basin and finitely many early durations to preserve the same tail index in a whole neighbourhood.

[ShortcutOpenWitness](../FrozenCGMT/Attention/ShortcutOpenWitness.lean) derives the open positive-probability conclusion from CaptureChecks. CaptureChecks.open_positive preserves exact first-passage indices, both rankings and the earlier uniform tail cutoffs jointly for each array, recomputing all teacher and design quantities.

[ShortcutPassageRows](../FrozenCGMT/Attention/ShortcutPassageRows.lean) loads each hexadecimal passage row as an exact integer. passageWord extracts a 64-bit coordinate directly. Round-trip comparison of all 524288 words agreed with the four input files. The row parser constructs the input definitions only and produces no proofs.

[ShortcutPassageWord](../FrozenCGMT/Attention/ShortcutPassageWord.lean) proves the exact integer scaling rule for input words. token_int_eq scales the sign and significand at exponent 72 under the checked exponent condition, with no rounding. word_shift_bound supplies the integer range.

[ShortcutPassageNorm](../FrozenCGMT/Attention/ShortcutPassageNorm.lean) reduces the row and Gram-weight bounds to integer sums. PassageBounds.design proves squared token norms at most 50 and Gram weights at most 25/32 from a single Boolean test per pair.

[ShortcutPack](../FrozenCGMT/Attention/ShortcutPack.lean) proves simultaneous integer dot products by digit extraction. pack_table_entry requires only nonnegative input bounds, sufficient digit space and verified packed rows. It handles arbitrary matrix dimensions.

[ShortcutPassageCheck](../FrozenCGMT/Attention/ShortcutPassageCheck.lean) certifies all 2048 training pairs. passage_bounds proves every exponent check and both squared-norm bounds by kernel reduction. PassageBounds.design now gives the actual unshifted row and Gram-weight inequalities for all seeds.

[ShortcutPackedRows](../FrozenCGMT/Attention/ShortcutPackedRows.lean) defines a checked packed-row cache. cache_test reduces each cache equality to kernel arithmetic. The generated hints use 164 bits per coordinate.

[ShortcutGramInteger](../FrozenCGMT/Attention/ShortcutGramInteger.lean) proves the packed Gram entry and row sum formulas. CacheBatch.gram uses exact base-2^164 columns, removes both coordinate biases, and derives the absolute row sum bound 1280 from gramTest.

[ShortcutCacheCheck](../FrozenCGMT/Attention/ShortcutCacheCheck.lean) verifies the complete packed-row cache. cache_verified links all 4096 candidate rows to the original scaled integer words by kernel reduction.

[ShortcutGramStack](../FrozenCGMT/Attention/ShortcutGramStack.lean) bounds the token stack via absolute Gram row sums. GramChecks.stack gives a sum-of-squares constant of 1280, using symmetry and the row sum test. It requires no floating point factorisation.

[ShortcutPassageDesign](../FrozenCGMT/Attention/ShortcutPassageDesign.lean) extends the design bounds to every shift of norm at most one. GramChecks.tube obtains M = 12 and S = 9 from the four sets of exact Gram row checks.

[ShortcutTubeFactor](../FrozenCGMT/Attention/ShortcutTubeFactor.lean) certifies the two-sided factorisation rule. tube_factor_derivative gives slack 5.2 × 10⁻⁷ assuming the two residual bounds and the quadratic form error. It requires no assumption on how the proposed factors were found.

[ShortcutTubeBlocks](../FrozenCGMT/Attention/ShortcutTubeBlocks.lean) checks the field Hessian blocks and update formula. TubeDesign.block_error bounds the change in the Jacobian quadratic form by 4 S e times the squared norm when every block entry changes by at most e. tube_update proves the vector update with coefficient 1/256.

[ShortcutGramCheck](../FrozenCGMT/Attention/ShortcutGramCheck.lean) verifies all 512 Gram rows for the four designs. gram_verified bounds every absolute row sum by 1280 using exact integer matrix products.

[ShortcutPassageStep](../FrozenCGMT/Attention/ShortcutPassageStep.lean) discharges the design hypotheses for all shifts of norm at most one. PassageStep.sound supplies StepTest from centre errors, field caps, approximate blocks and two residual factors. No design bound remains external.

[ShortcutEntryCurvature](../FrozenCGMT/Attention/ShortcutEntryCurvature.lean) generalises the derivative estimate for the entry test after 10.3. EntryDesign.operator_gap uses arbitrary absolute Gram bounds and Euclidean caps at the centre. The radius need only satisfy 2.5 M R ≤ 1.

[ShortcutAxisMLeft](../FrozenCGMT/Attention/ShortcutAxisMLeft.lean) checks the left positional endpoint. mesh_M_left applied to verified_inputs gives the signed value and derivative at 0.077687. The other student bounds are external.

[ShortcutEntryTest](../FrozenCGMT/Attention/ShortcutEntryTest.lean) proves the sufficient contraction test. EntryDesign.entry_test accepts non-strict displacement and arbitrary positive upper bounds.

## Entry test after 10.3

[ShortcutEntryLimit](../FrozenCGMT/Attention/ShortcutEntryLimit.lean) proves EntryDesign.caps, EntryDesign.eventual, entry_scaled, entry_small_step, entry_scales and EntryDesign.scaled. A fixed positive gap lower bound gives a common eventual radius on any converging sequence to a strict sink with that gap. The dimension estimates follow by taking L equal to the square root of dimension and T equal to L or one. EntryDesign.entry allows equality in the displacement test.
