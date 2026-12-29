# Paper V review

[Paper PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf) · [Scripts](https://github.com/DBosch0/Papers/tree/main/paper5/python) · [Results](https://github.com/DBosch0/Papers/tree/main/paper5/results)

The [statement index](statement-index.md#paper-v) links the 41 labelled theorems, propositions, lemmas and corollaries to primary declarations. The [claim map](paper5.md) gives the additional proofs needed for individual parts. The cited array fact is proved by `Cascade.syncPos`. The two convexity hypotheses are definitions. They have to be verified where they are used.

## Where the assumptions matter

| Passage | Scope of the proof | Lean declarations in `GaussianComparison.Cascade` |
|---|---|---|
| Soft minimum and shells | The atom bound uses one constant across sizes. Comparison on general compact sets uses finite approximations and extra rows. | `lem_exchange_lim`, `lem_compact_shells_b` |
| Transport | The velocities can be indefinite. The general thermal bound uses field increments. One admissible sequence with vanishing errors and the required scaled integral sign suffices. | `lem_skew_vanish_general`, `averaged_path`, `kernel_nonpos_iff` |
| Coupled landscapes | Hold the inner endpoint fixed and apply the Jensen bound once to the full mixture. Uniform convex approximation within ζ costs at most 2ζ. The overlap error remains. | `mixed_selector`, `upper_brouwer_jensen`, `jensen_of_approx` |
| High temperature | Concentration uses transitivity and an outer-independent convex loss. A zero Gram trace forces the overlap to vanish. Stiefel convexity enters through a uniform approximation at fixed depth. | `thm_conc_k_explicit`, `prop_stiefel_cvx_a`, `prop_stiefel_cvx_b`, `thm_highT_b` |
| Finite products | Convex Lipschitz losses with the quadratic support condition and almost everywhere gradient bound suffice for existence. Part (b) keeps the smooth hypotheses. The approximation is uniform in type for each fixed depth. | `c11_hypotheses`, `hj_slice_semiconcave`, `thm_matrix_hj_slice_b` |
| Type sums | The lower estimate holds for every positive log-sum parameter. The paper chooses the parameter for the sharper rate. Convergence alone follows with the simpler inverse square-root choice. | `FFG_ge_lip`, `FFG_le`, `tendsto_errL` |
| All temperatures | Each outer point has a locally Lipschitz landscape with the gradient bound almost everywhere. The bound at the origin is uniform over the outer set at each size. The varying-shell version needs uniform trace caps. | `thm_lowerall_k`, `thm_lowerall_k_unif` |
| Cavity and stationarity | The six appendix lemmas use several estimates each. The tolerance constant precedes depth and test list. The threshold in size may depend on both. An upper witness must give the limsup inequality as well as stationarity. | `Cav.main_inc`, `typeAllB_explicit`, `near_type_limit`, `near_type_defect` |
| Ground states | Full support identifies the ground state on the original finite alphabet. Existence can use a sequence of inverse temperatures or a sequence of finer compact-set nets with common limits across size sequences. | `sum_on_support`, `FFG_exchange`, `ground_sequence`, `compact_net_sequence` |
| Hypercube and AMP | The formula includes mean-square convergence. The almost sure AMP claims use strictly increasing column counts. No independence across sizes is needed. The expectation bound allows arbitrary admissible size sequences. | `thm_cubelimit`, `lem_ampse`, `prop_ampcube` |

## Limits of the review

General coupled convexity remains open. The manuscript deduces fixed-type convexity for finite alphabets from equation (1.3) and Theorem 1.1 of [Boursier, Chen, Ho, Issa and Mourrat](https://arxiv.org/pdf/2610.18744v2). Lean proves fixed-type convexity for at most two points and retains the hypothesis for larger alphabets. The five remarks listed in the [claim map](paper5.md), numerical tables, searches and continuum AMP calculation are outside the numbered proof audit. The comparison of the three-level search with the AMP estimates and the suggestion of near optimality depend on numerical work. The analytical bounds do not use those estimates.

## Fixed-type convexity

All names below are in `GaussianComparison.Cascade.FixedLaw`. The target is `HypCtype V μ` under `FinSet V μ` and `UnitV V`. This asks for convexity in the path at each interior type. The coupled convexity hypothesis is separate.

* `single_value` identifies the one-point value with a linear path integral. `small_alphabet` combines this with the existing two-point proof.
* `change_law` gives `gnu V μ ν q = gnu V ν ν q + KLd ν μ`. The entropy term is independent of the path. Thus `of_self` reduces the problem to the reference law used in (1.3). `of_strict_grids` reduces the path question to chords on finite grids with positive definite increments.
* `log_partition_second` splits the second derivative into the variance of the velocity and the mean acceleration. `acceleration` integrates the Gaussian term for fixed weights when the factor and its first two derivatives satisfy the stated matrix identity. `curvature_bound` proves the pointwise softmax estimate from Section 5.
* `weighted_gap` proves the Hilbert space implication used in Appendix A. `secondTest_of_operator` gives a field direction with nonnegative second variation if the generator identities, kernel condition, curvature estimate and integrated second derivative formula hold. `expected_leaf` averages a correction over leaf translations when the expected variance is invariant.
* `Approx.chord` tests the second difference at a maximising field. `of_pointwise` passes to the limit given pointwise pressure convergence, a field Lipschitz bound and a uniform upper bound on the negative pressure at normalised maximisers.

### What remains

1. Construct the weighted space and generator for the Gaussian coordinates and cascade marks. Prove the integration by parts and commutator identities and show that every vector orthogonal to the generator range is constant in those coordinates. The pointwise curvature estimate alone does not prove this kernel statement.
2. Construct symmetric finite approximations. Check the covariance factor identity, justify differentiation under the integral and prove the leaf invariance needed for a common field correction.
3. Verify the field bounds, attainment, continuity and convergence to `psiStep` for those approximations. Apply `of_pointwise` and supply the resulting proof to `cor_matrix_compact_ab`, `cor_matrix_compact_c_lim` and `cor_matrix_gramshell_lim` in [ProductCor](../GaussianComparison/Cascade/ProductCor.lean).

## Reproduce the checks

Run from the Lean directory.

```sh
lake build
lake lean scratch/Axioms.lean > /tmp/paper5-axioms.log
python3 scratch/check_paper5.py /tmp/paper5-axioms.log
```

The review run covered 151 distinct mapped declarations and 7,205 axiom reports across the project. The script checks links, coverage and the axiom allowlist. Comparing quantifiers, normalisations and proof arguments with the manuscript requires mathematical review.
