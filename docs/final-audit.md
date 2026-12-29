# Papers I–V · Statement audit and resolutions

See the [subsequent hypothesis reductions](assumption-audit.md) and the [Paper III rewrite audit](../../notes/paper3-rewrite.md) for the six results added to the index since this review. The original inventory covers 187 theorem, proposition, lemma and corollary environments. The [declaration index](statement-index.md) includes one extra Paper II remark labelled `lem:offshell`. The distinct off-shell theorem is included here.

## Resolution record

All 12 differences and 13 unresolved transfers from the earlier review are addressed below. The item numbers refer to source order within each paper. The assessment records what changed, including the scope of each correction. This is a manual mathematical comparison supported by Lean checks. Neither the inventory nor the axiom audit verifies that every informal phrase has a unique formal interpretation.

| Paper | Statements | Earlier differences | Earlier transfers | Addressed |
|---|---:|---:|---:|---:|
| I | 46 | 4 | 2 | 6 |
| II | 17 | 0 | 1 | 1 |
| III | 60 | 3 | 10 | 13 |
| IV | 23 | 5 | 0 | 5 |
| V | 41 | 0 | 0 | 0 |
| **Total** | **187** | **12** | **13** | **25** |

### I · Dynamics

- **1.12–13, 1.20.** The joint test classes now explicitly require Borel measurability. [JointQuadratic](../FrozenCGMT/W2/JointQuadratic.lean) treats joint Borel tests continuous almost everywhere with at most quadratic growth. Control of the loss derivative alone cannot control labels retained in those tests. For example, a loss independent of a Cauchy label can have zero derivative at zero while the label has infinite second moment. The non-Gaussian extension now distinguishes these cases.
- **1.28, 1.30.** The paper uses the [paired source functional](../FrozenCGMT/BEN/PrincipleStrict.lean#L46). The two pairings vanish on the forced flow, so its saddle value remains zero. Sources on just the dual variables define a different optimization problem. The [Galerkin proof](../FrozenCGMT/BEN/PicardGlobal.lean#L454) bounds the normalized initial field and forcing derivative energies. The paper includes the corresponding H¹ norms and explains the trace and flow estimates. Scaling a forcing with positive projection error rules out a source-independent constant.
- **1.36.** [VarDiff](../FrozenCGMT/Annealed/VarDiff.lean) derives pseudo-Lipschitz growth by the mean value theorem. The smooth approximations have a common gradient bound and a quadratic envelope. Dominated convergence for first and second moments transfers the variance rate without assuming the gradient is continuous.

### II · Static comparison

- **2.9.** [RandomCrossing](../FrozenCGMT/Static/RandomCrossing.lean#L142) bounds the spacing density by a finite sum of inverse square roots of affine variances. At least one endpoint variance of each pair is positive. Each term therefore has an integrable bound at both ends, independent of the landscape. The paper gives the same argument. [SpacingCriterion](../FrozenCGMT/Static/SpacingCriterion.lean) identifies the limit of the actual small-gap probability divided by the gap threshold. It derives the fixed-landscape bound by taking a point mass. The sequence conclusion requires the product of the covariance bound and the integrated density to tend to zero. A growing typical spacing alone does not imply this, since a fixed fraction of the probability can remain near zero.

### III · Limits

- **3.1, 3.17, 3.27.** [ProcessLaw](../FrozenCGMT/Limit/ProcessLaw.lean) proves the joint law of two arbitrary right matrices as a linear image of Gaussian noise. Vanishing cross-row covariances yield independence. [FiniteRank](../FrozenCGMT/Limit/FiniteRank.lean#L1353) now indexes the origin value by size. [Cube](../FrozenCGMT/Limit/Cube.lean#L2701) proves attainment at a positive finite tilt for every positive aspect ratio and derives the critical equations.
- **3.25, 3.30–34.** The [standing convention](../../papers/paper3/paper3.tex#L219) conditions Gaussian computations on the independent landscape. Both expectations in the lifted inequality, the transport endpoints, the speed and the characteristic now explicitly use that convention. In particular these results do not identify an averaged characteristic. The expectation of a ratio need not equal the ratio of expectations.
- **3.36.** [Transport](../FrozenCGMT/Limit/Transport.lean#L3689) proves a right derivative on any feasible segment from a semidefinite matrix and a two-sided derivative when both directions are feasible. Positive definiteness recovers all symmetric directions. At zero, a negative definite increment need not define a covariance.
- **3.44, 3.53.** [HierLandscape](../FrozenCGMT/Limit/HierLandscape.lean#L221) proves the sign consequence from an averaged sign and integrates the endpoint identity term by term using bounded replica tests. Coincident indices are included.
- **3.60.** [HierAdUp](../FrozenCGMT/Limit/HierAdUp.lean#L563) treats meshes converging to any admissible d, including fixed meshes. A covariance limsup upper bound c contributes κc/2 and the mesh contributes 2d. At coincident levels the zero-variance integral gives the closed formula. [AdaptivePath](../FrozenCGMT/Limit/AdaptivePath.lean#L39) constructs a measurable family of continuous rates satisfying self-consistency on every shell code at all times. The proof uses the squared conditional barycentre, compactness of the primitives and a measurable selection from compact fixed point sets. [AdaptiveLimits](../FrozenCGMT/Limit/AdaptiveLimits.lean) derives the entropy condition for constant meshes, passes to d ↓ 0 and λ ↓ κ, and takes the infimum over nonnegative tilts. The sign condition on the integrated covariance is used only to drop the remainder.

### IV · Attention

- **4.1.** [Model](../FrozenCGMT/Attention/Model.lean#L472) now takes size assumptions alone. Orthogonality is still part of the later model.
- **4.5, 4.23.** [RotInv](../FrozenCGMT/Attention/RotInv.lean#L530) encodes conditional uniformity by invariance of the joint law under measurable orthogonal transformations fixing the input. The paper explains transitivity on each nondegenerate fiber. The identity matrix gives a zero residual. A positive definite limiting Gram matrix also permits finite-size singularities. The paper guards both normalizations and specifies values on the exceptional events.
- **4.13, 4.14.** [Jump](../FrozenCGMT/Attention/Jump.lean#L3487) uses a positive jump parameter and tests every pair meeting the value bound at the specified overlaps and variance. A stochastic matrix with zero diagonal and ω = 3/4 makes the parameter negative. The reciprocal threshold then fails to imply the jump condition. The revised corollary distinguishes the universal test from sampled evidence.

### V · Cascades

No changes were needed for this set of findings. The named convexity hypotheses remain where the paper assumes them. The AMP comparison uses the continuous-test characterization of W₂ convergence in finite dimensions.

## Verification

After the [hypothesis reductions](assumption-audit.md), the full `lake build` passed with 19,931 jobs. All 4,194 axiom reports for 4,192 distinct declarations used only subsets of `propext`, `Classical.choice` and `Quot.sound`. All five manuscripts compiled with latexmk. The statement index was checked for matching labels and declaration locations. The original 25 findings below record the earlier comparison.

## Reading the inventory

**Addressed** marks the 25 reviewed items. **Direct** indicates a close or stronger statement. **Split** indicates multiple results or a specialization. The links give one entry point and the corresponding map with companion results. Numerical evidence, conjectures, remarks, alternative proofs and unlabelled discussion are outside this inventory.

## Paper I · 46 statements

| ID | Statement | Lean entry point | Assessment | Comparison |
|---|---|---|---|---|
| 1.1 | [`lem:structure`](../../papers/paper1/paper1_dynamics.tex#L259) | [`gram_blocks`](../FrozenCGMT/Structure.lean#L53) [map](paper1.md#L61) | Split | Gram blocks and their symmetries are separate identities. |
| 1.2 | [`lem:stein`](../../papers/paper1/paper1_dynamics.tex#L506) | [`sylvester_existsUnique`](../FrozenCGMT/Sylvester.lean#L79) [map](paper1.md#L95) | Split | Existence and uniqueness use the Sylvester equation formulation. |
| 1.3 | [`lem:signs`](../../papers/paper1/paper1_dynamics.tex#L547) | [`inv_minBlock_pos`](../FrozenCGMT/BlockDefinite.lean#L105) [map](paper1.md#L55) | Split | The minimum and maximum blocks have separate inverse sign bounds. |
| 1.4 | [`prop:fp-exist`](../../papers/paper1/paper1_dynamics.tex#L584) | [`fp_exist_rows`](../FrozenCGMT/Frozen/FPExist.lean#L1447) [map](paper1.md#L102) | Split | Row existence and the a priori estimates for any solution use separate results. |
| 1.5 | [`lem:B`](../../papers/paper1/paper1_dynamics.tex#L646) | [`block_norm_ge`](../FrozenCGMT/BlockDefinite.lean#L68) [map](paper1.md#L51) | Direct | Lower bound in the block norm formulation. |
| 1.6 | [`thm:blockdef`](../../papers/paper1/paper1_dynamics.tex#L686) | [`saddle_existsUnique`](../FrozenCGMT/SaddleSmooth.lean#L45) [map](paper1.md#L54) | Split | Existence, uniqueness and the quantitative bounds use the block estimates together. |
| 1.7 | [`thm:main`](../../papers/paper1/paper1_dynamics.tex#L721) | [`frozen_comparison_full`](../FrozenCGMT/Frozen/VarBound.lean#L606) [map](paper1.md#L142) | Split | Combine the comparison with the annealed estimates and both value statements. |
| 1.8 | [`cor:rowlaw`](../../papers/paper1/paper1_dynamics.tex#L736) | [`rowlaw_L_rows`](../FrozenCGMT/Frozen/RowMain.lean#L307) [map](paper1.md#L151) | Split | Left and right row identifications are separate. |
| 1.9 | [`cor:fp-unique`](../../papers/paper1/paper1_dynamics.tex#L769) | [`fp_unique`](../FrozenCGMT/FixedPoint.lean#L23) [map](paper1.md#L98) | Split | Use uniqueness from the fixed point equations as well as abstract uniqueness. |
| 1.10 | [`thm:obs`](../../papers/paper1/paper1_dynamics.tex#L801) | [`obs_paper`](../FrozenCGMT/Annealed/Paper.lean#L272) [map](paper1.md#L167) | Split | Use both sides of the observable comparison and the variance estimates. |
| 1.11 | [`cor:obs-smooth`](../../papers/paper1/paper1_dynamics.tex#L818) | [`obs_smooth_paper`](../FrozenCGMT/Annealed/Paper.lean#L313) [map](paper1.md#L167) | Split | Smooth mean rates specialize the observable estimates. |
| 1.12 | [`thm:obs-w2`](../../papers/paper1/paper1_dynamics.tex#L871) | [`seq_joint_w2`](../FrozenCGMT/W2/JointW2.lean#L223) [map](paper1.md#L183) | Addressed | **Transfer.** Borel tests on the joint space now explicit. The sequence, test and rate estimates are separate. |
| 1.13 | [`cor:chaos`](../../papers/paper1/paper1_dynamics.tex#L898) | [`seq_chaosJLR_quadratic`](../FrozenCGMT/W2/JointQuadratic.lean#L101) [map](paper1.md#L193) | Addressed | **Transfer.** Borel tests now explicit. The joint almost everywhere continuous result includes quadratic growth on both sides. |
| 1.14 | [`lem:deriv`](../../papers/paper1/paper1_dynamics.tex#L1000) | [`saddle_contDiff`](../FrozenCGMT/SaddleSmooth.lean#L68) [map](paper1.md#L54) | Split | Smooth saddle dependence and the differentiated equations are separate. |
| 1.15 | [`prop:V`](../../papers/paper1/paper1_dynamics.tex#L1029) | [`prop_V`](../FrozenCGMT/Frozen/V.lean#L231) [map](paper1.md#L111) | Direct | Value derivative along the frozen path. |
| 1.16 | [`prop:O1`](../../papers/paper1/paper1_dynamics.tex#L1044) | [`prop_O1`](../FrozenCGMT/Frozen/O1.lean#L389) [map](paper1.md#L116) | Direct | First observable derivative formula. |
| 1.17 | [`prop:O2`](../../papers/paper1/paper1_dynamics.tex#L1058) | [`prop_O2`](../FrozenCGMT/Frozen/O2.lean#L689) [map](paper1.md#L119) | Direct | Second observable estimate. |
| 1.18 | [`lem:causal`](../../papers/paper1/paper1_dynamics.tex#L1254) | [`causal_inverse_bound`](../FrozenCGMT/Causal.lean#L57) [map](paper1.md#L207) | Split | Causal block structure and the inverse estimate are separate. |
| 1.19 | [`lem:causal-fp`](../../papers/paper1/paper1_dynamics.tex#L1274) | [`fp_unique`](../FrozenCGMT/MSR/FixedPoint.lean#L472) [map](paper1.md#L212) | Split | Use the causal population construction and uniqueness in the MSR namespace. |
| 1.20 | [`thm:nonconvex`](../../papers/paper1/paper1_dynamics.tex#L1299) | [`nonconvex_corr_full`](../FrozenCGMT/MSR/OrderCorrM.lean#L87) [map](paper1.md#L250) | Addressed | **Difference.** The moment-only extension distinguishes loss dependence from tests retaining labels. Retained labels also require finite moments. |
| 1.21 | [`lem:mask`](../../papers/paper1/paper1_dynamics.tex#L1353) | [`maskedForm_cov`](../FrozenCGMT/MaskCov.lean#L67) [map](paper1.md#L60) | Direct | Covariance for the masked Gaussian form. |
| 1.22 | [`thm:sgd`](../../papers/paper1/paper1_dynamics.tex#L1394) | [`masks_tagged`](../FrozenCGMT/MSR/TaggedMasks.lean#L178) [map](paper1.md#L224) | Split | Within-pattern symmetry and convergence of the specified pattern tuple suffice. The input caveat in 1.20 applies if its extension is imported. |
| 1.23 | [`thm:longtime`](../../papers/paper1/paper1_dynamics.tex#L1488) | [`longtime_gd`](../FrozenCGMT/MSR/LongTimeGD.lean#L583) [map](paper1.md#L271) | Split | Combine finite-time estimates with the long-time argument. |
| 1.24 | [`lem:gedge`](../../papers/paper1/paper1_dynamics.tex#L1551) | [`gedge_full`](../FrozenCGMT/Gaussian/GedgeH3.lean#L574) [map](paper1.md#L268) | Split | Uniform edge estimate uses aspect ratio and spectral bounds. |
| 1.25 | [`prop:Scrit`](../../papers/paper1/paper1_dynamics.tex#L1589) | [`longtime_gd_scrit`](../FrozenCGMT/MSR/LongTimeGD.lean#L652) [map](paper1.md#L269) | Split | Critical threshold specializes the long-time estimate. |
| 1.26 | [`prop:ben-bd`](../../papers/paper1/paper1_dynamics.tex#L1689) | [`ben_src_popHyp`](../FrozenCGMT/BEN/Shift.lean#L292) [map](paper1.md#L291) | Split | Source bounds enter the population hypotheses through the fixed-dimensional instance. |
| 1.27 | [`thm:ben-K`](../../papers/paper1/paper1_dynamics.tex#L1705) | [`ben_K_concl`](../FrozenCGMT/BEN/Full.lean#L134) [map](paper1.md#L290) | Split | Fixed-degree conclusions use the population, row and concentration packages. |
| 1.28 | [`lem:galerkin`](../../papers/paper1/paper1_dynamics.tex#L1718) | [`galerkin_rate_H1_norm_exists`](../FrozenCGMT/BEN/PicardGlobal.lean#L454) [map](paper1.md#L296) | Addressed | **Difference.** The estimate now includes both H¹ source norms and dependence on the aspect ratio. Lean controls the initial field and derivative energies. |
| 1.29 | [`thm:ben-ct`](../../papers/paper1/paper1_dynamics.tex#L1728) | [`ben_ct`](../FrozenCGMT/BEN/CtInstances.lean#L182) [map](paper1.md#L305) | Split | Continuous-time convergence uses the approximation limit. It does not supply the uniform source bound in 1.28. |
| 1.30 | [`prop:ben-principle`](../../papers/paper1/paper1_dynamics.tex#L1802) | [`ben_saddle_dom_src`](../FrozenCGMT/BEN/PrincipleDomain.lean#L292) [map](paper1.md#L286) | Addressed | **Difference.** Both formulations use paired sources and the corresponding forced flow. Their saddle value is zero. |
| 1.31 | [`prop:reg-bd`](../../papers/paper1/paper1_dynamics.tex#L1816) | [`popHypReg`](../FrozenCGMT/BEN/Reg.lean#L268) [map](paper1.md#L317) | Split | Regularized population conditions enter through the instance construction. |
| 1.32 | [`thm:reg`](../../papers/paper1/paper1_dynamics.tex#L1828) | [`reg_ct`](../FrozenCGMT/BEN/CtInstances.lean#L194) [map](paper1.md#L305) | Split | Regularized limit and fixed-degree estimates are separate. The source-uniform reading inherits 1.28. |
| 1.33 | [`lem:gfstab`](../../papers/paper1/paper1_dynamics.tex#L1846) | [`gfstab_general`](../FrozenCGMT/Convex/MonoFlow.lean#L480) [map](paper1.md#L309) | Direct | Stability estimate for the general gradient flow. |
| 1.34 | [`thm:convex`](../../papers/paper1/paper1_dynamics.tex#L1857) | [`convexGenY_a`](../FrozenCGMT/Convex/GenLossCtY.lean#L30) [map](paper1.md#L319) | Split | Separate class (a) and (b) limits with the stated label regularity. |
| 1.35 | [`lem:apriori`](../../papers/paper1/paper1_dynamics.tex#L2476) | [`apriori_ann_q`](../FrozenCGMT/General/AprioriAnnQ.lean#L38) [map](paper1.md#L129) | Split | Moment estimates and inverse controls are separate. |
| 1.36 | [`lem:var`](../../papers/paper1/paper1_dynamics.tex#L2489) | [`var_rowAvgL_diff`](../FrozenCGMT/Annealed/VarDiff.lean#L118) [map](paper1.md#L139) | Addressed | **Difference.** Differentiable tests with the stated gradient bound, on both sides, by smoothing and second-moment convergence. |
| 1.37 | [`lem:regs`](../../papers/paper1/paper1_dynamics.tex#L2524) | [`O1_integral_eq`](../FrozenCGMT/General/RegsC1.lean#L196) [map](paper1.md#L118) | Split | Continuity, interior differentiability and both integral formulas are separate. |
| 1.38 | [`lem:crossing`](../../papers/paper1/paper1_dynamics.tex#L2581) | [`lem_crossing`](../FrozenCGMT/Estimates/Expectation.lean#L579) [map](paper1.md#L133) | Direct | Crossing estimates under the observable bounds. |
| 1.39 | [`lem:firstorder`](../../papers/paper1/paper1_dynamics.tex#L2653) | [`lem_firstorder`](../FrozenCGMT/Estimates/Expectation.lean#L633) [map](paper1.md#L136) | Direct | First-order decomposition and bounds. |
| 1.40 | [`lem:psiold`](../../papers/paper1/paper1_dynamics.tex#L3320) | [`hasFDerivAt_psiOld`](../FrozenCGMT/Gaussian/GordonAux.lean#L753) [map](paper1.md#L340) | Split | The derivative is used together with the old-field estimates. |
| 1.41 | [`lem:reduction`](../../papers/paper1/paper1_dynamics.tex#L3341) | [`gordon_reduction`](../FrozenCGMT/Gaussian/GordonAux.lean#L1223) [map](paper1.md#L340) | Split | Reduction uses the Gaussian comparison form and its evaluations. |
| 1.42 | [`prop:gordon`](../../papers/paper1/paper1_dynamics.tex#L3354) | [`prop_gordon`](../FrozenCGMT/Gaussian/GordonValue.lean#L1838) [map](paper1.md#L342) | Split | Moment side conditions for the estimates come from the input hypotheses. Use the main value and variance results for the endpoint. |
| 1.43 | [`prop:ridge-bd`](../../papers/paper1/paper1_dynamics.tex#L3480) | [`ridge_hess_inv`](../FrozenCGMT/Ridge/Action.lean#L287) [map](paper1.md#L328) | Split | Ridge inverse and population bounds are separate. |
| 1.44 | [`prop:svd`](../../papers/paper1/paper1_dynamics.tex#L3496) | [`exists_svd`](../FrozenCGMT/Ridge/SVD.lean#L41) [map](paper1.md#L329) | Split | Use both aspect-ratio cases of the singular value decomposition. |
| 1.45 | [`prop:mp`](../../papers/paper1/paper1_dynamics.tex#L3506) | [`ridge_mp_all`](../FrozenCGMT/Ridge/MPIdentLow.lean#L577) [map](paper1.md#L332) | Split | Both aspect regimes are needed for the law and the atom at zero. |
| 1.46 | [`thm:ridge`](../../papers/paper1/paper1_dynamics.tex#L3533) | [`ridge_concl`](../FrozenCGMT/Ridge/Action.lean#L294) [map](paper1.md#L328) | Split | Ridge limit uses the spectral identifications and the ridge instance. |

## Paper II · 17 statements

| ID | Statement | Lean entry point | Assessment | Comparison |
|---|---|---|---|---|
| 2.1 | [`lem:cov`](../../papers/paper2/paper2_static.tex#L291) | [`lem_cov`](../FrozenCGMT/Static/Cov.lean#L115) [map](paper2.md#L145) | Direct | Covariance identity for the Gaussian fields. |
| 2.2 | [`prop:rsb`](../../papers/paper2/paper2_static.tex#L428) | [`random_interp`](../FrozenCGMT/Static/RandomBounds.lean#L18) [map](paper2.md#L131) | Split | Independent landscape averaging follows the deterministic interpolation. |
| 2.3 | [`lem:mcs`](../../papers/paper2/paper2_static.tex#L497) | [`mcs_sym`](../FrozenCGMT/Static/Shell.lean#L188) [map](paper2.md#L161) | Split | Symmetric and skew pieces are bounded separately on shells. |
| 2.4 | [`thm:rsb`](../../papers/paper2/paper2_static.tex#L538) | [`random_rsb`](../FrozenCGMT/Static/RandomLandscape.lean#L76) [map](paper2.md#L131) | Split | Random-landscape comparison uses the interpolation and endpoint evaluations. |
| 2.5 | [`cor:rsb-gap`](../../papers/paper2/paper2_static.tex#L594) | [`random_shell_bounds`](../FrozenCGMT/Static/RandomBounds.lean#L175) [map](paper2.md#L131) | Split | Shell bounds supply the two sides of the gap estimate. |
| 2.6 | [`lem:skewdec`](../../papers/paper2/paper2_static.tex#L691) | [`skewdec_law`](../FrozenCGMT/Static/SkewLaw.lean#L84) [map](paper2.md#L182) | Direct | Gram skew decomposition. |
| 2.7 | [`cor:intra`](../../papers/paper2/paper2_static.tex#L718) | [`basin_average`](../FrozenCGMT/Static/BasinAverage.lean#L8) [map](paper2.md#L110) | Split | Combine the integrated and random versions with the pointwise estimate. |
| 2.8 | [`prop:crossing`](../../papers/paper2/paper2_static.tex#L752) | [`shell_crossing`](../FrozenCGMT/Static/ShellCrossing.lean#L101) [map](paper2.md#L133) | Split | Distinct shell points suffice. The conditional form at positive density follows from thin_ratio. |
| 2.9 | [`cor:spacing`](../../papers/paper2/paper2_static.tex#L803) | [`shell_crossing`](../FrozenCGMT/Static/ShellCrossing.lean#L101) [map](paper2.md#L133) | Addressed | **Transfer.** The averaged density is integrable up to both endpoints by the pairwise Gaussian bound. The sequence version uses the product of the covariance bound and the integrated density. The scalar sign follows from random_scalar. |
| 2.10 | [`thm:panchenko`](../../papers/paper2/paper2_static.tex#L867) | [`panchenko_psd`](../FrozenCGMT/Static/SingularGG.lean#L62) [map](paper2.md#L114) | Split | Use the synchronization result together with the weak-limit and diagonal versions. |
| 2.11 | [`thm:mgordon`](../../papers/paper2/paper2_static.tex#L895) | [`thm_mgordon`](../FrozenCGMT/Static/MGordonQuant.lean#L1977) [map](paper2.md#L115) | Split | Matrix Gordon comparison uses shell and optimization steps. |
| 2.12 | [`prop:counter`](../../papers/paper2/paper2_static.tex#L1086) | [`prop_counter`](../FrozenCGMT/Static/Counter.lean#L1400) [map](paper2.md#L116) | Direct | Explicit counterexample construction. |
| 2.13 | [`thm:offshell`](../../papers/paper2/paper2_static.tex#L1123) | [`thm_offshell`](../FrozenCGMT/Static/Separated.lean#L206) [map](paper2.md#L117) | Split | Off-shell estimates and the limiting comparison use separate steps. |
| 2.14 | [`lem:gg`](../../papers/paper2/paper2_static.tex#L1812) | [`countable_gg`](../FrozenCGMT/Static/CountableGG.lean#L116) [map](paper2.md#L134) | Split | Countably many tests and their extension use the specified perturbation integrability. |
| 2.15 | [`lem:near`](../../papers/paper2/paper2_static.tex#L1880) | [`lem_near`](../FrozenCGMT/Static/Near.lean#L191) [map](paper2.md#L220) | Direct | Near-equality consequence of exchangeability. |
| 2.16 | [`lem:tourn`](../../papers/paper2/paper2_static.tex#L1924) | [`exists_transitive`](../FrozenCGMT/Static/Tournament.lean#L17) [map](paper2.md#L221) | Split | Transitive extraction is the combinatorial ingredient. |
| 2.17 | [`prop:sym`](../../papers/paper2/paper2_static.tex#L1936) | [`prop_sym`](../FrozenCGMT/Static/Panchenko.lean#L496) [map](paper2.md#L123) | Split | Combine symmetry with the extension of the overlap identities and weak-limit argument. |

## Paper III · 60 statements

| ID | Statement | Lean entry point | Assessment | Comparison |
|---|---|---|---|---|
| 3.1 | [`lem:process`](../../papers/paper3/paper3.tex#L254) | [`process_rows_gaussian`](../FrozenCGMT/Limit/ProcessLaw.lean#L15) [map](paper3.md#L116) | Addressed | **Transfer.** Joint Gaussianity, centering and independence of paired rows for arbitrary right matrices supplement the covariance and value formulas. |
| 3.2 | [`lem:mp`](../../papers/paper3/paper3.tex#L450) | [`lem_mp`](../FrozenCGMT/Limit/MP.lean#L1181) [map](paper3.md#L118) | Split | Spectral law and endpoint behavior use separate estimates. |
| 3.3 | [`prop:code`](../../papers/paper3/paper3.tex#L470) | [`prop_code`](../FrozenCGMT/Limit/PureCode.lean#L1475) [map](paper3.md#L123) | Split | Code model evaluation combines finite and limiting formulas. |
| 3.4 | [`lem:radial`](../../papers/paper3/paper3.tex#L609) | [`lem_radial`](../FrozenCGMT/Limit/Radial.lean#L1572) [map](paper3.md#L126) | Direct | Radial estimate. |
| 3.5 | [`prop:remclass`](../../papers/paper3/paper3.tex#L621) | [`prop_remclass`](../FrozenCGMT/Limit/RemClass.lean#L1570) [map](paper3.md#L127) | Direct | Remainder classification for the specified model. |
| 3.6 | [`thm:secmom`](../../papers/paper3/paper3.tex#L694) | [`thm_secmom`](../FrozenCGMT/Limit/SecMom.lean#L266) [map](paper3.md#L129) | Split | Second-moment estimate and its limiting consequences use multiple steps. |
| 3.7 | [`cor:secmom`](../../papers/paper3/paper3.tex#L724) | [`cor_secmom`](../FrozenCGMT/Limit/SecMom.lean#L399) [map](paper3.md#L130) | Direct | Second-moment criterion. |
| 3.8 | [`cor:restricted`](../../papers/paper3/paper3.tex#L745) | [`cor_restricted`](../FrozenCGMT/Limit/SecMom.lean#L678) [map](paper3.md#L132) | Direct | Restricted version of the criterion. |
| 3.9 | [`prop:fixedcode`](../../papers/paper3/paper3.tex#L776) | [`prop_fixedcode_a`](../FrozenCGMT/Limit/SecMom.lean#L1839) [map](paper3.md#L133) | Split | Fixed-code cases have separate declarations. |
| 3.10 | [`lem:qradial`](../../papers/paper3/paper3.tex#L850) | [`lem_qradial`](../FrozenCGMT/Limit/QRadial.lean#L2055) [map](paper3.md#L135) | Direct | Radial estimate at prescribed overlap. |
| 3.11 | [`thm:spectral`](../../papers/paper3/paper3.tex#L877) | [`spectral_product`](../FrozenCGMT/Limit/SpectralIII.lean#L571) [map](paper3.md#L138) | Split | Product and polar disintegrations, Gaussian SVD and the three spectral conclusions work together. |
| 3.12 | [`cor:spectral`](../../papers/paper3/paper3.tex#L897) | [`cor_spectral`](../FrozenCGMT/Limit/CorSpectral.lean#L638) [map](paper3.md#L139) | Split | Identification follows the spectral limits. |
| 3.13 | [`prop:allcodes`](../../papers/paper3/paper3.tex#L914) | [`prop_allcodes_a`](../FrozenCGMT/Limit/AllCodes.lean#L391) [map](paper3.md#L140) | Split | Separate parts for the code bounds. |
| 3.14 | [`lem:pairangle`](../../papers/paper3/paper3.tex#L945) | [`lem_pairangle`](../FrozenCGMT/Limit/PairAngle.lean#L369) [map](paper3.md#L141) | Direct | Angle estimate for a pair. |
| 3.15 | [`thm:spread`](../../papers/paper3/paper3.tex#L963) | [`thm_spread`](../FrozenCGMT/Limit/Spread.lean#L957) [map](paper3.md#L143) | Direct | Spread condition and its consequence. |
| 3.16 | [`prop:remclassq`](../../papers/paper3/paper3.tex#L986) | [`prop_remclassq`](../FrozenCGMT/Limit/RemClassQ.lean#L1249) [map](paper3.md#L136) | Direct | Overlap-dependent classification. |
| 3.17 | [`prop:finiterank`](../../papers/paper3/paper3.tex#L2403) | [`prop_finiterank`](../FrozenCGMT/Limit/FiniteRank.lean#L1353) [map](paper3.md#L137) | Addressed | **Difference.** The origin value can vary with size. The representation away from zero is unchanged. |
| 3.18 | [`lem:ranktwo`](../../papers/paper3/paper3.tex#L1003) | [`ranktwo_extended`](../FrozenCGMT/Limit/RankExtended.lean#L19) [map](paper3.md#L142) | Split | Extended version includes the empty case. |
| 3.19 | [`lem:mpinv`](../../papers/paper3/paper3.tex#L1061) | [`lem_mpinv`](../FrozenCGMT/Limit/MP.lean#L785) [map](paper3.md#L119) | Direct | Inverse spectral transform identity. |
| 3.20 | [`lem:rootrep`](../../papers/paper3/paper3.tex#L1077) | [`lem_rootrep`](../FrozenCGMT/Limit/MP.lean#L1818) [map](paper3.md#L120) | Direct | Root representation. |
| 3.21 | [`thm:twophase`](../../papers/paper3/paper3.tex#L1092) | [`thm_twophase`](../FrozenCGMT/Limit/MP.lean#L2095) [map](paper3.md#L121) | Split | Phase cases and transition use separate bounds. |
| 3.22 | [`thm:edgeub`](../../papers/paper3/paper3.tex#L1121) | [`thm_edgeub`](../FrozenCGMT/Limit/Planted.lean#L398) [map](paper3.md#L145) | Direct | Edge upper bound. |
| 3.23 | [`prop:plantedub`](../../papers/paper3/paper3.tex#L1135) | [`random_upper`](../FrozenCGMT/Limit/PlantedRandom.lean#L149) [map](paper3.md#L146) | Split | Coordinates are aligned by rotation. The random upper bound handles optimized planted codes. |
| 3.24 | [`thm:cubelm`](../../papers/paper3/paper3.tex#L1174) | [`thm_cubelm`](../FrozenCGMT/Limit/CubeLM.lean#L1548) [map](paper3.md#L148) | Direct | Cube limit in the stated regime. |
| 3.25 | [`lem:lifted1`](../../papers/paper3/paper3.tex#L1189) | [`lem_lifted1`](../FrozenCGMT/Limit/Cube.lean#L1177) [map](paper3.md#L149) | Addressed | **Transfer.** Both Gaussian expectations are conditional on the independent landscape. |
| 3.26 | [`prop:cubelift`](../../papers/paper3/paper3.tex#L1212) | [`prop_cubelift`](../FrozenCGMT/Limit/Cube.lean#L2184) [map](paper3.md#L150) | Split | Lifted cube evaluation specializes the interpolation. |
| 3.27 | [`prop:cube1rsb`](../../papers/paper3/paper3.tex#L1259) | [`cube1rsb_optimum`](../FrozenCGMT/Limit/Cube.lean#L2701) [map](paper3.md#L151) | Addressed | **Transfer.** Attainment at positive κ is proved for every positive aspect ratio, with positive lift and a vanishing derivative, hence the three critical equations and critical value. |
| 3.28 | [`prop:cubesm`](../../papers/paper3/paper3.tex#L1307) | [`prop_cubesm`](../FrozenCGMT/Limit/CubeSM.lean#L366) [map](paper3.md#L152) | Direct | Cube second-moment estimate. |
| 3.29 | [`lem:interp`](../../papers/paper3/paper3.tex#L1385) | [`lem_interp`](../FrozenCGMT/Limit/Transport.lean#L612) [map](paper3.md#L159) | Direct | Gaussian interpolation with the admissible endpoint convention. |
| 3.30 | [`prop:deriv`](../../papers/paper3/paper3.tex#L1416) | [`prop_deriv`](../FrozenCGMT/Limit/Transport.lean#L1174) [map](paper3.md#L160) | Addressed | **Transfer.** The derivative is taken with the landscape fixed, as specified by the standing convention. |
| 3.31 | [`cor:monotone`](../../papers/paper3/paper3.tex#L1428) | [`cor_monotone`](../FrozenCGMT/Limit/Transport.lean#L1631) [map](paper3.md#L161) | Addressed | **Transfer.** Conditional monotonicity includes the compact version. |
| 3.32 | [`thm:path`](../../papers/paper3/paper3.tex#L1445) | [`thm_path`](../FrozenCGMT/Limit/Transport.lean#L2468) [map](paper3.md#L162) | Addressed | **Transfer.** Both endpoints and the path integral use the same conditional expectation. |
| 3.33 | [`cor:bounds`](../../papers/paper3/paper3.tex#L1482) | [`cor_bounds`](../FrozenCGMT/Limit/Transport.lean#L2807) [map](paper3.md#L164) | Addressed | **Transfer.** The speed and sign bounds are conditional on the landscape. |
| 3.34 | [`thm:char`](../../papers/paper3/paper3.tex#L1502) | [`characteristic_iff`](../FrozenCGMT/Limit/Level.lean#L257) [map](paper3.md#L165) | Addressed | **Transfer.** The characteristic uses the ratio of conditional expectations and the necessary and sufficient conditional boundary test. |
| 3.35 | [`prop:fourpoint`](../../papers/paper3/paper3.tex#L1529) | [`prop_fourpoint`](../FrozenCGMT/Limit/Transport.lean#L4143) [map](paper3.md#L166) | Direct | Four-point criterion. |
| 3.36 | [`prop:inner`](../../papers/paper3/paper3.tex#L1570) | [`prop_inner_feasible`](../FrozenCGMT/Limit/Transport.lean#L3780) [map](paper3.md#L167) | Addressed | **Difference.** Right derivatives along feasible semidefinite rays, with the ordinary derivative for two-sided feasibility. |
| 3.37 | [`thm:sympath`](../../papers/paper3/paper3.tex#L1625) | [`thm_sympath_nosync`](../FrozenCGMT/Cascade/SymPathNS.lean#L1198) [map](paper3.md#L168) | Split | Use the synchronization-free path theorem and its hypotheses. |
| 3.38 | [`cor:kbounds`](../../papers/paper3/paper3.tex#L1662) | [`cor_kbounds_nosync_selected`](../FrozenCGMT/Cascade/NoSyncCor.lean#L418) [map](paper3.md#L454) | Split | Selected nets and limiting bounds supply the compact version. |
| 3.39 | [`prop:cone`](../../papers/paper3/paper3.tex#L1680) | [`prop_cone`](../FrozenCGMT/Limit/SymPath.lean#L2028) [map](paper3.md#L170) | Direct | Cone specialization. |
| 3.40 | [`prop:fm`](../../papers/paper3/paper3.tex#L1720) | [`prop_fm`](../FrozenCGMT/Limit/Codes.lean#L459) [map](paper3.md#L124) | Direct | Shared first-moment estimate. |
| 3.41 | [`cor:secmompos`](../../papers/paper3/paper3.tex#L1736) | [`cor_secmompos`](../FrozenCGMT/Limit/SecMom.lean#L630) [map](paper3.md#L131) | Split | Apply the second-moment condition to the shared bound. |
| 3.42 | [`prop:rotinv`](../../papers/paper3/paper3.tex#L1746) | [`prop_rotinv`](../FrozenCGMT/Limit/Codes.lean#L2711) [map](paper3.md#L125) | Split | Finite and limiting rotation-invariant results are separate. |
| 3.43 | [`thm:hierid`](../../papers/paper3/paper3.tex#L1805) | [`thm_hierid_random`](../FrozenCGMT/Limit/HierLandscape.lean#L157) [map](paper3.md#L172) | Split | Random version integrates the landscape for general grids. |
| 3.44 | [`cor:hierub`](../../papers/paper3/paper3.tex#L1831) | [`cor_hierub_random`](../FrozenCGMT/Limit/HierLandscape.lean#L222) [map](paper3.md#L173) | Addressed | **Transfer.** The sign condition is on the landscape average. No pointwise sign assumption is needed. |
| 3.45 | [`lem:hiercode`](../../papers/paper3/paper3.tex#L1845) | [`lem_hiercode_closed`](../FrozenCGMT/Limit/HierZero.lean#L35) [map](paper3.md#L174) | Split | Closed version includes vanishing variance increments. |
| 3.46 | [`thm:hiersupinf`](../../papers/paper3/paper3.tex#L1878) | [`thm_hiersupinf_closed`](../FrozenCGMT/Limit/HierZero.lean#L125) [map](paper3.md#L175) | Split | Closed formulation includes the equal-level case. |
| 3.47 | [`prop:hiercoupled`](../../papers/paper3/paper3.tex#L1916) | [`prop_hiercoupled`](../FrozenCGMT/Limit/HierCoup.lean#L688) [map](paper3.md#L176) | Direct | Shared-field functional for the coupled code. |
| 3.48 | [`prop:frozenkm`](../../papers/paper3/paper3.tex#L1999) | [`prop_frozenkm`](../FrozenCGMT/Limit/Perceptron.lean#L585) [map](paper3.md#L154) | Split | Frozen functional and entropy comparison are separate parts. The [supplementary proofs](paper3.md#zero-margin-perceptron) cover truncation conditional on bounded free energy convergence, and prove saddle existence, uniqueness and strict global minimality for 0 < α < 4/π. |
| 3.49 | [`lem:frozenred`](../../papers/paper3/paper3.tex#L2033) | [`lem_frozenred`](../FrozenCGMT/Limit/Perceptron.lean#L2481) [map](paper3.md#L155) | Direct | Frozen reduction. |
| 3.50 | [`cor:frozencap`](../../papers/paper3/paper3.tex#L2054) | [`cor_frozencap`](../FrozenCGMT/Limit/Perceptron.lean#L3067) [map](paper3.md#L156) | Split | The reduced formula gives the sign criterion. [Saddle.threshold](../FrozenCGMT/Limit/PercSaddle.lean) applies it at any saddle with zero entropy. The identification of the zero with the quoted capacity is external. |
| 3.51 | [`prop:percval`](../../papers/paper3/paper3.tex#L2069) | [`prop_percval`](../FrozenCGMT/Limit/Perceptron.lean#L5417) [map](paper3.md#L157) | Direct | Perceptron value. |
| 3.52 | [`cor:hiersign`](../../papers/paper3/paper3.tex#L2133) | [`cor_hiersign`](../FrozenCGMT/Limit/HierSign.lean#L408) [map](paper3.md#L177) | Split | Pure-code remainder sign uses the specialized net and limiting bounds. |
| 3.53 | [`prop:hierend`](../../papers/paper3/paper3.tex#L2147) | [`prop_hierend_random`](../FrozenCGMT/Limit/HierLandscape.lean#L237) [map](paper3.md#L178) | Addressed | **Transfer.** Averaged endpoint formula for measurable landscapes includes coincident outer indices. |
| 3.54 | [`cor:hierend`](../../papers/paper3/paper3.tex#L2157) | [`cor_hierend`](../FrozenCGMT/Limit/Hier.lean#L983) [map](paper3.md#L179) | Direct | Wrong-sign conclusion for the pure code. |
| 3.55 | [`prop:rootcond`](../../papers/paper3/paper3.tex#L2184) | [`prop_rootcond_b_gaussian`](../FrozenCGMT/Limit/EdgeEndpoints.lean#L50) [map](paper3.md#L183) | Split | Root conditioning and the Gaussian specialization have separate parts. |
| 3.56 | [`prop:jointrep`](../../papers/paper3/paper3.tex#L2194) | [`original_weak_gaussian`](../FrozenCGMT/Limit/EdgeEndpoints.lean#L23) [map](paper3.md#L184) | Split | Original law uses weak Gaussian representation and the companion identities. |
| 3.57 | [`prop:auxrep`](../../papers/paper3/paper3.tex#L2215) | [`auxiliary_pair`](../FrozenCGMT/Limit/ReplicaAuxiliary.lean#L77) [map](paper3.md#L185) | Split | Auxiliary pair construction and marginal identities work together. |
| 3.58 | [`prop:hierad`](../../papers/paper3/paper3.tex#L3708) | [`prop_hierad_random`](../FrozenCGMT/Limit/HierLandscape.lean#L188) [map](paper3.md#L180) | Split | Random version includes independent landscapes in the adaptive identity. |
| 3.59 | [`lem:frozen`](../../papers/paper3/paper3.tex#L3737) | [`lem_frozen_a`](../FrozenCGMT/Limit/HierSupInf.lean#L1075) [map](paper3.md#L181) | Split | Separate frozen soft minimum estimates for the two parts. |
| 3.60 | [`cor:hierad`](../../papers/paper3/paper3.tex#L3779) | [`cor_hierad_exists`](../FrozenCGMT/Limit/AdaptivePath.lean#L76) [map](paper3.md#L182) | Addressed | **Difference.** Equal levels and constant meshes are allowed. The explicit mesh cost is 2d. A measurable choice of continuous self-consistent paths exists at every finite size. Separate results take limits and optimize. |

## Paper IV · 23 statements

| ID | Statement | Lean entry point | Assessment | Comparison |
|---|---|---|---|---|
| 4.1 | [`lem:gram`](../../papers/paper4/paper4.tex#L214) | [`lem_gram`](../FrozenCGMT/Attention/Model.lean#L472) [map](paper4.md#L77) | Addressed | **Difference.** The reduction uses only sizes, with no orthogonality premise. |
| 4.2 | [`thm:lb`](../../papers/paper4/paper4.tex#L279) | [`thm_lb`](../FrozenCGMT/Attention/Uncond.lean#L235) [map](paper4.md#L79) | Direct | Closed-set lower bound. |
| 4.3 | [`prop:explicit`](../../papers/paper4/paper4.tex#L323) | [`prop_explicit`](../FrozenCGMT/Attention/Upper.lean#L497) [map](paper4.md#L80) | Split | The summability condition follows on the dimension sequence used in the paper. |
| 4.4 | [`prop:linub`](../../papers/paper4/paper4.tex#L354) | [`prop_linub`](../FrozenCGMT/Attention/LinUB.lean#L178) [map](paper4.md#L82) | Direct | Linear estimator upper bound. |
| 4.5 | [`lem:rotinv`](../../papers/paper4/paper4.tex#L373) | [`lem_rotinv`](../FrozenCGMT/Attention/RotInv.lean#L660) [map](paper4.md#L81) | Addressed | **Difference.** The paper normalizes only on the nonzero event. Lean expresses uniformity through joint invariance under measurable stabilizer rotations. |
| 4.6 | [`prop:ampub`](../../papers/paper4/paper4.tex#L412) | [`prop_ampub_bdd`](../FrozenCGMT/Attention/AmpUB.lean#L22) [map](paper4.md#L85) | Split | Finite-step bound includes the bounded measurable optimization step. |
| 4.7 | [`cor:uncond`](../../papers/paper4/paper4.tex#L444) | [`cor_uncond_full`](../FrozenCGMT/Attention/Uncond.lean#L321) [map](paper4.md#L97) | Split | Full version combines the two phase statements. |
| 4.8 | [`cor:localise`](../../papers/paper4/paper4.tex#L475) | [`cor_localise_pos`](../FrozenCGMT/Attention/Uncond.lean#L420) [map](paper4.md#L98) | Split | Both localization branches are needed. |
| 4.9 | [`lem:se-fixed`](../../papers/paper4/paper4.tex#L625) | [`lem_se_fixed`](../FrozenCGMT/Attention/SEFixed.lean#L284) [map](paper4.md#L88) | Direct | State evolution fixed points give stationarity. |
| 4.10 | [`prop:amp`](../../papers/paper4/paper4.tex#L639) | [`prop_amp`](../FrozenCGMT/Attention/SEFixed.lean#L449) [map](paper4.md#L89) | Split | Achievability uses the field law and limiting risk results. |
| 4.11 | [`thm:limit`](../../papers/paper4/paper4.tex#L662) | [`thm_limit`](../FrozenCGMT/Attention/LimitThm.lean#L204) [map](paper4.md#L95) | Split | Check all parts under their own hypotheses. Phase statements concern limiting overlap. |
| 4.12 | [`lem:jump`](../../papers/paper4/paper4.tex#L709) | [`lem_jump_a`](../FrozenCGMT/Attention/Jump.lean#L234) [map](paper4.md#L92) | Split | Separate proximal jump cases. |
| 4.13 | [`prop:noconv`](../../papers/paper4/paper4.tex#L728) | [`prop_noconv_a`](../FrozenCGMT/Attention/Jump.lean#L3172) [map](paper4.md#L93) | Addressed | **Difference.** The jump threshold explicitly requires positive a_max. |
| 4.14 | [`cor:noconv`](../../papers/paper4/paper4.tex#L753) | [`cor_noconv`](../FrozenCGMT/Attention/Jump.lean#L3487) [map](paper4.md#L94) | Addressed | **Difference.** The threshold is tested at every pair meeting the value bound there. Numerical samples apply to individual candidates. |
| 4.15 | [`thm:lbk`](../../papers/paper4/paper4.tex#L886) | [`thm_lbk`](../FrozenCGMT/Attention/LowerBoundK.lean#L309) [map](paper4.md#L102) | Direct | Multicolumn lower bound. |
| 4.16 | [`prop:linubk`](../../papers/paper4/paper4.tex#L906) | [`prop_linubk`](../FrozenCGMT/Attention/LinUB.lean#L63) [map](paper4.md#L104) | Direct | Multicolumn ridge upper bound. |
| 4.17 | [`prop:ampubk`](../../papers/paper4/paper4.tex#L923) | [`prop_ampubk_bdd`](../FrozenCGMT/Attention/AmpK.lean#L21) [map](paper4.md#L106) | Split | Multicolumn finite-step bound with bounded readout optimization. |
| 4.18 | [`lem:softprox`](../../papers/paper4/paper4.tex#L1152) | [`softProx_adm`](../FrozenCGMT/Attention/Amp.lean#L249) [map](paper4.md#L86) | Split | Boundedness and Lipschitz estimates enter admissibility. |
| 4.19 | [`lem:explore`](../../papers/paper4/paper4.tex#L1167) | [`explore`](../FrozenCGMT/Attention/Explore.lean#L289) [map](paper4.md#L87) | Split | Exploration combines the finite construction with the limiting step. |
| 4.20 | [`prop:ach`](../../papers/paper4/paper4.tex#L1190) | [`ach_riskK`](../FrozenCGMT/Attention/AchGen.lean#L189) [map](paper4.md#L87) | Split | Field-law and risk versions are needed for general achievability. |
| 4.21 | [`lem:segram`](../../papers/paper4/paper4.tex#L1220) | [`se_core`](../FrozenCGMT/Attention/SELaw.lean#L186) [map](paper4.md#L87) | Split | Gram–Schmidt recursion and state evolution law are separate. |
| 4.22 | [`lem:offshell-u`](../../papers/paper4/paper4.tex#L1447) | [`lem_offshell_u`](../FrozenCGMT/Attention/OffShellU.lean#L272) [map](paper4.md#L101) | Direct | Comparison allowing outer variables absent from the random pairing. |
| 4.23 | [`lem:rotinvk`](../../papers/paper4/paper4.tex#L1561) | [`lem_rotinvk`](../FrozenCGMT/Attention/RotInv.lean#L530) [map](paper4.md#L103) | Addressed | **Difference.** The inverse formula is on the full-rank event with a zero fallback. The uniform frame statement requires both Gram matrices nonsingular. |

## Paper V · 41 statements

| ID | Statement | Lean entry point | Assessment | Comparison |
|---|---|---|---|---|
| 5.1 | [`lem:exchange`](../../papers/paper5/paper5.tex#L265) | [`lem_exchange`](../FrozenCGMT/Cascade/Setting.lean#L248) [map](paper5.md#L113) | Direct | Zero-temperature exchange. |
| 5.2 | [`lem:cascade`](../../papers/paper5/paper5.tex#L370) | [`lem_cascade_i`](../FrozenCGMT/Cascade/CascadeLaw.lean#L1935) [map](paper5.md#L141) | Split | Cascade identities are split by part in the measurable setting. |
| 5.3 | [`lem:sumrule`](../../papers/paper5/paper5.tex#L402) | [`lem_sumrule_a`](../FrozenCGMT/Cascade/Interp.lean#L62) [map](paper5.md#L144) | Split | Sum rule components are separate. |
| 5.4 | [`lem:onesided`](../../papers/paper5/paper5.tex#L466) | [`lem_onesided`](../FrozenCGMT/Cascade/Interp.lean#L233) [map](paper5.md#L145) | Direct | One-sided overlap estimate. |
| 5.5 | [`lem:skew_vanish`](../../papers/paper5/paper5.tex#L503) | [`lem_skew_vanish_general`](../FrozenCGMT/Cascade/SkewGeneral.lean#L62) [map](paper5.md#L146) | Split | General thermal and skew estimate specializes to the model. |
| 5.6 | [`lem:compact_shells`](../../papers/paper5/paper5.tex#L597) | [`lem_compact_shells_a`](../FrozenCGMT/Cascade/Shells.lean#L471) [map](paper5.md#L152) | Split | Shell reduction and smoothing estimates are separate. |
| 5.7 | [`thm:sympath_nosync`](../../papers/paper5/paper5.tex#L627) | [`thm_sympath_nosync`](../FrozenCGMT/Cascade/SymPathNS.lean#L1198) [map](paper5.md#L153) | Direct | Transport identity without synchronization. |
| 5.8 | [`cor:gordon_nosync`](../../papers/paper5/paper5.tex#L657) | [`cor_gordon_nosync`](../FrozenCGMT/Cascade/NoSyncCor.lean#L226) [map](paper5.md#L154) | Direct | Rate in the matrix comparison. |
| 5.9 | [`cor:kbounds_nosync`](../../papers/paper5/paper5.tex#L676) | [`cor_kbounds_nosync_selected`](../FrozenCGMT/Cascade/NoSyncCor.lean#L418) [map](paper5.md#L117) | Split | Selected nets and the compact limit are used together. |
| 5.10 | [`thm:upper_brouwer`](../../papers/paper5/paper5.tex#L705) | [`upper_brouwer_jensen`](../FrozenCGMT/Cascade/Jensen.lean#L123) [map](paper5.md#L164) | Split | Parts (a)–(d) use approximate optimization including the two approximation errors. |
| 5.11 | [`thm:conc_k`](../../papers/paper5/paper5.tex#L778) | [`thm_conc_k_explicit`](../FrozenCGMT/Cascade/ConcMain.lean#L606) [map](paper5.md#L118) | Split | Explicit concentration bounds supply the rate. |
| 5.12 | [`prop:stiefel_cvx`](../../papers/paper5/paper5.tex#L813) | [`prop_stiefel_cvx_a`](../FrozenCGMT/Cascade/StiefelConv.lean#L763) [map](paper5.md#L168) | Split | Matrix formula and convexity use separate results. |
| 5.13 | [`thm:highT`](../../papers/paper5/paper5.tex#L823) | [`thm_highT_a`](../FrozenCGMT/Cascade/HighTCube.lean#L71) [map](paper5.md#L169) | Split | Shared cascade limit and high-temperature identifications are separate. |
| 5.14 | [`lem:typemod`](../../papers/paper5/paper5.tex#L871) | [`lem_typemod`](../FrozenCGMT/Cascade/TypeMod.lean#L893) [map](paper5.md#L119) | Direct | Type modulus for Lipschitz losses. |
| 5.15 | [`thm:matrix_hj_slice`](../../papers/paper5/paper5.tex#L883) | [`hj_slice_semiconcave`](../FrozenCGMT/Cascade/HJSmooth.lean#L53) [map](paper5.md#L173) | Split | Product-slice high-temperature conclusions are split by part. |
| 5.16 | [`thm:lowerall_k`](../../papers/paper5/paper5.tex#L954) | [`thm_lowerall_k`](../FrozenCGMT/Cascade/LowerAll.lean#L327) [map](paper5.md#L185) | Split | Use the uniform version for varying traces. |
| 5.17 | [`lem:functionals`](../../papers/paper5/paper5.tex#L992) | [`lem_functionals_a_psi`](../FrozenCGMT/Cascade/PsiExt.lean#L464) [map](paper5.md#L192) | Split | Path extensions and the individual functionals have separate results. |
| 5.18 | [`lem:gtype`](../../papers/paper5/paper5.tex#L1043) | [`lem_gtype_a`](../FrozenCGMT/Cascade/GType.lean#L286) [map](paper5.md#L193) | Split | Fixed-type properties are split by part. |
| 5.19 | [`lem:usc`](../../papers/paper5/paper5.tex#L1092) | [`lem_usc`](../FrozenCGMT/Cascade/Usc.lean#L524) [map](paper5.md#L194) | Direct | Upper semicontinuity in the type. |
| 5.20 | [`thm:matrix_typeall`](../../papers/paper5/paper5.tex#L1113) | [`thm_matrix_typeall_a`](../FrozenCGMT/Cascade/TypeAllA.lean#L614) [map](paper5.md#L204) | Split | All-temperature conclusions retain the paper’s named convexity assumptions where required. |
| 5.21 | [`cor:statbound`](../../papers/paper5/paper5.tex#L1142) | [`cor_statbound`](../FrozenCGMT/Cascade/ProductCor.lean#L43) [map](paper5.md#L207) | Split | Stationary upper bound uses the cap on the optimization. |
| 5.22 | [`lem:twopoint_k`](../../papers/paper5/paper5.tex#L1170) | [`lem_twopoint_k`](../FrozenCGMT/Cascade/TwoPoint.lean#L944) [map](paper5.md#L209) | Split | Two-point specialization uses the proved convexity case. |
| 5.23 | [`cor:matrix_compact`](../../papers/paper5/paper5.tex#L1212) | [`cor_matrix_compact_ab`](../FrozenCGMT/Cascade/ProductCor.lean#L67) [map](paper5.md#L211) | Split | Finite normalized sets and scaled two-point sets use separate results. |
| 5.24 | [`lem:nuc_red`](../../papers/paper5/paper5.tex#L1264) | [`lem_nuc_red_a`](../FrozenCGMT/Cascade/Product.lean#L280) [map](paper5.md#L215) | Split | Nuclear reduction and its optimization are separate parts. |
| 5.25 | [`lem:tinquad_k`](../../papers/paper5/paper5.tex#L1297) | [`lem_tinquad_k`](../FrozenCGMT/Cascade/TinQuadK.lean#L1335) [map](paper5.md#L216) | Direct | Quadratic inner functional. |
| 5.26 | [`cor:matrix_gramshell`](../../papers/paper5/paper5.tex#L1347) | [`cor_matrix_gramshell_ub`](../FrozenCGMT/Cascade/ProductCor.lean#L114) [map](paper5.md#L217) | Split | Both Gram-shell bounds are needed. |
| 5.27 | [`thm:cubelimit`](../../papers/paper5/paper5.tex#L1380) | [`thm_cubelimit`](../FrozenCGMT/Cascade/CubeLimThm.lean#L801) [map](paper5.md#L224) | Split | Cube limit uses the proved cube convexity result. |
| 5.28 | [`prop:ampcube`](../../papers/paper5/paper5.tex#L1431) | [`prop_ampcube`](../FrozenCGMT/Cascade/AmpCube.lean#L611) [map](paper5.md#L226) | Direct | Cube AMP upper bound. |
| 5.29 | [`lem:logconc`](../../papers/paper5/paper5.tex#L1592) | [`lem_logconc`](../FrozenCGMT/Cascade/LogConc.lean#L923) [map](paper5.md#L118) | Direct | Log-concavity under the standing loss hypotheses. |
| 5.30 | [`lem:finsync`](../../papers/paper5/paper5.tex#L1757) | [`lem_finsync`](../FrozenCGMT/Cascade/FinSync.lean#L378) [map](paper5.md#L120) | Direct | Approximate finite-depth synchronization. |
| 5.31 | [`lem:ggibp`](../../papers/paper5/paper5.tex#L1769) | [`lem_ggibp`](../FrozenCGMT/Cascade/GGIbpMain.lean#L301) [map](paper5.md#L181) | Direct | Fluctuation estimates yield the overlap identities. |
| 5.32 | [`lem:logZ`](../../papers/paper5/paper5.tex#L1781) | [`lem_logZ_explicit`](../FrozenCGMT/Cascade/LogZ.lean#L76) [map](paper5.md#L114) | Split | Explicit cascade fluctuation estimate supplies the asserted bound. |
| 5.33 | [`lem:contactgg`](../../papers/paper5/paper5.tex#L1797) | [`lem_contactgg`](../FrozenCGMT/Cascade/ContactC.lean#L928) [map](paper5.md#L184) | Direct | Contact-point version of the identities. |
| 5.34 | [`lem:huber`](../../papers/paper5/paper5.tex#L1862) | [`lem_huber_explicit`](../FrozenCGMT/Cascade/PaperClaims.lean#L79) [map](paper5.md#L123) | Split | Explicit truncation estimate gives the quadratic specialization. |
| 5.35 | [`lem:cavconc`](../../papers/paper5/paper5.tex#L1935) | [`H_dev`](../FrozenCGMT/Cascade/CavConc.lean#L391) [map](paper5.md#L196) | Split | Combine Hamiltonian, field and total error controls. |
| 5.36 | [`lem:cavoverlap`](../../papers/paper5/paper5.tex#L1957) | [`Gam_small`](../FrozenCGMT/Cascade/CavE.lean#L277) [map](paper5.md#L197) | Split | Synchronization, skew and small-error estimates give tree tracking. |
| 5.37 | [`lem:cavrow`](../../papers/paper5/paper5.tex#L1999) | [`rowLim_B`](../FrozenCGMT/Cascade/CavF.lean#L356) [map](paper5.md#L199) | Split | Row comparison uses shift, concentration and the limiting row law. |
| 5.38 | [`lem:cavinc`](../../papers/paper5/paper5.tex#L2043) | [`old_law`](../FrozenCGMT/Cascade/CavI.lean#L85) [map](paper5.md#L200) | Split | Old and new column comparisons require the transfer step. |
| 5.39 | [`lem:cavfun`](../../papers/paper5/paper5.tex#L2071) | [`neg_vInc_div_le`](../FrozenCGMT/Cascade/CavG.lean#L102) [map](paper5.md#L201) | Split | Cavity estimate combines the negative increment bound and main increment. |
| 5.40 | [`lem:cavcons`](../../papers/paper5/paper5.tex#L2095) | [`main_inc`](../FrozenCGMT/Cascade/CavJ.lean#L365) [map](paper5.md#L125) | Split | Both consistency estimates are needed in addition to the increment. |
| 5.41 | [`lem:ampse`](../../papers/paper5/paper5.tex#L2180) | [`lem_ampse`](../FrozenCGMT/Cascade/AmpSE.lean#L1082) [map](paper5.md#L225) | Split | State evolution uses continuous tests of at most quadratic growth for W₂ convergence. The minimum iteration count is stated in the paper. |
