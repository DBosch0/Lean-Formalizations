# Paper I proof review

[Paper PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf) · [Scripts](https://github.com/DBosch0/Papers/tree/main/paper1/python) · [Results](https://github.com/DBosch0/Papers/tree/main/paper1/results)

The [index](statement-index.md#paper-i) links each of the 46 labelled statements to its manuscript text and a Lean entry point. [Paper1Scope.lean](../scratch/Paper1Scope.lean) prints their types together with key supporting results. Run `lake lean scratch/Paper1Scope.lean` from `lean/`. The [claim map](paper1.md) breaks the proofs into steps. A successful build verifies the Lean statements. Deciding whether the manuscript supplies their hypotheses still requires a mathematical comparison.

## Scope of the comparison

The [rounding footnote](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=9) allows |n/p − α| ≤ d/p. [RoundedFamily](../GaussianComparison/General/RoundedFamily.lean) rescales the left targets by α/(n/p). This leaves the limiting row laws unchanged and costs at most a constant times 1/n at the start. [RoundedTransfer](../GaussianComparison/General/RoundedTransfer.lean) propagates the error to observables and values. [RoundedMain](../GaussianComparison/General/RoundedMain.lean) proves uniform mean and variance bounds for the original order parameters and a bounded total value error. [RoundedResidual](../GaussianComparison/General/RoundedResidual.lean) bounds the second moment of each entry multiplied by n/p − α by C/n². This gives the stated 1/n bound in L² for the two right-block terms. Older sequence corollaries that require n = αp still apply only to that case.

### Frozen comparison

| Labels | Scope of the proofs |
|---|---|
| `lem:structure`, `lem:stein`, `lem:signs`, `lem:B` | The block identities use the finite-size ratio. The Sylvester equation, signs of inverse blocks and lower norm bound use the block hypotheses. |
| `thm:blockdef`, `lem:deriv` | Saddle existence and uniqueness use block definiteness. Smooth dependence uses the corresponding higher derivatives. |
| `prop:fp-exist`, `cor:fp-unique` | Use `fp_exist_rows` for existence under row regularity. The uniqueness argument compares two solutions through the same endpoint. |
| `thm:main`, `cor:rowlaw` | Use `mean_ent_ann` and `var_lin_ann` for the random-input estimates. The cubic moment results handle the mean value and both endpoint fluctuations. `joint_rowlaw_L` and `joint_rowlaw_R` average over the inputs. |
| `thm:obs`, `cor:obs-smooth` | [The mean estimate](../GaussianComparison/Annealed/InstancesGen.lean) now takes row moments alone. The variance has separate Poincaré and fixed-reference replacement proofs. Only the latter uses the row factor in `ObsBD`. |
| `thm:obs-w2`, `cor:chaos` | Joint row laws on both sides use `seq_joint_w2` and its right counterpart. `RowConv.quad_ae` and `quad_L1_ae` allow discontinuities on a limit-null set. The rate estimates use the stronger smooth or pseudo-Lipschitz conditions. `seq_chaosJLR_quadratic` treats fixed joint tags. |
| `prop:V`, `prop:O1`, `prop:O2`, `lem:regs` | The Gaussian identities are conditional on the row inputs. The regularity argument justifies integration along the path. |
| `lem:apriori`, `lem:var`, `lem:crossing`, `lem:firstorder` | The value variance uses Gaussian input derivatives. [The new bridge](../GaussianComparison/General/RowValueC1.lean) derives the row-value regularity from gradient regularity and the differentiable offset. Cubic moments give integrability. Crossing and first-order estimates use the deterministic block bounds. |

### Dynamics

| Labels | Scope of the proofs |
|---|---|
| `lem:causal`, `lem:causal-fp`, `lem:mask` | The triangular inverse, causal recursion and covariance of the masked form supply the finite-step hypotheses. |
| `thm:nonconvex` | Correlation, response and trajectory results use the causal model. [Joint tags](../GaussianComparison/MSR/JointQuadratic.lean) now admit quadratic tests continuous almost everywhere on both sides. Omitting the label requires tests whose bounds omit its norm. |
| `thm:sgd` | `masks_order` and `fp_lipschitz` give uniform order estimates and frequency stability. `masks_tagged` requires joint convergence of the selected patterns. [Probability](../GaussianComparison/MSR/MaskCont.lean) and [mean absolute error](../GaussianComparison/MSR/MaskL1.lean) now cover quadratic tests of feature patterns and trajectories even for changing deterministic frequencies. Each subsequential limit must give the discontinuity set mass zero. |
| `thm:longtime`, `lem:gedge`, `prop:Scrit` | The design is Gaussian. The labels and initial weights may be non-Gaussian under the independence and moment assumptions in `sec:msr`. Orbit contraction alone gives no strict minimum or uniqueness. Sign-change tests require zero boundary mass. |

[MaskCaps](../GaussianComparison/MSR/MaskCaps.lean) bounds the variances under the full pattern mixture. [MaskBounds](../GaussianComparison/MSR/MaskBounds.lean) controls the constants over both pattern laws. [MaskUniformObs](../GaussianComparison/MSR/MaskUniformObs.lean) proves the general mean estimate and the replacement-based second moment, variance and tail estimates. Both theorems choose the bound before the size, masks and observable. Each row keeps its own pattern.

For the two rates in `thm:obs-w2`(iii), [RatesNI](../GaussianComparison/MSR/RatesNI.lean) gives the smooth and pseudo-Lipschitz inequalities on both sides. In [MaskBounds](../GaussianComparison/MSR/MaskBounds.lean), `testMoments` bounds the integral and variance terms for a fixed test under every pattern mixture. Apply it to the squared gradient envelope or the squared pseudo-Lipschitz envelope and to the growth bound at zero. These bounds control the two arguments of `EFam2`. Then `uniformRates` bounds that constant, the state moments and the two row variances for every size and both pattern laws.

[MaskJoint](../GaussianComparison/MSR/MaskJoint.lean) allows continuous input readouts with a fourth moment for each pattern. [MaskMoving](../GaussianComparison/MSR/MaskMoving.lean) proves continuity in both frequency laws and moving W₂ convergence at s = 1. [MaskJointEnergy](../GaussianComparison/MSR/MaskJointEnergy.lean) and [MaskTests](../GaussianComparison/MSR/MaskTests.lean) give convergence in probability and in mean absolute error for quadratic tests of the joint input and state on either side. Each cluster law must give the discontinuities mass zero.

[MaskSlices](../GaussianComparison/MSR/MaskSlices.lean) fixes the discrete patterns before differentiation. [MaskPoincare](../GaussianComparison/MSR/MaskPoincare.lean) proves the weighted input variance estimate at s = 0. [MaskUniformPoincare](../GaussianComparison/MSR/MaskUniformPoincare.lean) transfers the bound to the full path for growth bounds that omit the input norm. [MaskWeight](../GaussianComparison/MSR/MaskWeight.lean) extends the transfer to tests with input growth. [MaskNorm](../GaussianComparison/MSR/MaskNorm.lean) bounds the contribution from large inputs using fourth moments of the centred row averages.

[MaskWeightedSGD](../GaussianComparison/MSR/MaskWeightedSGD.lean) proves `weightedUniform` under (P). Choose the identity for each retained scalar input and zero for an omitted input. The resulting weight is the Euclidean norm of the retained inputs divided by √n. Only the scalar input laws need Poincaré inequalities. For a fixed mask, the derivative in the input variables acts on the labels and initial weights. The bound holds for every s in [0,1]. One constant controls the second moment about the decoupled mean, the variance and the tail for every size and pattern assignment. The separate replacement estimate uses the unweighted condition in (BD).

### Convex models

| Labels | Scope of the proofs |
|---|---|
| `prop:ben-bd`, `thm:ben-K`, `lem:galerkin`, `thm:ben-ct` | The residual model has the fixed-degree comparison, the H¹ source estimate in `galerkin_rate_H1_norm_exists` and the source-free limit in `ben_ct`. |
| `prop:ben-principle` | [The Fenchel proof](../GaussianComparison/BEN/FenchelFlow.lean) allows a different convex loss in each row and paired L² sources. A supporting slope can vary with time even when the primal derivative is constant. `fenchel_hyp_of_C2` derives the growth and support inequalities from convexity and the second derivative bound. `conjugateGraph_sup` supplies the conjugate on its finite domain. The saddle has value zero. Strict convexity of the regulariser gives uniqueness up to null sets. |
| `prop:reg-bd`, `thm:reg` | `regGen_concl`, `regGen_seqHyp` and `regGen_w2` cover the general fixed-degree construction. [The source comparison](../GaussianComparison/BEN/GalerkinH1.lean) now permits row-dependent conjugates. The proofs below derive the projection estimate and the continuous-time limit. |
| `lem:gfstab`, `thm:convex` | `gfstab_general` and `gfstab_in_particular` compare flows. Class (a) uses fourth moments in `convexGenY_a`. The residual variant allows centring at the label. Class (b) uses `GenLossY` and convergence of the decoupled means in both variance routes. |
| `lem:psiold`, `lem:reduction`, `prop:gordon` | The derivative and reduction results supply the Gordon value formula. |
| `prop:ridge-bd`, `prop:svd`, `prop:mp`, `thm:ridge` | The quadratic action, singular-value decomposition and Marchenko–Pastur identities cover both sides of α = 1. |

**General regulariser.** [RowSource](../GaussianComparison/BEN/RowSource.lean) proves the projection estimate by approximating each H¹ source with smooth functions, bounding the speed and passing to the limit. [RowTrace](../GaussianComparison/BEN/RowTrace.lean) derives the initial speed bound from the source norms. In `galerkin_rows_H1`, set the shift to zero for label-dependent losses. The initial derivatives then enter as the sum of their squares at zero. The result gives both normalised errors with an explicit factor 1/K.

[RowCt](../GaussianComparison/BEN/RowCt.lean) proves existence and uniqueness of the source-free flow and `GalFamGen.ct`. Its five conclusions are the two correlation limits, the terminal second moment and convergence against pseudo-Lipschitz functionals of each trajectory law. The family comes from `regGenFam_exists`. The derivative of the loss inverts the derivative of the conjugate. Use the smaller curvature lower bound and larger upper bound for their common constants. The proof uses fourth moments of the label and the loss derivative at zero.
