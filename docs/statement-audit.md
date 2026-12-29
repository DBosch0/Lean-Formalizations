# Papers I–V: manuscript and Lean statement audit

[Papers I–V, scripts and results](https://github.com/DBosch0/Papers)

This earlier review predates the [hypothesis reductions](assumption-audit.md). See the [updated verification](final-audit.md#verification).

[Result-by-result index](statement-index.md) · [I](paper1.md) · [II](paper2.md) · [III](paper3.md) · [IV](paper4.md) · [V](paper5.md)

**Earlier review, superseded by the [final statement audit](final-audit.md).** The table records changes made during the earlier review. The later comparison found additional differences in scope.

| Paper | Result labels | Outcome |
|---|---:|---|
| I | 46 | Corrected the assumptions on masks, observables, flows and losses. |
| II | 18 | Added independent landscapes, the countable perturbation, both crossing formulas and synchronization for weak Gram limits. |
| III | 60 | Checked the two replica endpoints, general tree and landscape identities, spectral and variational boundary cases, and random planted codes. |
| IV | 23 | Extended optimisation and localisation. Proved selection, state evolution and the exact-shell consequence. |
| V | 41 | No material mismatch found in the results examined. |

## I. Corrections and why they matter

### Exchangeability and conditioning in SGD

[Theorem](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=32) · [Lean](../GaussianComparison/MSR/Masks.lean#L501)

The empirical estimates hold conditionally on the masks. The fixed-feature conclusion averages over them and uses feature permutation invariance and convergence in probability of both pattern frequencies to deterministic laws. Replacing empirical frequencies by limiting frequencies adds their approximation error.

Two tests distinguish the claims.

* Draw one fair bit and assign that same pattern to every feature, independently of the data. The masks are exchangeable. Two sampled bits are both one with probability 1/2, versus 1/4 under the product of their common marginal. A deterministic product limit fails.
* Uniformly permute a balanced string of zeros and ones. Frequencies are deterministic. Given the realised mask, the first bit is fixed, so its conditional law stays at distance 1/2 in total variation from the balanced law. Conditioning on the full array cannot give the asserted typical-coordinate law.

### Uniformity of the gradient-flow estimate

[Flow stability](../GaussianComparison/Convex/GFStabCor.lean) retains the factor (‖∇Φ₀(0)‖ + ‖c‖)/√p. The manuscript now controls both terms on the event in question.

For example, set n = p, X = 0, c = 0 and Φ₀(w) = ‖w − p e₁‖²/2. At time one, the unregularized solution is p(1 − exp(−1))e₁ and with ε = δ = 1 it is p(1 − exp(−2))e₁/2. Their distance divided by √p grows as √p. Both flows start at zero.

### Merely convex losses and observable regularity

The class (a) assumptions now include joint continuity through two prediction derivatives and a fourth moment of the derivative at zero. The [general construction](../GaussianComparison/Convex/GenLossCtY.lean) centres the added quadratic at zero. The [residual construction](../GaussianComparison/Convex/ClassA.lean) regularises the residual.

This matters even for smooth nonnegative losses. Take standard Gaussian labels Y, b = exp(Y²), ℓ(z;Y) = (z − b)²/2 and r = 0. The second derivative is one and the next two vanish. Yet E b² is infinite. From zero initialization the dual residual is v(t) = −exp(−tXXᵀ)b, now writing b for the sample vector. On ‖X‖ ≤ C, its norm is at least exp(−TC²)‖b‖ throughout [0,T]. The empirical second moment of b diverges in probability by truncation. Thus the normalized trajectory norm, a class (a) observable, cannot have the asserted finite limit.

The paper spells out measurability of derivative norms and the joint C¹ assumption for the smooth variance proof. The bounded-difference route has its own assumptions. Continuous-time DMFT equations remain outside the formalisation.

## II. Extensions checked

- [RandomLandscape](../GaussianComparison/Static/RandomLandscape.lean) and [RandomBounds](../GaussianComparison/Static/RandomBounds.lean) integrate over an arbitrary independent landscape law with integrable sup norm. The time supremum in the comparison bounds follows the expectation. The bounds hold for each pair of positive temperatures.
- [SpacingDensity](../GaussianComparison/Static/SpacingDensity.lean) and [RandomCrossing](../GaussianComparison/Static/RandomCrossing.lean) prove strict positivity, the ratio limit, compact-interval averaging and the improper endpoint limit. The jittered model uses two independent endpoint noises of equal covariance.
- [CountableGG](../GaussianComparison/Static/CountableGG.lean) splits out the selected field, proves absolute summability almost surely for the remaining fields and applies the one-coordinate estimate under the full fluctuation bound. No uniform passage from truncated fluctuations is needed.
- [SyncLimit](../GaussianComparison/Static/SyncLimit.lean) transfers the Gram conditions from weak limits with fixed positive diagonals to a common full-measure set. The reconstruction includes diagonal pairs.

## III. What the completed endpoint proofs cover

[EdgeEndpoints](../GaussianComparison/Limit/EdgeEndpoints.lean) derives the root condensation, collision, conditional weak convergence and iterated remainder limits from the Gaussian model. [ReplicaAuxiliary](../GaussianComparison/Limit/ReplicaAuxiliary.lean) and [ReplicaHardLimit](../GaussianComparison/Limit/ReplicaHardLimit.lean) cover distinct blocks at the auxiliary endpoint with fixed λ > κ, including hard minimisers. The results make no assertion about intermediate interpolation times. Stronger spacing and rigidity estimates in an alternative proof remain unformalised.

**Extensions checked against the paper**

- [HierTree](../GaussianComparison/Limit/HierTree.lean) identifies the recursive averages with the random Ruelle tree for every strictly increasing finite grid at positive depth. [HierLandscape](../GaussianComparison/Limit/HierLandscape.lean) averages the fixed and adaptive identities over any independent landscape with measurable, integrable entries.
- [SpectralChoice](../GaussianComparison/Limit/SpectralChoice.lean) gives a measurable rectangular SVD. [SpectralModel](../GaussianComparison/Limit/SpectralModel.lean) constructs the independent Haar model of the Gaussian law. [SpectralIII](../GaussianComparison/Limit/SpectralIII.lean) gives the conditional product law at all positive row dimensions under the independent Haar factorisation. [RankExtended](../GaussianComparison/Limit/RankExtended.lean) includes the empty feasible set in the extended-real rate.
- [Planted](../GaussianComparison/Limit/Planted.lean) works in coordinates aligned with the planted directions. [PlantedRandom](../GaussianComparison/Limit/PlantedRandom.lean) proves the almost-sure optimised upper bound for i.i.d. uniform codes, one per dimension. The edge upper bound follows from the pure-code limit. The alternative proof by edge conditioning is outside this verification.
- [HierZero](../GaussianComparison/Limit/HierZero.lean) computes the zero-variance pure-code limit and proves that allowing this endpoint leaves the infimum unchanged.

## IV. Optimisation, localisation and construction

[Limit](../GaussianComparison/Attention/Limit.lean) optimises over bounded measurable output maps. [Uncond](../GaussianComparison/Attention/Uncond.lean) uses this class in the risk and localisation bounds and requires a strict middle-region bound only when the region is nonempty. [ProxSelect](../GaussianComparison/Attention/ProxSelect.lean) constructs a measurable selector. [SEUnique](../GaussianComparison/Attention/SEUnique.lean) proves finite-horizon existence and uniqueness for both predicates. [ExactShell](../GaussianComparison/Attention/ExactShell.lean) proves the exact inner-shell consequence. Branch and two-time convergence hypotheses and numerical evaluations retain their original status.

## V. Checks and limits of the finding

* The integrability conditions in [RecFin](../GaussianComparison/Cascade/Ruelle.lean#L111) agree with the [paper's definition of finite recursion](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=9). The uniform grid is appropriate here.
* [The cube theorem](../GaussianComparison/Cascade/CubeLimThm.lean#L801) includes the finite-temperature [expected soft minimum](../GaussianComparison/Cascade/Setting.lean#L81), the limiting variational value, expectation, mean-square and probability convergence. This matches the [soft-minimum convention](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=4).
* [The AMP statement](../GaussianComparison/Cascade/AmpSE.lean#L1082) puts the probability-one event outside the test functions. [W2Conv](../GaussianComparison/Cascade/CubeLim.lean#L130) uses continuous tests of at most quadratic growth, an equivalent finite-dimensional characterization. A direct lemma to the project's transport distance would make this explicit. The [almost-sure bound](../GaussianComparison/Cascade/AmpCube.lean#L611) uses one sample per increasing column size, allows arbitrary dependence across sizes and assumes the paper's independent Gaussian initialization. The expectation bound only needs proportional sizes.
* I also checked the selected-net formulation, the [explicit stationary cap and scaled two-point results](../GaussianComparison/Cascade/PaperClaims.lean), and the [fixed-grid test extension](../GaussianComparison/Cascade/ReplicaExtension.lean#L53). The general convexity hypotheses remain explicit in the paper. The two-point proof and cube theorem use the proved special cases internally.

## Method and limits

I matched all 188 distinct `thm:`, `lem:`, `prop:` and `cor:` labels to the source maps and located representative declarations. Paper II's 18 include a remark labelled `lem:offshell`. I checked definitions, hypotheses and conclusions in detail where scope was most likely to differ, including the cases above. This is a manual statement review with a full label inventory, not an independent derivation of every subclaim. A missing bridge means I did not locate it in this checkout. Numerical work, conjectures, informal discussions and alternative proofs of already covered results were outside the comparison.

The full build completed with 19,869 jobs. All 4,106 reports from `lake lean scratch/Axioms.lean` used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The axiom check establishes proof dependencies. The statement comparison is a separate manual review.
