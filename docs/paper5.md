[← Back to README](../README.md) · [Paper PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf) · [Scripts](https://github.com/DBosch0/Papers/tree/main/paper5/python) · [Results](https://github.com/DBosch0/Papers/tree/main/paper5/results)

<a id="paper-V"></a>
# Paper V — Upper Bounds for Non-Convex Gaussian Min–Max Problems: Shared Cascades, Cavity, and the Hypercube

**Status.** The labelled mathematical results of Paper V are proved in `GaussianComparison/Cascade/` under the hypotheses below. The measurable thermal-overlap theorem is `lem_skew_vanish_general`. The paper and the formalisation use the same cavity construction, with one added observation to control the gradient and Hessian terms. Each lemma of the cavity appendix is mapped below to the estimates that prove it.

**Stronger conclusions.** `Cav.typeAllB_quad` uses the explicit `Cav.quadCap H` for every positive aspect ratio and temperature. `thm_cubelimit` includes mean-square convergence. `dgnu_tendsto_L1` gives strong $L^1$ continuity of the derivative at interior types without a uniform bound on the input paths. `thm_lowerall_k_unif` allows varying Gram matrices with uniform trace bounds.

**Cascade averages.** `lem_cascade_iii`, `lem_cascade_iv`, `lem_sumrule_*` and `lem_onesided` are about Gibbs averages in the *recursive* form (see
below). That these agree with averages over a genuine Ruelle cascade is `ruelle_log`, `lem_cascade_i` and `lem_cascade_ii`,
all of which (together with `lem_logZ`) are now formally proved with only the standard axioms.

**Convexity hypotheses.** Lean represents `hyp:Cjoint` and `hyp:Ctype_k` by the definitions `HypCjoint` and `HypCtype`.
The manuscript verifies the latter for all finite alphabets using Theorem 1.1 of [Boursier, Chen, Ho, Issa and Mourrat](https://arxiv.org/pdf/2610.18744v2). Lean proves the result for at most two points. For larger alphabets, `HypCtype` remains a hypothesis.

**Matrix-weighted inequality.** For a positive definite matrix weight, [MatrixInterval](../GaussianComparison/Cascade/MatrixInterval.lean) constructs a correction on one interval. [MatrixBox](../GaussianComparison/Cascade/MatrixBox.lean) and [MatrixPoincare](../GaussianComparison/Cascade/MatrixPoincare.lean) iterate the estimate under a matrix curvature bound. [`FixedLaw.Box.poincare_volume`](../GaussianComparison/Cascade/MatrixExhaust.lean) passes to Euclidean space under explicit differentiability and integrability assumptions. This proof of a form of Theorem 5.4 of Boursier et al. uses no operator kernel assumption.

**Finite Gibbs laws.** [GibbsWeight](../GaussianComparison/Cascade/GibbsWeight.lean) adds the square of one coordinate to the covariance form to make the weight positive definite. [`Gibbs.variance`](../GaussianComparison/Cascade/GibbsPoincare.lean) removes this term and bounds the integrated variance after a constant field correction. [`Gibbs.secondTest`](../GaussianComparison/Cascade/GibbsSecond.lean) reduces the correction to a field on spins, assuming translation invariance over the leaves and the pressure Hessian identity. To apply [`FixedLaw.of_pointwise`](../GaussianComparison/Cascade/FixedLawFields.lean) one still needs to construct the finite approximations, verify these assumptions and the field bounds, and prove convergence of their pressures at each fixed field.

**Synchronization and positivity.** [`Cascade.syncPos`](../GaussianComparison/Cascade/Positivity.lean) proves `SyncPos` by combining [Paper II’s synchronization theorem](paper2.md#synchronization) with `posFact`. The latter projects to one coordinate, applies `lem_near_pos` and tests positive semidefiniteness on the all-ones vector.

**Convexity inputs.** [IsingConvex](../GaussianComparison/Cascade/IsingConvex.lean) proves `bmConvFact`. [CubeLimThm](../GaussianComparison/Cascade/CubeLimThm.lean) applies it to prove `cubeConvFact`.

| Lean | Definition | What it is | Applications |
|---|---|---|---|
| `CubeConvFact` | `HighT.lean` | convexity of the hypercube functional `ψ` (Chen–Issa–Mourrat, Props. 2.2, 2.4; Ho, Thm 1.8). Derived from `BMConvFact` by [`cubeConvFact`](../GaussianComparison/Cascade/CubeLimThm.lean) using the symmetric type and scalar step paths | `thm_highT_a`, `thm_cubelimit` |
| `BMConvFact` | `Product.lean` | convexity of `g_m` for `{±1}` at every mean (Boursier–Mourrat, Prop. 6.10) | `lem_twopoint_k_cvx`, `cor_matrix_compact_two` |

**Fixed-type convexity.** `Cascade.bmConvFact` proves [Boursier–Mourrat, Proposition 6.10](https://perso.ens-lyon.fr/jean-christophe.mourrat/biased.pdf) for the Ising functional at every interior mean. The finite-grid argument uses two comparisons.

1. [Uniform shift](../GaussianComparison/Cascade/IsingShift.lean). Adding a constant to all heights changes only the initial variance. A three-point determinant shows that tilted Gaussian averaging preserves convexity of the level observable in the conditional magnetization. The optimizing fields match the mean magnetizations. Single crossing at the root then orders the level averages.
2. [Off-diagonal comparison](../GaussianComparison/Cascade/IsingConvex.lean). Raising height $j$ decreases the level average at $i\ne j$. For $i<j$, flattening the heights through a conditioning level identifies the inverse mean with the centered optimizing field. [Convexity of the change in constrained energy](../GaussianComparison/Cascade/IsingDual.lean) orders the spacings of these fields. [Backward induction](../GaussianComparison/Cascade/IsingStep.lean) transfers the comparison through the Gaussian steps. [Integration around a rectangle](../GaussianComparison/Cascade/IsingRectangle.lean) gives $i>j$, with continuity of individual levels covering ties.

**One tilted step.** [Supporting lines](../GaussianComparison/Cascade/IsingCalls.lean) reduce the comparison of convex observables to expectations of $(m-k)_+$. At an interior minimum of their difference, [differentiation in $k$](../GaussianComparison/Cascade/IsingTail.lean) gives equal tail probabilities. [Aligning the thresholds](../GaussianComparison/Cascade/IsingAligned.lean) makes the density ratio monotone on one side. Equal mass on that side orders its conditional means. Equal overall means then [rule out a negative minimum](../GaussianComparison/Cascade/IsingMinimum.lean).

**Passage to paths.** The finite-grid derivative is the weighted sum of the optimized level averages (`Ising.derivative`). Raising one height at a time in descending order and applying the uniform shift comparison orders these averages wherever the height gap is largest and positive. [Clipping the gap](../GaussianComparison/Cascade/IsingClip.lean) and swapping profiles yields midpoint convexity. The chord test and $L^1$ approximation give the path result. The symmetric type gives `Cascade.cubeConvFact`.

**State evolution.** [`Cascade.ampSEFact`](../GaussianComparison/AMP/StateEvolution.lean) proves the full `AmpSEFact` of `CubeLim.lean`. The two applications are `lem_ampse` and `prop_ampcube`. For fixed finite memory and positive definite state covariances, the proof proceeds as follows.

1. `Factor`, `ExploreBoth` and `Coupling` construct triangular Gaussian histories and explore both directions of the matrix. The matrix and initial vector retain their prescribed joint law.
2. `Stein`, `History` and `RowGram` compute the empirical message covariances and the two Onsager corrections. A linear right inverse for each history prefix justifies using the derivative of a Lipschitz rule almost everywhere.
3. `Frames`, `Field`, `BothFields` and `Samples` control the two projections and operator norm. `Iteration`, `Normalized` and `Stability` compare the actual finite recursion with the Gaussian histories in normalized Euclidean norm.
4. `Complete`, `Empirical` and `RowLimit` prove summability of the marginal deviation probabilities and transfer the simultaneous empirical limits to the original probability space. Strict increase of `p` and the positive limiting aspect ratio suffice. No independence across sizes is required.

**What is excluded.** The remarks (`rem:P3`, `rem:Cjoint`, `rem:mixed`, `rem:fields`, `rem:ampcont`), the numerical claims and
tables (`tab:typecvx`, `tab:amp`, the cascade values at `r = 1, 2, 3`), and the open problems.

## Conventions made explicit in the paper

Writing the statements showed three places where `paper5.tex` left something implicit. The paper now states all three
(2026-12-23), in the form used in Lean.

1. **Boundedness of `Φ_R(0)`** over the outer set: assumed in `sec:problem` and in `thm:lowerall_k` (`Landscape.bdd0`,
   `RoughLand.bdd0`). Without it `E_R e^{−λΦ_R(XR)}` can be infinite.
2. **The modulus `ϖ` is non-decreasing**: assumed in `lem:compact_shells`, whose proof uses it (`Modulus`, from Paper II).
3. **Infinite values in `𝒮^ν`.** For quadratic losses the infimum over `A` in `eq:Snu` can be `−∞` for some `B` (for
   `Λ = {±1}` and `B ≡ 1`). The paper takes it in `[−∞,∞)`, and `lem:usc` now includes a proof that `𝒮^ν(λ)` is finite. In
   Lean `Snu`, `SstatNu` and `Scube` are `EReal`-valued.

## How the Lean statements are formulated

- *Reuse.* `Mat`, `Noise`, `frob`, `cg`, `OnShell`, `skewPart`, `EV1`, `EVc`, `Modulus` come from Paper II (`Static/`), and
  `Sizes`, `gam`, `Xc`, `shell`, `LiminfGe`, `LimsupLe`, `ConvProb`, `PathLam`, `Apath`, `IsNet`, `cubeCode` from Paper III
  (`Limit/`). In finite-size statements `α` is `n/p`.
- *Cascades, recursive form.* The functionals `F(t;a,b)`, `𝖳`, `ψ_f`, `𝖳_in^Q`, `G_p` are defined by the recursion
  `eq:ruelle` over the marks of one branch (`Xrec`, `casc`). Averages given `J = l` are averages over two branches
  that split at depth `l`, with the tilted weights (`lev`, `condPair`). This generalises `Limit/Hier.lean` to any marks and to
  `k ≥ 1`.
- *Cascades, genuine form.* The Ghirlanda–Guerra identities need more than two replicas, so there is also the random
  measure: weights from Poisson arrival times on the tree `ℕ^r` (`rpcW`), Gibbs measures `gibbsT`, and replica averages
  `repE`. `ruelle_log`, `lem_cascade_i`, `lem_cascade_ii` and `lem_logZ` (all **proved** 2026-12-24, zero `sorry`) establish
  that the two forms agree and bound the cascade fluctuations in the general measurable setting under `RecFin` alone.
- *Tuples and paths.* A tuple `(a_0,…,a_r)` is a function `ℕ → KM k` of which only `l ≤ r` matters. The set `𝒬` is `QP k`,
  functions on `ℝ` of which only `[0,1)` matters. Functionals on `𝒬` are limits along the samples `q(lδ)`
  (`psiF`, `TinQ`); `lem_functionals_a_psi` and `lem_functionals_a_in` say that these limits exist and extend the values on
  step paths.
- *Constants.* "`C` depends only on …" is written by the order of the quantifiers. In `NoSync.lean` the dependence on
  `α` is through a bound `ab` on `n/p` and `p/n`, and the statements hold at every `n, p`.
- *Second derivatives.* `D²Φ ⪯ K` is "`(K/2)|Y|² − Φ` is convex" (`HessLe`), and the conclusion `∇²U ⪰ δΣ∇²F̂_l` of `lem:logconc`
  is "`U − δΣF̂_l` is convex".
- *GG defects.* The paper enumerates the test functions and takes the first `M`. `lem_finsync` provides a finite set of indices.
  `lem_finsync_prefix` takes any enumeration covering the tests, allowing repetitions.
- *Gaussian perturbation fields* (contact points and cavity) are built explicitly from marks: a Gaussian tensor at each vertex,
  contracted with a tensor power of a feature vector (`Yk`, `Cav.CavB.wf`, `Cav.wY`).
- *Cavity constants.* `K_b` does not depend on the depth `r` or on the list of kernels. In Lean it is chosen from the data
  `CavB` before `r` and `T`.
- *Limits in `λ`.* "`lim_n = lim_{λ→∞} …`" is written as the existence of a real `L` that is both limits.

## `lem:ggibp` in Lean

The statement differs from the first stub in the form of the field. The stub asked only that `Y` have the finite-dimensional
laws `gaussCov κ`. That does not let one move integrals such as `∫ e^{H + bY} dm` through the law of `Y`. The proved
statement builds the field from i.i.d. standard Gaussians, as the perturbation fields of the paper are (Gaussian tensors
at the vertices of the tree): `Y(ω,ω')(c) = Σ_j a_j(ω,c) ξ_j` with `ξ = T(ω')`, `T` measure preserving onto `Γ`, finitely
many non-zero `a_j(ω,c)` and `Σ_j a_j² = 1` (`FieldOK`). The reference measures `m ω` are probabilities, and `e^{H(ω,·)}` is
`m ω`-integrable for `P`-almost every `ω`. In return the statement is stronger in two ways: every `s ≥ 1` (not only `s ≥ 2`)
and every measurable `φ` with `|φ| ≤ 1` (not only continuous functions of the overlaps). The paper's statement now says
the same (2026-12-24).

Route. `GGIbp.lean`: the decomposition `ξ = ⟨u,ξ⟩u + ξ'` with `u = a(x₀)` and independent parts (`decomp_law`), and
one-dimensional Stein along the line, which gives at a fixed replica tuple both the identity and `E[|Y(x₀)|Ψ_x] ≤ M E Ψ_x`
(`FOK.stein_x`). `GGIbpFix.lean`: averaging over the replicas with the weights `Ψ` (`integral_pi_tilted`), Fubini on
`Γ ⊗ m^{⊗s}` (justified by the bound on `E⟨|Y|⟩`) and the split of the last replica give the replica identity at fixed
outer disorder (`FOK.ibp_fix`); `G_ξ` is a probability measure and `Y(ξ,·)` is `G_ξ`-integrable for almost every `ξ`.
`GGIbpMain.lean`: the replica averages are kernel integrals, hence measurable in `(ω, ξ)` (`measurable_avg`, with the
measurability of `ω ↦ m(ω)^{⊗s}` from π-systems), the expectation over `P ⊗ P'` moves to `P ⊗ Γ` through `T`, and the
identities are integrated over `ω`.

<a id="paper-V-outline"></a>
## Hypotheses and proof dependencies

The comparison covers 41 numbered results, two hypotheses and one cited fact. The tables below give the proof dependencies for each. These are mathematical comparisons of the statements. Lean checks the proofs of the formal statements, not their translation from TeX.

| Manuscript | Check on the formal statement |
|---|---|
| `lem:exchange` | `Sys.Good.finOuter` derives the moment condition of `FinOuter` from the standing landscape assumptions, finiteness and the mass bound. Both orders of limiting extrema are in `lem_exchange_lim`. |
| `lem:cascade`, `lem:logZ`, `lem:skew_vanish` | `RecFin` requires integrability of the leaf exponential, the intermediate exponential moments and the last log value at the root. The finite reference measure must be nonzero. `lem_logZ_explicit` exposes the constant `cLogZ r`. The general skew theorem permits arbitrary ordinary marks, root dependence and zero spin bound. |
| `lem:sumrule`, `lem:onesided` | `Sys.Good.F_cost` is the all-time inequality. The endpoint statement alone would omit the interior times. The linear formula for the last coordinate integrates its prescribed constant velocity. |
| `thm:sympath_nosync`, `cor:gordon_nosync` | The finite-size constants use a common upper bound for both aspect ratios. Extend the measurable matrix path by zero outside the unit interval. Only its restriction enters the integral. |
| `cor:kbounds_nosync` | `cor_kbounds_nosync_selected` allows the two nets to be chosen after the size, inverse temperature and mesh, before time and the Gaussian realization. The previous all-nets form follows from this one. |
| `lem:logconc`, `thm:conc_k` | `lem_logconc_a_lipschitz` uses global Lipschitz continuity and the convex quadratic difference, with no derivative of the landscape. Part (b) uses convexity. `thm_conc_k_explicit` proves the displayed numerical bound, including at the temperature endpoint. |
| `lem:typemod`, `thm:matrix_hj_slice` | `lem_typemod_uniform` makes the finite-size modulus and the eventual constant refer to the same function. The temperature condition is multiplicative, including zero curvature and zero radius. |
| `lem:finsync`, `lem:ggibp` | `lem_finsync_prefix` turns the finite set of tests into a prefix by injecting it into a sufficiently long prefix and using nonnegativity. The reference law for the field calculation can be the unperturbed Gibbs probability. |
| `lem:functionals` | The sharp constants use `TinExt.tinQ_lip`, `TinQL.tinQQ_dist` and `lem_functionals_b_extension`. Part (b) fixes a grid and a bounded test. A single grid-independent average for arbitrary raw level tests would be false. For example, the probability of level zero changes with depth even on the zero path. The path derivative in (c) uses `IsDPsi` and actual convergence of level averages. |
| `lem:gtype`, `lem:usc` | The derivative conclusion is strong in L¹ and weak in L² at interior target types. Finiteness of the outer supremum is separate from finiteness of every inner infimum. |
| `lem:huber`, `thm:matrix_typeall`, `cor:statbound`, `cor:matrix_compact`, `cor:matrix_gramshell` | `lem_huber_explicit` gives the same error for all types and all admissible inner paths. `typeAllB_explicit` fixes the cap before the stationary supremum. All three upper-bound corollaries have corresponding `_explicit` forms using this cap. |
| `lem:twopoint_k`, `cor:matrix_compact` | `scale_product` transports the weights and energy at every size, including a continuous type penalty. `cor_matrix_compact_two_scaled` gives both limits in the original coordinates with the variational value in unit-ball coordinates. The loss hypotheses apply in those coordinates. |
| `lem:cavconc` through `lem:cavcons` | The estimates are assembled from the individual bounds listed below. The tolerance coefficient precedes depth and list in `Cav.main_inc`. Only the size threshold may depend on both. The new-spin transfer in `Cav.transfer` is uniform over bounded old tests and has an additional term vanishing at fixed list. |
| `thm:cubelimit`, `lem:ampse`, `prop:ampcube` | The cube limit includes mean square. The almost sure AMP statements index sizes by strictly increasing column count with standard Gaussian initialization independent of the matrix at each size. The expectation bound only uses `Sizes`. The number of steps is at least two as set in the scalar chain. |

The new exact forms are in [PaperClaims.lean](../GaussianComparison/Cascade/PaperClaims.lean), [ReplicaExtension.lean](../GaussianComparison/Cascade/ReplicaExtension.lean), [NoSyncCor.lean](../GaussianComparison/Cascade/NoSyncCor.lean), [LogConc.lean](../GaussianComparison/Cascade/LogConc.lean), [ConcMain.lean](../GaussianComparison/Cascade/ConcMain.lean) and [LogZ.lean](../GaussianComparison/Cascade/LogZ.lean).

## Claim by claim

Files are in `GaussianComparison/Cascade/`. "Uses" lists the inputs of the paper's proof within Paper V. `lem_finsync` applies `posFact` and `Static.syncFact` directly. The cavity names below are in the namespace `GaussianComparison.Cascade.Cav`.

### Setting and interpolation (`sec:setting`, `sec:interp`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `lem:exchange` | `lem_exchange`, `lem_exchange_lim` (**proved**) | `Setting` | — | — |
| `eq:ruelle` | `ruelle_log` (**proved**, 2026-12-24; stronger than the citation: any mark space, any nonzero finite leaf measure, only finiteness of the recursion `RecFin`, no positivity or moments of the marks). Route: arrivals as partial sums of i.i.d. Exp(1); stable law `law_SZe` of `Σ Γ_j^{-1/ζ} Z_j` for marks in `[0,∞]` by the Laplace functional (`Poisson.lean`); tree sum `TS` and `[0,∞]` recursion `YR`, law `TS_law` by induction on depth, `A_law`, `A_log`, normalisation `normOK` (`TreeLaw.lean`); leaf sum = tree sum `leafSum_eq_TS`, `YR_eq_XE`, `XE_eq_exp`, `logZT_eq` (`RuelleProof.lean`). Paper sentence added after eq:ruelle. | `Poisson`, `TreeLaw`, `RuelleProof` | — | — |
| `eq:split` | `eq_split` (**proved**) | `Setting` | — | — |
| `lem:cascade` | `lem_cascade_i`, `lem_cascade_ii` (**proved**, 2026-12-24; general measurable setting of `eq:ruelle` under `RecFin` alone, plus 1-replica identity `oneB_eq_repE`). Route: 1st and 2nd derivatives of `ruelle_log` along `H + t G` (`deriv12_eq`, `CascadeDer.lean`); 1-replica law `oneB_eq_repE` and tower/Markov helpers (`CascadeTower.lean`); Rademacher sign marks at depth `l₀` telescope the 2nd derivative to `twoRep_ge_sq`, then polarisation + differencing (`twoRep_eq_prod`), Dynkin π–λ theorem (`twoRep_eq_indicator`), and dyadic simple functions (`twoRep_eq_level`, `lem_cascade_ii`, `lem_cascade_i`, `CascadeLaw.lean`). Paper statement and proof updated to this self-contained route. | `CascadeDer`, `CascadeTower`, `CascadeLaw` | `eq:ruelle` (proved) | — |
| | `lem_cascade_iii`, `lem_cascade_iv` (**proved**) | `Setting` | `lem:cascade`(ii) | — |
| (auxiliary) | `state_recFin` (**proved**) | `Setting` | — | — |
| `lem:sumrule` | `lem_sumrule_a`, `lem_sumrule_b` (**proved**; at every `t`: `Sys.Good.F_cost`) | `Interp`, `PathInt` | `lem:cascade` | — |
| `lem:onesided` | `lem_onesided` (**proved**) | `Interp` | `lem:cascade` | — |
| `lem:skew_vanish`, `eq:thetap` | `lem_skew_vanish_general`, `lem_skew_vanish_theta` | `SkewGeneral`, `SkewTheta` | `lem_skew_vanish` for regular data, then measurable approximation and root disintegration | — |

### Matrix comparison without synchronization (`sec:nosync`, `app:shells`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `lem:compact_shells` | `lem_compact_shells_a` (**proved**, in `Shells.lean`: greedy nets, Hölder for `log Σ exp`, gradient = Gibbs average of net points, `E‖W‖ ≤ √(c₀(n+p))`; at every size, given a bound `ab` on `n/p` and `p/n`, as the paper now states, 2026-12-24), `lem_compact_shells_b` (**proved**, in `Shells.lean`: Gram cells indexed by `Sym2 (Fin k)`, appended rows `(pQ_m − RᵀR)^{1/2}`, `E min − min E` bounded by the sum of the deviations; `‖X'‖_F` in place of `‖X'‖_op`) | `NoSync` | — | — |
| `thm:sympath_nosync` | `thm_sympath_nosync` (**proved**, in `SymPathNS.lean`: system `sysN` with uniform outer measure on `𝒩^R` and `f` replaced by the measurable `fNet` (equal to `f` on the net), path `trSt`, `lem:sumrule` (a) for the identity, (b) for the two ends, `pairB_sym_dev` (Cauchy–Schwarz + `eq:thetap`) for the skew part, `lem:exchange` + `lem:compact_shells` (a) for `E V₁`, root collapse of `𝖳` at constant tuples (`T_const_bounds`) and `EVc_net_le` for `E V₀^{A(0)}`; uses only `Λ ⪯ λ₀I`, `f` need not be measurable) | `SymPathNS` | `lem:sumrule`, `lem:skew_vanish`, `lem:compact_shells` | — |
| `cor:gordon_nosync` | `cor_gordon_nosync` (**proved**: `Λ ≡ Q_L`, `r = p`, kernel ≥ 0) | `NoSyncCor` | `thm:sympath_nosync` | — |
| `cor:kbounds_nosync` | `cor_kbounds_nosync_selected`, `cor_kbounds_nosync`, `cor_kbounds_nosync_hull` (**proved**: kernel ≤ 0 since both replicas share the cascade root; parameters fixed before `n → ∞`) | `NoSyncCor` | `thm:sympath_nosync` | — |

The shared-cascade route avoids synchronization in the Gram-shell comparison. The earlier array route can use `Static.syncFact` directly.

### High temperature (`sec:highT`, `app:conc`, `app:stiefel`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `hyp:Cjoint` | `HypCjoint` (definition) | `HighT` | — | — |
| `thm:upper_brouwer` | `upper_brouwer_jensen`, `jensen_of_approx`, `thm_upper_brouwer_a`, `thm_upper_brouwer_b` (**proved**, with `Euler`), `thm_upper_brouwer_c` (**proved**, with `BrouwerC`), (d) `upper_approx` (**proved**, `UpperApprox.lean`, 2026-12-24: `R`-independent `Φ`, `𝖳_out` within `ζ` of any convex function, no continuity, no fixed point, cost `2ζ`) | `HighT`, `UpperApprox` | `lem:sumrule`, `lem:onesided`, `lem:skew_vanish`; Brouwer for (c) | `HypCjoint` for (c) |
| `lem:logconc` | `lem_logconc` **proved** with `lem_logconc_a_lipschitz` for nonsmooth Lipschitz functions and `lem_logconc_b` (only convexity, no bound on `D²Φ`), as the paper now states (2026-12-24) | `LogConc` | — | — |
| `thm:conc_k` | `thm_conc_k_explicit`, `thm_conc_k` | `ConcMain` | `ConcBlocks`, `ConcAbs`, `ConcInv` | — |
| `eq:cubeTout` | `eq_cubeTout` (**proved**) | `HighT` | — | — |
| `prop:stiefel_cvx` | `prop_stiefel_cvx_a`, `prop_stiefel_cvx_b` (**proved**: concavity of `log det` (`logdet_concave`) makes `I(·,L)` concave; `Ist_ge` shows `I(q,·) ≥ ½Σζ_l tr D_l`, so the infimum is a true infimum). In (a) the attainment of the minimum is proved (`stiefel_attain`, 2026-12-24: minimising sequence, `I ≥ ½(tr L − log det L − k) + ½Σζ_l tr D_l` (`Ist_ge2`), `tr L ≤ 2(tr L − log det L)`, entries `|L_ij| ≤ 2 tr L`, a compact box, `det ≥ e^{−c}` passes to the limit, continuity of `I(q,·)` on the cone; no convexity in `L` used); the convergence `G_p → G` is `gp_tendsto` | `HighT`, `StiefelConv` | `lem:logZ` for the convergence in (a) | — |
| `thm:highT` | `thm_highT_a` | `HighTCube` | `thm:conc_k` | — |
| | `thm_highT_b` | `StiefelConv`, `HighTB` | `thm:conc_k`, `prop:stiefel_cvx` | — |
| Ground-state upper bound after `thm:highT` | `ground_le_FF`, `highT_ground` | `GroundBounds` | `HighTConcl` for the asymptotic bound | as in the applicable high-temperature theorem |
| `lem:typemod` | `lem_typemod` (**proved**, in `TypeMod.lean`: rows moved one at a time, Hamming-ball count `C(p,J)m^J`, `‖W‖_op` and `‖W‖_op²` moments; non-asymptotic with an explicit rate `G(p/n)`; that form is `lem_typemod_fixed`, and the paper's statement now says it, with `H` only symmetric (2026-12-24)) | `TypeMod` | — | — |
| `thm:matrix_hj_slice` | `hj_slice_semiconcave` covers the smoothed extension of (a). `thm_matrix_hj_slice_a`: **proved using `thm_conc_k`** (2026-12-24, `HJSliceA.lean`, `HJRound.lean`, `HJSliceAMain.lean`; sorry-free form `thm_matrix_hj_slice_a_of` with the bound of `thm:conc_k` as a hypothesis `ConcBound`). Route: `two_sys_follow` (two sizes, one Euler scheme, `A`-velocity = level mean `ℓ'` of the second system, `B`-velocity = `ρ` of the first; both free energies within their errors of `T[Ā,B̄]+c`; same `ε = min(p,p')^{−1/2}` via `errB_gen`); `Tin_sep` (separable inner term = one-row recursion, equal at both sizes); outer term `Tout_OG` (`𝖳_out = −(λn)⁻¹𝒢_p(λ²(n/p)A)`), `OG_superadd`, `OG_fekete` along multiples of `d`, `OG_lip`/`gL_lip` (Lipschitz in `q` uniformly in `p`), `OG_unif` (finite net, `exists_net`), `Tout_lim` (uniform on `𝒦_A`, ratio `n/p → α` absorbed); `fnu_close` (one rational type, two sequences, no equal ratios needed); rounding `round_at`/`round_full` (fix the last `e<D` rows: energy shift `λc√n‖X‖_op β`, `β ≤ 2√s₂√(e/p)` (`betaR_le`), one block for one inequality, log-sum-exp concentration over `≤ m^e` patterns for the other, `lem:typemod` at size `p₀`), `errRd_tendsto`; `fnu_unif` (net of types at size `D`; `η` independent of the sequences), `fnu_joint` (independent indices, subsequences); `φ` = limit along `exists_sizes` at rounded types, continuity, `TypeLim`, `F^μ → min φ` (`SBSet.Fmu_le_Fnu`, `FFG_ge_lip` with `G = 0`). `Q_L ⪰ 0` follows from `HJLoss` (`HJLoss.psd`); `thm_matrix_hj_slice_b`: **proved using `thm_conc_k`** (2026-12-24, `HJSliceB.lean`; sorry-free form `thm_matrix_hj_slice_b_of` with the bound of `thm:conc_k` as a hypothesis). Route: normalise `typeM` to `typeU` (all free energies shift by `(λn)⁻¹ log Z_{p,ν}`: `F_smul`, `Tout_smul`, `Snr_smul`, `FF_typeU`); `typeU_good` (separable landscape from `HJLoss` via `HJLoss.highPhi`); row permutations `permO` give `typeU_symSet`; `one_sub_Qty_psd` (`λK|x|² ≤ 1` ⇒ `λKQ_ν ⪯ I`); `errB_unif` (error uniform over `tr Q_ν ≤ Σ|x|²`); lower bound from `thm:upper_brouwer` (a), upper bound from (d). Only the uniform convergence `TypeLim` is used, not the continuity of `φ` | `HighT`, `HJSliceA`, `HJRound`, `HJSliceAMain`, `HJSliceB` | `thm:conc_k`, `thm:upper_brouwer`, `lem:typemod`, `lem:onesided`; Fekete, Gaussian concentration | — |

### Lower bound at every temperature (`sec:lower`, `app:contact`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `fact:sync` | `posFact`, `syncPos_iff_syncFact`, `syncPos` | `Positivity` | `lem_near_pos`, `Static.syncFact` | — |
| `lem:finsync` | `lem_finsync` | `FinSync` | `fact:sync` | — |
| `lem:ggibp` | `lem_ggibp` (**proved**, see the section above) | `GGIbpMain` | — | — |
| `lem:logZ` | `lem_logZ` (**proved**, 2026-12-24; general measurable setting of `eq:ruelle` under `RecFin` alone, explicit depth-only constant `cLogZ r = 2 E|log U_r|` from `TS_law`, `A_law`, `A_log`, `normOK`). Paper statement and proof updated. | `LogZ` | `eq:ruelle` (`TreeLaw`, `RuelleProof`) | — |
| (auxiliary) | `Pn_zero` (**proved**) | `Lower` | — | — |
| `lem:contactgg` | `lem_contactgg` | `ContactC` | `lem:ggibp`, `lem:logZ` | — |
| `thm:lowerall_k` | `thm_lowerall_k`, `thm_lowerall_k_unif` (varying matrices with uniform trace bounds) | `LowerAll` | `lem:contactgg`, `lem:finsync`, `lem:skew_vanish`, `lem:onesided`, `lem:sumrule` | — |
| Finite outer sets after `thm:lowerall_k` | `lowerall_ground` | `GroundBounds` | `lem_exchange`, `thm_lowerall_k` | — |

### Product sets at every temperature (`sec:product`, `app:cavity`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `lem:functionals` | `lem_functionals_a_psi` (proved, `PsiExt`), `lem_functionals_a_in` (proved, `TinQuadLip`), `lem_functionals_b`, `lem_functionals_c` | `Types`, `PsiLip`, `PsiExt`, `TinLip`, `TinExt`, `TinQuadLip` | `lem:cascade` | — |
| `lem:gtype` | `lem_gtype_a` (proved, `GType`), `lem_gtype_b` (proved, `GTypeB`), `lem_gtype_c` | `Types`, `GType`, `GTypeB`, `GTypeC` | `lem:functionals` | — |
| `lem:usc` | `lem_usc` | `Usc` | **proved** (2026-12-24), no `sorry`. Finiteness (`Snu_finite`): `A = 0` and the Lipschitz bound on `𝖳_in`; `B = 0` and `g_ν ≥ 0`, from `ψ_f` Loewner-monotone at fixed depth (`psiStep_mono`: interpolation derivative `tlt_HDI` + Gram level averages ≥ 0, `HOK.lev_gram_nonneg`), so `lem:functionals` (c) is not used. Upper semicontinuity (`Snu_usc`): near-maximisers, Helly's selection theorem for `𝒬` (`helly_QP` in `Helly.lean`: rational diagonal limit via compactness of a countable product, right-continuous regularisation by polarization of `inf_{d>s} wᵀg(d)w`, a.e. convergence off countably many jumps, dominated convergence; closed sets containing the values eventually contain the limit), joint continuity `Pnu_tendsto`, limits `⪯ Q_ν` (`le_of_closure`). Continuity at interior `ν` for Lipschitz `u` (`Snu_lsc`): `(1−‖ν'−ν‖_∞/min ν)B ∈ 𝒬_{⪯Q_{ν'}}` and Helly limits of near-minimisers in `𝒬_{⪯Q_L}`. Paper proof rewritten to this route | — |
| `lem:huber` | `lem_huber`: **proved** (via `ruelle_log`, 2026-12-24, `Huber.lean`, `Genuine.lean`, `HuberIn.lean`; sorry-free form `lem_huber_of` with `eq:ruelle` as the hypothesis `RuelleFact`; statement strengthened the same day to match what (c) needs: the bound on the inner functionals at every `ν ∈ 𝒫(Λ)`, not only at types). Explicit `ε(T) = (16/λ² + 2C_H²k²C₄)/T²` (`epsH`), now in the paper's statement. Lipschitz bound and `u_T ≤ u` (`uTr_lip` via `‖𝖧^{1/2}y‖`, `uTr_le_quadU`). Free energies (`fnu_gap`, no `sorry`): Jensen per row (`log_sum_gap`, `gap_pt`, summed over all rows, so no exchangeability), Gibbs tail (`gibbs_tail`, `row_bound`), fourth moment with the row resampled (`Pw_expect`, `row4`, `gauss_lin4`). Inner functionals (`tinStep_gap` at each depth `r ≥ 1`, `tinQ_gap` in the limit by `lem:functionals` (a)): `eq:ruelle` writes `𝖳_in` as `−λ⁻¹E log ρ(e^{−λu})` for `ρ = Σ_γ v_γ δ_γ ⊗ N(0,I)`; `eq:ruelle` with a constant leaf gives `Σ_γ v_γ = 1` a.s. (`rpcW_sum`: a non-summable family has `tsum = 0` in Lean, so `log(2Σv) = 0 ≠ log 2`), the marks along a branch have the law `brLaw` (`markLaw_map_br`), so `E Σ_γ v_γ g = E g` (`lintegral_rpc`); measure forms of the tail and Jensen bounds (`huber_meas`, `log_int_gap`, `exp_neg_int_le`); `E(yᵀHy)² ≤ C_H²k²C₄` for the field with covariance `Q_ν`, diagonal `≤ 1` (`yF_four`, `Qty_diag_le`); finiteness of both recursions (`TinExt.lip_leaf`; `recFin_quad` from `xrec_quadK`); measurability of `logZT` (`measurable_logZT`). Paper proof rewritten to this route. | `Cavity`, `Huber`, `Genuine`, `HuberIn` | `eq:ruelle` (proved) | — |
| `lem:cavconc` | `H_dev`, `field_dev`, `Uterm_bounds`, `Utot_int_small` | `CavConc`, `CavField`, `CavG` | `lem:logZ`, Gaussian Poincaré, Poisson deviation | — |
| `lem:cavoverlap` | `sync_B`, `skew_B`, `Gam_small`, `epsO_of_dev` | `CavSync`, `CavE`, `CavF` | `lem:ggibp`, `lem:finsync`, `lem:skew_vanish` | — |
| `eq:tilt`, fresh-field comparison | `tilt_cmp`, `mm`, `core`, `step`, `lev_prod` | `CavTilt`, `CavMM`, `CavCore`, `CavStep`, `CavAdd` | truncation, polynomial approximation and product recursion | — |
| `lem:cavrow`, `eq:Abound` | `row_step`, `row_shift`, `row_conc`, `eCI_of_epsO`, `rowLim_B`, `SbB_le_QL`, `SbB_tr_le` | `CavRow`, `CavRowC`, `CavF` | one-observation law, Poisson shift | — |
| `lem:cavinc` | `inc_cmp`, `old_law`, `old_col`, `new_col`, `bridge_log`, `bridge_avg`, `transfer` | `CavInc`, `CavOld`, `CavNew`, `CavBr`, `CavI` | Taylor and Gaussian estimates, `eq:tilt` | — |
| `lem:cavfun`, `eq:cavV` | `FV_new`, `Fe_shift`, `main_inc`, `vOld_eq_sum_fE`, `neg_vInc_div_le` | `CavVal`, `CavJ`, `CavG` | `lem:cavrow`, `lem:cavinc`, `eq:gnu` | — |
| `lem:cavcons` | `FL_new_dpsi`, `FL_new_nu`, `cons_rho`, `cons_nu`, `main_inc` | `CavVal`, `CavJ` | exchangeability and `transfer` | — |
| `eq:cavloc`, `eq:cavfinal` | `half_vk_jensen`, `Ups_nuB_le`, `extract_step_r`, `cav_limit_c` | `CavLoc`, `CavG` | `lem:typemod`, half penalty, selection, Helly compactness | — |
| `thm:matrix_typeall` | `thm_matrix_typeall_a` | `TypeAllA` | `thm:lowerall_k`, `lem:functionals`, `lem:huber` | — |
| | `thm_matrix_typeall_b` | `TypeAllB` | the cavity lemmas, `lem:gtype`, `lem:typemod` | — |
| | `thm_matrix_typeall_c`: **proved from (a), `lem:usc`, `lem:huber`** (2026-12-24, `TypeAllC.lean`; sorry-free form `thm_matrix_typeall_c_of` with these as hypotheses). Paths of `𝒬` are integrable (quadratic forms monotone on `[0,1)`, entries by polarisation, `QP_frob_ii`), so `ipP` is linear there and `eq:hyperplane` makes `A_*` a minimiser (`hyperplane_min`, `Pnu_le_Snu`); the quadratic case truncates with `lem:huber`, the truncated loss being `Loss.OK` with `Q_L = k c² I` (`lip_OK`). (b) is not used | `TypeAllC` | (a), `lem:usc`, `lem:huber` | `Hyperplane` |
| `cor:statbound` | `cor_statbound`: **proved from (b)** (2026-12-24, `StatBound.lean`; sorry-free form `cor_statbound_of`). Types `ν_p` within `|Λ|/p` of `ν` (`exists_type_near`, rounding down at all but one point); `F^μ_n ≤ F_{n,ν_p}` (`SBSet.Fmu_le_Fnu`, with integrability of the full log-partition function); `n⁻¹E min Φ ≤ F^μ_n` at every `n` (`SBSet.EgsV_le_Fmu`). Paper proof now names the choice of `ν_p` | `StatBound` | `thm:matrix_typeall`(b) | — |
| `hyp:Ctype_k` | `HypCtype` (definition) | `Product` | — | — |
| `lem:twopoint_k` | `lem_twopoint_k` (formula) **proved** | `TwoPoint` | `lem:functionals` (a), `lem:gtype` (a) | — |
| | `lem_twopoint_k_cvx` (`hyp:Ctype_k` holds) **proved** | `TwoPointConvex` | the formula | — |
| `cor:matrix_compact` | `cor_matrix_compact_ab` | `CompactAB` | proved (2026-12-24) from `thm_matrix_typeall_a`, `_b`, `lem_usc`, `lem_huber`, `lem_gtype_c` (sorry-free form `cor_matrix_compact_ab_of`, with these as `CompactInputs`). Route: grouping by type at every n (upper); Gaussian MGF of the L-Lipschitz `log Z_ν` (`gaussian_mgf_gaussV`) + log-sum-exp with s = n^{-1/2} (`integral_log_sum_exp_le`, `lower_types`), quadratic loss via Huber truncation and monotonicity of F in the loss, no event on ‖X‖; interior types via `lem:gtype`(c) + `HypCtype` ⇒ hyperplane (`hyperplane_of_convex`); boundary types via (1−t)ν+t·uniform and `lem:usc`; zero T via the exchange bound at every n (`FFG_exchange`, constant (p/n)log(1/min μ)/λ), a uniform lower bound on E min/n (`EgsV_ge`), Cauchy in λ | `HypCtype` |
| | `cor_matrix_compact_two`: **proved from (a)** and `lem_twopoint_k_cvx` (`prodMG` at `G = 0` is `prodM`) | `ProductCor` | (a), `lem:twopoint_k` | — |
| | `cor_matrix_compact_c_ub`: **proved from (b)** (2026-12-24, `StatBound.lean`; sorry-free form `cor_matrix_compact_c_ub_of`). `EgsK_le_EgsV`: the ground state over `Λ^p` is at most the one over the net at every `n` (continuity of the infimum over the compact `Λ^p`, `IsCompact.continuous_sInf`, for measurability), then `cor_statbound_of` | `StatBound` | `cor:statbound` | — |
| | `cor_matrix_compact_c_lim`: **proved from (a)** (2026-12-24, `StatBound.lean`; sorry-free form `cor_matrix_compact_c_lim_of`, the net limits as hypothesis). `EgsV_le_EgsK`: at every `n`, net ground state ≤ compact ground state + κ(a√(c₁(1+p/n)) + 2b c₂(1+p/n)), from E‖√pX‖ and E‖√pX‖² (no event on ‖X‖); the net limits are Cauchy, so their limit exists (paper proof rewritten to this route). `hne` unused | `StatBound` | (a) | `HypCtype` for the nets |
| `lem:nuc_red` | `lem_nuc_red_a` (**proved**; AM–GM `trace_msq_le` + Gram–Schmidt witness `exists_aligned`, no SVD), `lem_nuc_red_b` (**proved**; net over `S` instead of `M`, one good `ω` instead of a moment bound on `‖X‖`, see the header of `NucRed.lean`) | `Product`, `NucRed` | — | — |
| `lem:tinquad_k`, `eq:tinquad` | `lem_tinquad_k` **proved** (`TinQuadK`); `lem_tinquad_scalar` **proved** (`TinQuad`) | `TinQuadK`, `TinQuad` | — | — |
| `cor:matrix_gramshell` | `cor_matrix_gramshell_ub`: **proved from (b)** (2026-12-24, `GramShell.lean`; sorry-free form `cor_matrix_gramshell_ub_of`): `nuc_upper` at every size with `k ≤ n`, `H_M ≻ 0` (`HM_posDef`), `nucVal` = ½tr M⁻¹ + `EgsV` (`nucVal_eq`), then `cor_statbound_of` | `GramShell` | `lem:nuc_red`, `cor:statbound` | — |
| | `cor_matrix_gramshell_lim`: **proved from (a)** (2026-12-24, `GramShell.lean`; sorry-free form `cor_matrix_gramshell_lim_of`). Lower bound via `nuc_net` (split out of the proof of `lem_nuc_red_b` in `NucRed.lean`: for each ε a finite set of `M ≻ 0`, independent of `n`, of which one is ε-optimal for all large `n`); upper bound by `nuc_upper` at one `M`; sizes with `n < k` handled by `max n k` | `GramShell` | `lem:nuc_red`, `cor:matrix_compact`(a) | `HypCtype` |

### The hypercube (`sec:cube`, `app:amp`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `thm:cubelimit` | `thm_cubelimit`, `thm_cubelimit_of` | `CubeLimThm` | `thm:matrix_typeall`, `lem:tinquad_k`, `lem:gtype` | — |
| `lem:ampse` | `lem_ampse` | `AmpSE` | **proved** using `ampSEFact` | — |
| `prop:ampcube` | `prop_ampcube` | `AmpCube` (proved) | `lem:ampse` | — |

## Tools for the recursive form of the cascade

These files contain general tools and no claim of the paper. Everything in them is proved. They hold for any depth, any
number of columns, and any marks whose laws have all exponential moments.

- `RecLip.lean`. If the leaf value is Lipschitz in the marks, so is every level of the recursion, with the same constant,
  and all exponentials are integrable (`LipB.xrec`, `recFin_of_lip`). The recursion maps a sum of independent terms to a
  sum (`xrec_add`), which gives `eq_split`.
- `RecAvg.lean`. Tilted averages: gluing two branches (`spl_mp`), `E[W_{l+1}⋯W_r | 𝒢_l] = 1` (`mass_one`), the tower property
  (`tilt_tower`), and the level averages of a Gram overlap: positive semi-definite, non-decreasing in the level, bounded
  (`level_psd`). This gives `lem_cascade_iii`.
- `RecCont.lean`. Continuity of all these averages in a parameter, by dominated convergence (`lev_gram_tendsto`). This gives
  `lem_cascade_iv`.
- `RecPair.lean`. One replica given `𝒢_l` as a probability measure (`brM`), so `lev` and `condPair` are linear, monotone and
  satisfy Cauchy–Schwarz. `StatePair.lean` applies this to the overlaps of a state. This gives `lem_onesided`.
- `RecDer.lean`. The derivative of the recursion in a parameter is the tilted average of the derivative of the leaf
  (`hasDerivAt_casc`).
- `RecIbp.lean`. Gaussian integration by parts along the recursion (`ibp_tlt`, `eq:ibpcasc` in the paper), also given `𝒢_a`
  (`ibp_dcond`).
- `GaussDer.lean`, `StateDer.lean`. The derivative of `E log 𝒵` along a curve of states with positive definite increments
  (`Sys.Good.hasDerivAt_casc`, `eq:statederiv` in the paper).
- `HighT.lean`, section *Tools for `eq:cubeTout`*. Change of variables in the marks (`xrec_map`, `casc_map`: if the leaf
  sees each mark through a measurable `φ`, the recursion is that of the image laws), restrictions of Gaussian marks to
  disjoint sets of coordinates are independent (`indep_restr`), sums of Lipschitz leaves (`LipB.sum`), the hypercube
  average `E_R e^{c tr(gᵀR)} = ∏_i cosh(c g_i)` (`cube_avg`), and `msq` of a `1 × 1` matrix (`msq_one`). With `xrec_add`
  these give `eq_cubeTout`: the recursion of `Σ_i log cosh(c g_i)` is the sum of `p` copies of the scalar recursion. `casc_map`
  with `φ = Prod.fst` also gives `Pn_zero`.
- `PathInt.lean`. Continuity in the state, the mean value theorem on segments (`Sys.Good.mvt`), the regularisation
  `a + ε(l+1)I`, and integration along Lipschitz paths (`Sys.Good.integral_path`). This gives `lem_sumrule_a` and `lem_sumrule_b`.

## What formalising changed in the paper

`lem:skew_vanish` (2026-12-23). Step 2 of the proof now defines `H_l` explicitly and gets `ζ_{l+1}C_l ⪯ H_l ⪯ C_l` from
Jensen's inequality. The earlier text differentiated the recursion twice in the field (not justified there) and used a
backward induction. The statement is unchanged.

`lem:sumrule` (2026-12-23). The paper now has the proof used in Lean. It integrates by parts along the recursion `eq:ruelle`.
The earlier proof truncated the tree and approximated `π` by finitely supported measures; neither step is needed. Part (b)
is now stated at every `t ∈ [0,1]`, not only for `t = 0`, `a = b = 0` and for `t = 1`.

## Thermal and skew overlaps

`Skew.lean` proves the two inequalities of `eq:skew_vanish` for an abstract cascade (`skew_le_thermal`,
`skew_thermal_bound`): marks in a normed space with exponential moments, an exponent `H` with `HOK` (Lipschitz in the marks),
observables `s_α` with `Σ_α s_α² ≤ N C_S`, and, at each depth `j ≥ 1`, coordinates `g_{jα}` of the marks with Gaussian
integration by parts in directions `v_{jα}` along which `H` moves by `Σ_γ T̃_{jαγ} s_γ` and the `s_γ` do not move, with
`T̃_j` symmetric and `‖T̃_jᵀw‖² ≥ μδ‖w‖²`. `SkewVanish.lean` checks these for the marks `M × ℝ^{N×k}` of `eq:genGibbs`
(`expMom_skLaw`, `ibpDir_skLaw`, `hok_skH`, `dirD_skH`, `skTt_low`) and proves `lem_skew_vanish` with the constant
`5√k C_S²[(μNC_S)^{−1/3} + (2δ)^{1/3}]` of the paper.

Route (Steps 1–4 of the paper's proof): `stepone_alg` and `condPair_frob_le` (Step 1), the explicit `Hm` and `Hm_bounds`
(Step 2, Jensen only), `step3` (Step 3: one scalar Cauchy–Schwarz against `A(g − Ẽg)`, `A = H T̃⁻¹`, from the IBP identities
`ibp_mean`, `ibp_cross`, `ibp_two`), `sum_frob_Cm` with the telescoping and `level_sum_bound` (Step 4).

**Measurable data.** `SkewGeneral.lean` proves both inequalities with the same constant assuming a nonzero finite spin measure, probability mark laws, joint measurability, the finite recursion `RecFin`, the size bound and the covariance increment bound. It also treats $C_S=0$. No norm, moment condition or separability is imposed on the ordinary marks. The observable may depend on their root coordinate.

1. `SkewCode` generates every measurable real exponent by successive pointwise limits of regular functions of bounded measurable codes. `SkewTransport` transports the recursion, branch weights and two conditional draws through such a code.
2. `SkewPass` controls the recursion of a maximum and proves convergence of the normalized densities. `SkewTest` passes limits through both conditional draws. `SkewStat` handles the moving conditional center, and `SkewForm` supplies continuous tests for the two squared norms.
3. `SkewFixed` clips at fixed height before passing to the sequential closure, then removes the clip using the maximum of the original exponent and the independent field term as an envelope.
4. `SkewRoot` replaces only the ordinary root mark and proves the finite-recursion and integral identities needed for disintegration. `SkewGeneral` integrates the fixed-root bounds and returns the original `pairB` statements.

`lem_skew_vanish_theta` (`eq:thetap`, `SkewTheta.lean`) applies the abstract bound directly to the state cascade, with the
exponent `S.Hn` (zero off `I_R`), `s = R`, the coordinates of `g` at depth `j` as directions and `T̃_j = −λ√α (δ_{ii'}T_j)`;
`eq:Wsplit` is `lev_split`. It holds under `S.Good` and `SEps` alone (the stub's `1 ≤ r` is not needed); the case
`tr Q_R = 0` is treated separately.

## `thm_upper_brouwer` (a), (b) (proved)

The paper's paths `A_l(t) = ℓ_l(state)` (for (a) and the second bound of (b)) and `B_l(t) = ρ_l(state)`, `B_r = Q_R` (first
bound of (b)) are ODEs. `Euler.lean` replaces them by Euler schemes, as the paper already does in (c): the velocity is frozen
at the last node of a grid of mesh `1/N` (`eNode`, `ePath`, `lipPath_clamp`), the sum rule is applied to the piecewise
linear path (`euler_sumrule`), and the error `⟨ℓ_l(s) − ℓ_l(s_j), ρ_l − B_l⟩` is small by uniform continuity of `ℓ`, `ρ`
(`lem_cascade_iv`) on a compact box of states (`unif_cont_state`, `isCompact_boxS`; the product topology on `ℕ → 𝕊_k` is
handled through `state_unif`). The retained field is `eps0`, `e_l = ε(1 + lδ)I`, and the path stays in `𝔖_ε`
(`ePath_SEps`). `approx_follow_L` / `approx_follow_R` give, for every `κ > 0`, a point with `|𝔽_n − 𝒫| ≤ err + κ`.
The suprema and infima in the statements are of bounded sets (`Sys.Good.P_bdd`, from continuity of `𝖳` on the compact
box). The proof in `paper5.tex` now describes the Euler scheme.

## `thm_upper_brouwer` (c) (proved)

`BrouwerC.lean` follows the paper's proof. The levels `0, …, r` form the finite-dimensional space `Lev r k`
(`embL`, `resL`), where `𝒦_A`, `𝒦_B` are compact and convex (`isCompact_KAf`, `convex_KBf`). The regularised objective
`obj = 𝖳[A, B_end] + ℬ(A, B) + η|A|²` has a unique minimiser `amin` on `𝒦_A` (`obj_min_unique`, from `hyp:Cjoint`, linearity
of `ℬ` in `A`, and the parallelogram identity for `|·|²`). `amin` is continuous because its graph is closed and `𝒦_A` is
compact (`amin_contOn`, Mathlib's `continuous_of_isClosed_graph`). `follow_R_gen` is `approx_follow_R` for any admissible
outer velocity field, with a step size `N` that does not depend on the field. The nodes of the scheme are continuous in
`B_end` (`node_contOn`), so `B_end ↦ B̄` (`PhiE`) is a continuous self-map of `𝒦_B`. It has a fixed point by
`GaussianComparison.Brouwer.brouwer_convex` (`Topology/BrouwerConvex.lean`: compact convex sets in a finite-dimensional normed
space, from the closed-ball theorem `brouwer` of `Topology/Brouwer.lean` via the metric projection `cproj` and
`toEuclidean`). The closing step uses that `ℬ(A', ·)` is linear for each fixed `A'`, instead of the paper's concavity of
`m_η` (the two are equivalent). Then `κ, η → 0`.

## `thm_upper_brouwer` (d) (proved, `upper_approx`)

For `Φ_R = Φ`, `𝖳 = 𝖳_out + 𝖳_in` (`eq_split`), so the minimiser does not depend on `B_end` and no fixed point is needed.
`follow_R_gen` accepts any velocity field that is monotone with bounded entries (`VelOK`), with no continuity. So the outer
velocity is a `κ`-minimiser of `A ↦ T̂[A] + ℬ(A, ρ(s))` chosen pointwise (`VAapx`, among truncated paths), and `T̂` need
only be convex and within `ζ` of `𝖳_out` on `𝒦_A`. Jensen for `T̂` and linearity of `ℬ(A', ·)` close the argument with
cost `2ζ`. Used for `thm:matrix_hj_slice` (b) and, in the paper, for `thm:highT` (b).

## Stationary bound and passage to the limit

The perturbations involve only the type and the Gram kernels of the assignments. The reference system has Poisson mean $\alpha p$ and scale $(p+1)^{-1/2}$. The single-observation law determines the two gradient moments and mean Hessian. For each tolerance the coefficients multiplying the mean discrepancies are chosen before the depth and the perturbation list. The size threshold may depend on both.

1. `CavLoc` proves `typemod_penalty` before the penalty coefficient is chosen. The same `PenCond` controls both the comparison with the prescribed type and the estimate with half the potential.
2. `Cav.extract_step_r` averages over the perturbation parameters and telescopes in the size. `Cav.cav_limit_c` takes the depth to infinity, retaining the positive perturbation.
3. `CavSmooth` chooses the penalty for each scale, with a lower bound of one. The penalty estimate forces the selected types to converge to the target. `Cav.stationary_limit` uses Helly compactness and `dgnu_tendsto_L1` to pass to the limit in both the value and the stationarity equation. `CavUpper` obtains a single pair for the limsup.
4. `CavMoll` bounds the third-order Taylor remainder by differentiating a compactly supported convolution. `CavGrad` preserves the matrix bound by integrating directional differences. `CavApprox` transfers uniform loss errors, and `CavLip` gives the Lipschitz case.
5. `Cav.trunc_smooth` mollifies a Huber loss and shifts it up by a vanishing constant. The squared gradient is bounded by `truncM H` times the shifted loss. `SbB_tr_le` then gives the common matrix cap used by `TypeAllB`. The Huber estimates and `upper_approx_loss` give the quadratic case.

## Further proof notes

`lem:functionals` (a) for `ψ_f` (2026-12-24). Proved in `PsiExt.lean` from `PsiLip.lean`. At a fixed depth `psiStep_lip` is Guerra's
interpolation with doubled marks, the derivative being computed by `ibp_tlt`. Levels with zero increment do not change the recursion
(`xrec_refine`, `psiStep_refine`), so two depths are compared on the common refinement `(R+1)(R'+1)` (`psiStep_dist`). Paths are
approximated by their left samples: `‖q(s) − q(lδ)‖_F ≤ k tr(q(s) − q(lδ))` and the traces telescope, so the error is at most
`kδ(T − tr q(0))` (`WPath.L1d_smp`). Right-continuity is not used. Measurability of `s ↦ ‖q(s) − q'(s)‖_F`, needed for the
Lipschitz bound, comes from the monotone quadratic forms `vᵀq(s)v` by polarisation. The paper's proof now has the approximation
sentence.

`lem:functionals` (a) for `𝖳_in^Q` (2026-12-24). The stub was removed from `Types.lean`; the theorem `lem_functionals_a_in`
(same statement) is in `TinQuadLip.lean`. It splits on `LipOrQuad`.
- *Lipschitz losses* (`TinExt.lem_functionals_a_in_lip`, constant `λc²k/2` for a `c`-Lipschitz `u` in the sup norm of `ℝ^k`).
  At fixed depth, for `u` bounded and `C²` with bounded derivatives (`SmB`), `TinLip.tinStep_lip_smooth` differentiates
  along `q + θ(q' − q)`; the leaf derivative is computed by Gaussian integration by parts (`av_ibp_leaf`), the level terms
  by `tlt_HDT`. A general Lipschitz `u` is clamped to `[−T,T]` (`clampU`) and mollified (`smB_mollify`, `W2/Mollify.lean`);
  `|u − v| ≤ η` moves `𝖳` by at most `η` (`tin_close`), and `T → ∞` by dominated convergence (`tinStep_clamp_tendsto`).
  Refinement, samples and the extension are as for `ψ_f` (`tinStep_refine`, `tin_tendsto`, `tinQ_stp`, `tinQ_lip`).
  Continuity in `Q` uses a coupling bound for the leaf matrix, `|𝖳_A − 𝖳_{A'}| ≤ c·Σ|A − A'|·M(λcB)` with
  `M(K) = E‖ξ‖e^{(K+1)‖ξ‖}/E e^{−K‖ξ‖}` (`tinA_cov`), uniform continuity of `M ↦ M^{1/2}` on bounded PSD sets
  (`msq_contOn`, `SR_compact`), and the comparison through `Q₀ + ηI`, because `q_j ⪯ Q_j` need not lie below `Q₀`
  (`psd_small`, `tinQ_cont`).
- *Quadratic losses* (`TinQL.lem_functionals_a_in_quad`). Not the paper's former route (convexity in `λ` and
  `E⟨u⟩ ≤ ½tr(HQ)`): the step value has the closed form of `tinStepK_rec`, rewritten as `Tf`. Its derivative along a line in
  `(Q,q)` is computed with Jacobi's formula (`hasDerivAt_logdet`, from Mathlib's `det_one_add_smul`) and the derivative of
  the inverse (`hasDerivAt_trinv`), and rewritten by two summations by parts (`DrQ_eq_DnQ`, using `L_j − L_{j+1} = −ζ_j N_j`)
  so that every `Δ_i` carries the factor `δ`. Entry bounds `|S_j⁻¹|_{ab} ≤ λ tr H` and `Σ|M_{ab}| ≤ k tr M` give `DnQ_bound`,
  and the mean value theorem gives `Tf_lip`: joint Lipschitz bound in `(Q,q)` on `{tr Q ≤ b}`, constant
  `(c_H + c_H²kb)/(2λ)`, `c_H = λ tr H`. Refinement is exact by `tinStepK_formula`. The identity was checked numerically
  before formalising it. The paper's proof was rewritten to these routes.

`lem:gtype` (a) (2026-12-24). Proved in `GType.lean`. `g_ν(0) = KL(ν|μ)` comes from `ψ_f(0) = −log Σ μ e^f`, Jensen for `exp` and
the fields `log(ν/μ)` (on the support) and `−N` (off it). The Lipschitz bound and the bound `g_w(q) ≤ Σ_x log(1/μ_x) + ∫‖q‖_F` come
from `lem_functionals_a_psi`. For continuity in `ν` the paper cites Rockafellar Thm. 10.2. Lean uses an elementary argument instead:
`ν_j = (1−t_j)ν + t_j w_j` with `w_j` in the simplex and `t_j = ‖ν_j − ν‖/min_{ν_x>0} ν_x`, then convexity (`gnu_upper`).

**`lem:twopoint_k` (`TwoPoint.lean`).** The proof follows the paper. At fixed depth, `casc_lin` is the cascade Girsanov
identity. Adding `linB b` to a Lipschitz leaf shifts each mark by `ζ_l b_l` and adds `Σ_l ζ_l |b_l|²/2`. The proof uses
`CubeSM.gauss_shift` level by level. With `b_l = √2(q_l−q_{l−1})^{1/2}c`, `psiStep_two` gives
`ψ_f(q) = ψ^±_{f'}(dᵀqd) + δΣ_l cᵀq_l c`, where `f' = f + log 2μ − 2σ δΣ_l cᵀq_l d`. The scalar field is reached by
the level-dependent change of marks `ω_l ↦ u_l·ω_l` (`casc_mapL`), with `u_l` a unit vector along `(q_l−q_{l−1})^{1/2}d`.
The passage to general paths does not use continuity of `g_ν` in `q`. Its ingredients are:
- the sample convergence of `PsiExt.lean`;
- convergence of the Riemann sums `δΣ_l vᵀq(lδ)w → ∫₀¹ vᵀqw` (`WPath.riemann`, with error `‖v‖₁‖w‖₁(T − tr q(0))δ`);
- the bound `|ψ_f − ψ_{f'}| ≤ Σ_x|f(x) − f'(x)|` (`psiF_field_lip`, from monotonicity of the cascade, `casc_le_add`).

The supremum over `f` is then matched through the bijection `f ↦ f'` (`gnu_two`). For convexity, `q ↦ dᵀqd` and the
integrals are linear, `𝒬` is convex (`convex_QP`), and `g_m` is convex by `BMConvFact`.

**`eq:tinquad` (`TinQuad.lean`).** The scalar case of `lem:tinquad_k` does not use `lem:functionals`. At fixed depth the
recursion of the quadratic leaf stays quadratic (`xrec_quad`). The coefficient is `1/D_j`, with `D_j = 1/λ + F_j` and
`F_j = D(q_{j−1})`, and each level costs one scalar Gaussian integral (`gauss_sq`, from `HierCode.integral_exp_quad_lin`).
This gives `tinStep_rec`. On `[q_{j−1}, q_j]` the function `D(x) = δΣ_l(1 − max(x,q_l))` is affine with slope `−ζ_j`
(`Dx_piece`), and each piece of `∫dx/(1+λD)` is a logarithm (`piece_int`). Hence the formula holds exactly at every
depth (`tinStep_quad`). For the samples `B_r` of `B`, `0 ≤ D_{B_r} − D_B ≤ ∫(B − B_r) ≤ (T − B(0))δ_r` (`Dx_sub_DB`, via
`WPath.riemann`). Together with `|1/(1+λa) − 1/(1+λb)| ≤ λ|a−b|` this gives the limit. The paper's proof now notes that
continuity of `𝖳_in^1` is not needed here.

**`eq:tinquad_k` (`TinQuadK.lean`).** This is the matrix case, and it does not use `lem:functionals`.
* *Gaussian integral* (`gauss_mat`): `E exp(−½zᵀNz + b·z) = exp(½bᵀ(1+N)⁻¹b − ½ log det(1+N))` for `N ⪰ 0`. It is proved
  by the spectral theorem, the invariance of `gaussV` under orthogonal maps, and a product of scalar integrals.
* *One level* (`level_int`): the Woodbury identity (`woodbury`) and `det(1+ζAS⁻¹A) = det(S+ζΔ)/det S` (`det_level`,
  Sylvester).
* *Fixed depth*: the recursion (`xrec_quadK`) and the root average (`tinStepK_rec`). For a step path, `Σ_B = S_{j+1}` on
  the cell `j` (`sigB_stp`, by summation by parts `abelK`). Then `eq:tinquad_k` holds exactly at every depth
  (`tinStepK_formula`).
* *Limit*: for the samples `B_r ⪯ B` there are three orderings:
  * `Σ_{B_r}(s) ⪰ Σ_B(s) ⪰ (λH)⁻¹` (`sig_order`, `sig_psd`);
  * `Σ_B(0) ⪰ Σ_B(s)` (`sig_zero_sub`);
  * `Σ_B` is non-increasing (`sig_anti`).

  Together with `0 ≤ log det(S+E) − log det S ≤ c_H tr E` for `S ⪰ (λH)⁻¹` (`logdet_incr`), these control the first
  two terms and the integrand on `[η,1]`. Near `0` the integrand is at most `c_H(sb(s) − ∫_0^s b)/s²`, the right
  derivative of `s⁻¹∫_0^s b` (`tail_piece`, `tail_bound`). So `∫_0^η ≤ c_H(tr B(η) − tr B(0))` uniformly in `r`
  (`g_tail`, `int_term_bound`). The right-continuity of `B` at `0` is used here; the formula involves `B(0)`.

**`lem:logconc` (`LogConc.lean`).** The proof follows the paper, with these steps:
* *Hölder.* `convexOn_log_integral_exp`: `x ↦ log ∫ exp g(x,·)` is convex if `g(·,e)` is convex for a.e. `e` and all the
  exponentials are integrable.
* *Finiteness.* This step is not in the paper's original proof, and the paper now states it. `Φ` is Lipschitz and `I_R` is
  bounded, so the leaf exponent is Lipschitz for `‖Δy‖ + ‖ΔG‖ + Σ_l‖Δη_l‖` (`leafH_le`). A level of the recursion keeps the
  constant (`frec_lip`), so all the exponentials are integrable (`LipF.integrable_level`).
* *Leaf.* The norm bound for `𝖫_R` is proved row by row with Cauchy–Schwarz (`LL_row_le`, `LL_frob_le`):
  `λK|𝖫_R(G,η)|² ≤ c(|G|² + Σ_l|η_l|²)`. It uses `RᵀR = pQ_R`, `Σ_l (b_l − b_{l−1}) = b_r = tQ_R` and `c·1 − λKQ_R ⪰ 0`.
  `HessLe` is the convexity of `(K/2)|·|² − Φ`, so no second derivatives are needed. Convexity of
  `(c/2)|x|² − (λK/2)|𝖫_R x|²` comes from the quadratic-form identity (`QuadId.convexOn`).
* *Recursion.* `fhat_convex` is a downward induction, using the identity `χ_{l+1}(…, update η (l+1) v) = χ_l + (c/2)|v|²`
  (`chiL_update`).
* *Conclusion* (`pot_convex`). It uses `δ(r+1) = 1`, `c ≤ 1`, and `D_l⁻¹ ⪰ 0` from `SEps` (`dinc_psd`).

The constant `c` may be any number with `λK‖Q_R‖_op ≤ c ≤ 1`. The paper's statement now says so.

`lem:gtype` (b) (2026-12-24). Proved in `GTypeB.lean`, without `lem:functionals` (b), convexity of `f ↦ −ψ_f` or the
Fenchel–Moreau theorem. At depth `r` (samples of `q`), with `φ_r(f) = −ψ_f` and `ν_r(f)` the law of `x`:
(i) the tangent line `φ_r(f') − φ_r(f) ≥ ν_r(f)·(f'−f)` (`phR_tangent`: Jensen at the leaf, `tlt_sub_le`);
(ii) the density ratio `ν_r(f')_x ≤ e^{2c} ν_r(f)_x` for `max|f'−f| ≤ c` (`nuR_ratio`: by `lgW_sub` the density of a
replica is `exp(H − δΣ_{i=0}^r X_i)`, and `xrec_le_add` moves each `X_i` by at most `c`), uniformly in `r`;
(iii) hence the bracket `ν_r(f)·h ≤ φ_r(f+h) − φ_r(f) ≤ ν_r(f)·h + (e^{2c}−1)Σ|h|` (`phR_bracket`).
With `h = ε1_x`, `ν_r(f)_x` is within `e^{2ε}−1` of a convergent difference quotient, so it is Cauchy (`tendsto_of_bracket`,
`nuR_tendsto`); `ν*` is in the simplex and the bracket holds in the limit (`psiF_bracket`). Equality in `ψ_f ≤ g_ν − ν·f`
makes `ν` a subgradient at `f`, and the upper bracket with `h = ±ε1_x` forces `ν = ν*`. The paper proof was rewritten
to this route.

`lem:ampse` (2026-12-24). Proved in `AmpSE.lean` using `Cascade.ampSEFact`, for bounded Lipschitz `w` and `h = h_T`.
* *The iteration is an AMP with memory* (`amp_rep`, `amp_y_SE`, `amp_u_SE`): `f^j = F_j(u⁰,…,u^j)` (`Fq`, `Mq`, `Dq`),
  `g^j = −Σ_{i≤j} c_i y^i`, with `b_{jj} = χβ_j`, `b_{j,j−1} = −χβ_j` (`j ≥ 2`), `b_{00} = √τ`, other `b = 0` (`bOn`),
  and `c̃_{js} = −αc_s`. `amp_Xm` is the identity `Xm^{j+1} = Σ_{i<j}(1 − χβ_{i+1}c_i)y^i + y^j`.
* *The walk* (`lawU_eq`): `lawU C_U` is the law of `U_0 = ξ_0`, `U_i = √τ(ξ_1 + ⋯ + ξ_i)` under `gInf ℕ`
  (`gaussCov_eq_map_of_mul_transpose` with the lower-triangular `Awalk`; `C_U ≻ 0` from its determinant).
* *The equations for `C_Y`, `C_U`* (`CY_eq`, `CU_eq`): independence of coordinates under `infinitePi` (`gInf_indep`)
  and `E h_T(√τξ) = 0`.
* *Onsager coefficients* (`onsager`, `b_eq`): `w` is not differentiated. The walk law has a density (`gaussV_ac_fin`,
  invertible linear map `Lwe`), so Rademacher gives a.e. differentiability (`ae_diff_walk`), and dominated
  differentiation (`hasDerivAt_int_shift`) identifies `E ∂_s F_j` with the derivative at `0` of `E F_j(U + εe_s)`.
  Since `U + εe_s = U(ξ + εζ_s)`, this is `A(ε)g(κε)` with `A` continuous, `g(0) = 0`, `κ ∈ {1, −1, 0}`
  (`hasDerivAt_mul_zero`).
* *(ii), (iii)* from the `W₂` statements with the test functions `φ(M_K(x))` (`growth_comp`) and `(Σ d_j x_j)²`
  (`quad_diag`, `EK_eq`).
The paper's statement now says that `w` is bounded and `a_j > 0` (both used), and its Onsager paragraph follows this route.

**Route of `prop:ampcube` (`AmpCube.lean`).** Rounding `σ = sign(m^K)` with `(sign x − x)² = (1 − |x|)²`, so the
rounding error is the average of a continuous function and `lem_ampse` (ii) applies without an atom argument. The operator
norm: `opnorm_tail_exp` (exponential tail) plus Borel–Cantelli along strictly increasing sizes. The approximation
`w_ε = ((1 − m²)_+ + ε)^θ − ε^θ` (Lipschitz, values in `[0,1]`, jointly continuous in `(ε, m)`) and `h_k = h_{k+1}`; the chain
converges pointwise and is dominated by `√τ Σ_{i<j}|ξ_i|`, so `a_j`, `χβ_j`, `𝓔_K`, `d_K` converge by dominated convergence.
Expectation: `E(V₁/n)² ≤ E n⁻¹|X𝟏|² = 1`, a subsequence with strictly increasing sizes realised on `Measure.infinitePi`, and
the truncation `v ≤ c + min((v − c)_+, M) + v²/M`.

**`thm:conc_k`.** `ConcMain` assembles the concentration bound. `ConcStep1` gives the conditional variance decomposition, `ConcAbs` and `ConcInv` supply the abstract and invariance estimates, and `ConcBlocks` gives the block estimate and the choice of block size.

### Relaxed hypotheses

`averaged_path` requires one sequence with vanishing errors and a nonpositive scaled limsup. `kernel_nonpos_iff` gives the pointwise test. `sum_on_support` restricts the positive-temperature sum. [NearType](../GaussianComparison/Cascade/NearType.lean) gives the near-infimum upper witness, defect and temperature-sequence arguments. `compact_net_sequence` needs only convergence of the net ground states. The [Jensen proof](../GaussianComparison/Cascade/Jensen.lean) uses a lifted continuous mixture, charging the defect once. [HJC11](../GaussianComparison/Cascade/HJC11.lean) proves that a Lipschitz gradient and the matrix gradient constraint imply the global Lipschitz and quadratic support conditions. [HJSmooth](../GaussianComparison/Cascade/HJSmooth.lean) retains the temperature range of (a). Part (b) retains its own regularity conditions.
