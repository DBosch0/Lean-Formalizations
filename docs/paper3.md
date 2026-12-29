[← Back to README](../README.md) · [Paper PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf) · [Scripts](https://github.com/DBosch0/Papers/tree/main/paper3/python) · [Results](https://github.com/DBosch0/Papers/tree/main/paper3/results)

<a id="paper-III"></a>
# Paper III — The Limit of Non-Convex Gaussian Min–Max Problems: First Moments, the Spectrum, and Condensation

**Status.** The main proofs are in `Limit/`. The revised comparison uses `Cascade/SymPathNS` and `Cascade/NoSyncCor`. Lean proves the [edge estimates](#edge-estimates) directly for the Gaussian law and uses them in `prop_rootcond_b_gaussian` and the [joint replica results](#joint-replicas). At the auxiliary endpoint with outer scale √(n/p) the proof averages over the Gaussian roots and the random code without spectral assumptions for both Gibbs sampling and hard minimisation.

The [statement review](paper3-scope.md) explains the exact finite-size normalisation and the boundary derivatives. The earlier fixed-scale results remain available. The axiom audit checks the Lean proofs. It cannot establish that their types express the full paper claims.

Statements were transcribed from `paper3.tex` (the paper version, not `notes/paper3_notes.tex`). The Lean names
follow the paper's labels (`thm:hierid` ↦ `thm_hierid`). Where one label holds several statements, the Lean name has
a suffix (`prop_fixedcode_a`, `prop_fixedcode_b`), or there is a finite-`n` and an asymptotic version
(`prop_fm_finite`, `prop_fm`).

### Scope of the formal proofs

- [HierTree](../GaussianComparison/Limit/HierTree.lean) identifies the recursive averages with the random Ruelle tree for every strictly increasing finite grid at positive depth. [HierLandscape](../GaussianComparison/Limit/HierLandscape.lean) averages the fixed and adaptive identities over any independent landscape with measurable, integrable entries.
- [SpectralChoice](../GaussianComparison/Limit/SpectralChoice.lean) gives a measurable rectangular SVD. [SpectralModel](../GaussianComparison/Limit/SpectralModel.lean) constructs the independent Haar model of the Gaussian law. [SpectralIII](../GaussianComparison/Limit/SpectralIII.lean) gives the conditional product law at all positive row dimensions under the independent Haar factorisation. [RankExtended](../GaussianComparison/Limit/RankExtended.lean) includes the empty feasible set in the extended-real rate.
- [Planted](../GaussianComparison/Limit/Planted.lean) works in coordinates aligned with the planted directions. [PlantedRandom](../GaussianComparison/Limit/PlantedRandom.lean) proves the almost-sure optimised upper bound for i.i.d. uniform codes, one per dimension. The edge upper bound follows from the pure-code limit.
- [HierZero](../GaussianComparison/Limit/HierZero.lean) computes the zero-variance pure-code limit and proves that allowing this endpoint leaves the infimum unchanged.
- The [direct edge argument](#edge-estimates) supplies (E1) and (E2) for the Gaussian law. The stronger spacing and rigidity inputs to the alternative route remain unproved here. The [replica results](#joint-replicas) concern the two endpoints only.

**What is excluded.** The conjectures (`conj:positivity`, `conj:hier`), the open problems (`prob:upper`, `prob:cube`,
`prob:parisi`), the remarks, and every numerical claim. These include the tables, the strict inequalities
`√s_q < √s_lm < x_lift`, the value `α_KM ≈ 0.8330786`, the check of the hypothesis of `prop:cubesm`, and the
`conj:hier` check of `prop:hiercoupled`'s table. Where a theorem is exact but a comparison after it is numerical, only
the exact part is stated.

## How the Lean statements are formulated

The headers of the files give the details. In brief:

- *Concrete model.* This is Paper II's model (`Static/Model`). The noise is one standard Gaussian vector
  `ω : Noise n p k → ℝ`, read as `(√p X, g, h)`. `V₁ = Vt Â B̂ S_L S_R f 1 ω` and `V₀^A = Vt Â B̂ S_L S_R f 0 ω`,
  with `Â` a factor of `A` and `B̂` a factor of `Q_R` (`Setting.lean`). Index sets are sets of matrices, and `min max`
  means `inf sup` (`mmSet`). A finite outer set is the range of a code `Rf : Fin M → Mat p k`.
- *Asymptotics.* Sequences are indexed by `j : ℕ`, with sizes `n j`, `p j` (`Sizes α n p`: `p → ∞`, `n/p → α`). The
  conclusions use the predicates `ConvProb`, `ConvL1`, `ProbTo0`, `ProbTo1`, `LiminfGe`, `LimsupLe`. A `limsup`
  bound `≤ c` is written as "eventually `≤ c + ε` for every `ε > 0`".
- *Random codes and spheres.* The uniform law on the sphere of radius `√p` is the law of `√p g/|g|`
  (`shellUnif`). The pure random code is `PureCode` (`Codes.lean`).
- *Marchenko–Pastur.* `mpLaw' α` is given by its density (`MP.lean`). The rates `I`, `I_q`, `s_γ`, `s_q`, `c_s` are
  explicit `sInf`/`sSup` expressions.
- *Haar measures and the SVD* (`Spectral.lean`). These enter through invariance (`IsHaarO`, `IsHaarSO`) and an
  abstract model `UΔVᵀ` of `X` (`SVDModel`; `U`, `V`, `Δ` mutually independent, stated as `(U,V) ⊥ Δ` and
  `U ⊥ (V,Δ)`). Conditional probabilities given `𝔖 = σ(Δ, det U, det V)` are
  conditional expectations with respect to a `comap` σ-algebra.
  `measurable_svd` selects a pair of orthogonal frames from a closed relation with compact fibres, including repeated singular values. `gaussian_svd` samples the resulting diagonal independently of two Haar frames and proves that recomposition has law `Xlaw`.
- *Angular rates* take values in `EReal`, with `−(1/p) log 0 = +∞`.
- *Nested Gibbs measures* (`Transport.lean`, `Hier.lean`) are Paper II's `Fnest`, `wt`, `avgPair` and `avgSame`. Both sides of the one-level lifted inequality and the Gaussian transport family are conditional on f. In particular the characteristic is built from conditional expectations. `prop_inner_feasible` gives the right derivative on a feasible ray, including singular B.
  Gaussian fields with a prescribed covariance are written `gaussCov C`, the law of `U D^{1/2} g`.
- *Ruelle cascades.* [CascadeLaw](../GaussianComparison/Cascade/CascadeLaw.lean) proves the Poisson-tree log and pair identities with split masses ζⱼ₊₁ − ζⱼ. The uniform grid remains available for Paper V.
  In [HierTree](../GaussianComparison/Limit/HierTree.lean), `treeLog_eq` and `treePair_eq` identify the recursive free energy and pair law with the random tree. The paths agree up to the split and have independently tilted tails. `hierTreePair_eq` specialises this to the nested Gibbs weights.
  [HierLandscape](../GaussianComparison/Limit/HierLandscape.lean) interchanges the landscape and interpolation integrals while preserving the explicit finite-temperature error. It also integrates the original two-replica endpoint and proves the upper bound from an averaged sign.
- The older array statements remain available in `Limit/SymPath` with their original hypotheses.
- *Operator norms and `λ_min`* are replaced by Loewner bounds, as in Paper II.
- *Formulation and proof choices*
  - `cor_kbounds_nosync_selected` allows a choice of minimal nets for each size, temperature and mesh.
  - `cor:hiersign` and `cor:hierad` fix the nets as explicit sequences of points. `cor_hierad` allows equal levels and a mesh converging to any admissible d, including constant meshes. The cost is 2d. [AdaptivePath](../GaussianComparison/Limit/AdaptivePath.lean) constructs a measurable choice satisfying self-consistency at all times on every shell code. [AdaptiveLimits](../GaussianComparison/Limit/AdaptiveLimits.lean) handles the temperature convention, the two limits and the infimum over tilts.
  - `prop:hierad` and `cor:hierad` take the rates continuous (`AdRates.cont`, `Continuous (B0 j code)`); the paper
    took them measurable before 2026-12-20 and now asks for continuity too (see "Proof of `prop:hierad`").
  - [HierZero](../GaussianComparison/Limit/HierZero.lean) computes the zero-variance pure-code limit and proves that allowing this endpoint leaves the infimum unchanged.
  - `prop:rootcond` states the identities `m = B₀*`, `m_L = A₀*` and the condensation of near-minimal directions on
    `e₁`. The pair statements now have separate labels `prop:jointrep` and `prop:auxrep`. It is split in two
    (2026-12-20): `prop_rootcond_a` (the identities `B₀* = m`, `A₀* = w'₋m/s_q` below the window, proved, in
    `HierSupInf.lean`) and `prop_rootcond_b_gaussian` (the condensation clause in `EdgeEndpoints.lean`).
    A gap of order 1/p could let the tilted measure put a positive fraction of the condensate on a
    second eigenvector. The [direct count](#edge-estimates) gives a lower bound of order p^(−5/6)
    with probability tending to one.
  - `lem_qradial` lives in `Limit/QRadial.lean`, not `Spectral.lean`: it needs the spectral law of `W'`
    (`Limit/SpecLaw.lean`), which imports `Spectral.lean`. The statement is the paper's. The proof of (b) differs
    in its details from the paper's: see "Proof of `lem:qradial`" below.
  - `prop_remclassq` lives in `Limit/RemClassQ.lean` and `prop_allcodes_a`, `prop_allcodes_cube`, `prop_allcodes_b`
    in `Limit/AllCodes.lean`, not `Spectral.lean`, since they use `lem_qradial`. The statements are the paper's.
    `prop:allcodes` is proved by a route that avoids `cor:spectral`: see "Proof of `prop:remclassq` and
    `prop:allcodes`" below.
  - In `Perceptron.lean`, `sinf α = inf_{q ∈ [0,1)} s_α(q)` is valued in `EReal` (rather than `ℝ`), since `s_α(q) → -∞`
    as `q → 1⁻` for `α > 4/π` (where `Real.sInf` would return `0`).
  - `lem:frozenred` bounds `(κ/n)𝒫^sh_1` for every `n` by `G` at the finite ratio `n/p` (`Gfz (n_j/p_j)`), and by
    `G` at `α` only in the `limsup`. The paper's statement and proof were changed to match (2026-12-16).
  - `prop:rotinv` (asymptotic part) assumes `0 < α` (matching Paper III's standing regime `n/p → α > 0`, so `n → ∞`).
    The proof of Step 3 and the uniform-integrability argument in `paper3.tex` were also corrected (2026-12-16): the
    inequality `1 − a/2 ≤ (1 − a)^{1/2}` previously used in Step 3 goes the wrong way and was replaced by convexity of
    `u ↦ u^M` on `[0, ∞)` (`M ≥ 1`), and uniform integrability of `(V₁/n − v_n)_+` is established via the single-candidate
    upper bound `V₁ ≤ Φ₁(XR₁)`.
  - `thm:hiersupinf` is split in two (2026-12-20): `thm_hiersupinf_closed` is the variational statement (the sup–inf, the
    optimal parameters, and also `τ²_min > 0`), and `thm_hiersupinf_lim` is the clause `lim E V₁/n = √s_q`, which the
    paper derives from `prop:allcodes`(b). Since `prop_allcodes_b` needs distinct sizes, `thm_hiersupinf_lim`
    (`Limit/HierLim.lean`, 2026-12-21) argues along subsequences on which `p` is strictly increasing
    (`PureCode.tendsto_integral_code`); the paper's proof now says so.
  - `lem_frozen_b` (`Limit/HierLim.lean`, 2026-12-21) holds for any sizes with `n/p → α` (the paper takes `n = αp`): the
    scale is `m = √(nαp)` instead of `n`. It replaces the paper's conditional Markov inequality by the tangent-line form of
    Jensen's inequality over the code given `X` (`integral_log_le`), applied to `S₊ + e^{−λm}`. The slab sum stops at the
    first grid point `≥ 1` (`slab_pt`, `frozen_avg_bound`). `P(V₁ < m(x_q − η)) → 0` is `prop:allcodes`(a) averaged over
    the code (`pure_lower_tail`); the paper's proof now names this averaging step.
  - The planted model uses bases starting with the planted unit vectors. In these coordinates the residual noise is the lower-right Gaussian block.
    [ResidualLaw](../GaussianComparison/Limit/ResidualLaw.lean) proves the conditional distribution of the selected directions in those coordinates.
  - `prop_fixedcode_b`, `thm_spread_random`, `prop_allcodes_b` and `Planted.random_upper` (random codes, almost surely) assume that the sizes
    `p_j` are distinct (`Function.Injective p`) and that each `code j` is a.e.-measurable. The paper indexes the codes
    by `p`, one code for each `p`, so distinct sizes are implicit there; `paper3.tex` now says so (2026-12-19). Without
    it the statements are false: `Sizes` lets a value of `p` repeat any finite number of times, and with independent
    codes a fixed-`p` event of positive probability (all codewords in one cap) then occurs infinitely often.
    Measurability is needed because Mathlib's image of a non-measurable map is a Dirac mass, so the law hypothesis
    `P.map (code j) = codeMeas …` alone does not make `code j` a random variable.

<a id="paper-III-outline"></a>
## Claim by claim

Each row gives a claim, its Lean name(s), and the claims that the paper's proof uses (extracted from the `\cref`s
inside the proof, main text or `app:proofs`). Outside results (Gordon's inequality, Paper II's `thm:mgordon`, the
Bai–Yin theorem, Hoeffding, Chebyshev, Prokhorov, …) are not listed.

| Claim | Lean | Uses (paper's proof) | Status |
|---|---|---|---|
| **`Limit/Setting.lean`** (sec:setting) | | | |
| `lem:process` (The inner fields form a Gaussian process indexed by R) | `lem_process`, `process_rows_gaussian` | — | **proved** |
| **`Limit/MP.lean`** (sec:remclass, sec:spectral) | | | |
| `lem:mp` (A Marchenko–Pastur identity; the paper states it for `W = XᵀX/ρ`, mean 1, with tilt `t_s = αθ_*`) | `lem_mp` | — | **proved** |
| `lem:mpinv` (Inverse Stieltjes parametrisation) | `lem_mpinv` | — | **proved** |
| `lem:rootrep` (Root representation of the quenched rate) | `lem_rootrep` | `lem:mpinv` | **proved** |
| `thm:twophase` (Two-phase form of the quenched rate) | `thm_twophase` | `lem:mp`, `lem:rootrep` | **proved** |
| **`Limit/Codes.lean`** (sec:firstmoment) | | | |
| `prop:code` (Random spherical codes) | `prop_code` | `lem:process`, `prop:fixedcode` | proved (`Limit/PureCode.lean`) |
| `prop:fm` (A shared first-moment bound) | `prop_fm_finite`, `prop_fm` | `lem:process` | **proved** |
| `prop:rotinv` (Inner positivity for rotation-invariant landscapes; every k) | `prop_rotinv_finite`, `prop_rotinv` | `lem:process`, `prop:fm` | **proved** |
| `lem:radial` (Quenched radial large deviations) | `lem_radial` | `lem:process`, `thm:secmom`, `prop:fixedcode` (pair bound) | proved (`Limit/Radial.lean`) |
| `prop:remclass` (First-moment limit for random codes with invariant inner functions; general form `prop:remclassgen`(i),(ii)) | `prop_remclass` | `lem:process`, `lem:radial`, `prop:rotinv` | proved (`Limit/RemClass.lean`) |
| **`Limit/SecMom.lean`** (sec:secmom) | | | |
| `thm:secmom` (First and second moment with concentration) | `thm_secmom` | — | **proved** |
| `cor:secmom` (Identification under a two-replica condition) | `cor_secmom` | `thm:secmom`, `prop:fm` | **proved** |
| `cor:secmompos` (Inner positivity under a two-replica condition) | `cor_secmompos` | `cor:secmom`, `prop:fm` | **proved** |
| `cor:restricted` (Restricted second moment) | `cor_restricted_finite`, `cor_restricted` | `thm:secmom`, `cor:secmom` | **proved** |
| `prop:fixedcode` (Fixed spherical codes) | `prop_fixedcode_a`, `prop_fixedcode_b_sizes`, `prop_fixedcode_b` | `cor:secmom` | **proved** (arbitrary sizes in `Limit/Paper3Scope.lean`) |
| **`Limit/Spectral.lean`** (sec:spectral) | | | |
| `lem:qradial` (Quenched radial large deviations, all regimes) | `qradial_ratio`, `lem_qradial` | `lem:radial`, `prop:code`, `lem:mp` | **proved**. Both tails and the local lower bound in [RatioRadial](../GaussianComparison/Limit/RatioRadial.lean) |
| `prop:remclassq` (Random codes with invariant inner functions, all regimes; general form `prop:remclassgen`(iii)) | `prop_remclassq`, `pure_spectral_rate` | `prop:remclass`, `lem:qradial`, `lem:radial` | **proved** (`Limit/RemClassQ.lean`, `Limit/Paper3Scope.lean`) |
| `prop:finiterank` (Finite-rank inner functions) | `prop_finiterank` (origin value indexed by size) | `prop:remclassq`, `prop:remclass` | **proved** (`Limit/FiniteRank.lean`) |
| `thm:spectral` (Spectral first and second moment) | `thm_spectral_i` (**proved**, `Limit/SpectralI.lean`, bound with `n + p`, `c₀ = 1/96`), `thm_spectral_ii` (**proved**), `thm_spectral_iii`, `spectral_product`, `spectral_polar` (`Limit/SpectralIII.lean`), `measurable_svd`, `gaussian_svd` | `thm:secmom`; (i): coset concentration (`Limit/HaarConc.lean`); (iii): Haar measure (`Limit/Haar.lean`) | **proved** |
| `cor:spectral` (Spectral identification) | `cor_spectral` | `thm:spectral`(i)–(ii), Gaussian concentration (`thm:secmom`(i)), operator-norm tail | **proved** (`Limit/CorSpectral.lean`) |
| `prop:allcodes` (All spherical codes, every rate) | `prop_allcodes_a`, `prop_allcodes_cube`, `prop_allcodes_b` | `lem:qradial`, `thm:secmom` (the paper: `thm:spectral`, `cor:spectral`) | **proved** (`Limit/AllCodes.lean`) |
| `lem:pairangle` (Pairs at a fixed angle, given the spectrum) | `lem_pairangle` | — | **proved** (`Limit/PairAngle.lean`) |
| `lem:ranktwo` (Pairs given the spectrum) | `ranktwo_ratio`, `ranktwo_ratio_extended`, `lem_ranktwo`, `ranktwo_extended` | `lem:qradial`, `lem:pairangle` | **proved**. Strict pairs and the extended rate in [RatioPair](../GaussianComparison/Limit/RatioPair.lean) |
| `thm:spread` (Spread codes, every rate) | `thm_spread` (**proved**, `Limit/Spread.lean`), `thm_spread_random` (**proved**) | `prop:allcodes`(a), `lem:qradial`, `cor:restricted`, `thm:secmom`, the proof of `lem:pairangle` (in the Gaussian model, `pairX`) | **proved** |
| **`Limit/Edge.lean`** (end of sec:spectral) | | | |
| `thm:edgeub` (Upper bound by edge conditioning) | `thm_edgeub` | `thm:hiersupinf` limit clause (`thm_hiersupinf_lim`, from `prop:allcodes`(b)) | **proved** (`Limit/Planted.lean`; statement only, not the edge route) |
| `prop:plantedub` (Planted model, fixed codes) | `prop_plantedub`, `Planted.random_upper` | `prop:fixedcode` | **proved** (`Limit/Planted.lean`, `Limit/PlantedRandom.lean`) |
| **`Limit/Cube.lean`** (sec:cube) | | | |
| `thm:cubelm` (The hypercube: a local-minimum first moment) | `thm_cubelm` | — | **proved** (`Limit/CubeLM.lean`) |
| `lem:lifted1` (One-level lifted Gordon inequality) | `lem_lifted1` | `thm:hierid`, `lem:interp` | **proved** |
| `prop:cubelift` (A lifted lower bound for the hypercube) | `prop_cubelift` | `cor:hiersign`, `lem:lifted1`, `thm:secmom`, `cor:secmom` | **proved** |
| `prop:cube1rsb` (The lifted bound is a 1RSB critical point) | `xlift_attained`, `cube1rsb_optimum`, `prop_cube1rsb` | — | **proved** |
| `prop:cubesm` (A restricted second moment for the hypercube) | `prop_cubesm` | `thm:cubelm`, `cor:restricted` | **proved** (`Limit/CubeSM.lean`) |
| **`Limit/Perceptron.lean`** (rem:perceptron ff.) | | | |
| `prop:frozenkm` (Frozen functional and replica-symmetric entropy) | `prop_frozenkm` | — | **proved** |
| `lem:frozenred` (The frozen limit of the perceptron functional) | `lem_frozenred` | — | **proved** |
| `cor:frozencap` (The one-level formula finds the replica-symmetric capacity) | `cor_frozencap` | `prop:frozenkm`, `lem:frozenred` | **proved** |
| `prop:percval` (The one-level value for the perceptron) | `prop_percval` | `lem:frozenred`, `prop:frozenkm`, `cor:frozencap` | **proved** |
| **`Limit/Transport.lean`** (sec:transport) | | | |
| `lem:interp` (Gaussian interpolation along an affine family) | `lem_interp` | — | **proved** |
| `prop:deriv` (Derivatives of the nested free energy) | `prop_deriv_closed`, `prop_deriv_C1`, `prop_deriv` | `lem:interp` | **proved**. Continuous derivatives on the closed domain in [ClosedDeriv](../GaussianComparison/Limit/ClosedDeriv.lean) |
| `cor:monotone` (Monotonicity in A) | `cor_monotone`, `cor_monotone_compact` | `prop:deriv` | **proved** |
| `thm:path` (Path identity) | `thm_path` | `prop:deriv` | **proved** |
| `def:c` (Weighted cross-overlap) | `wta`, `cta`, `def_c_wellposed` | — | **proved** |
| `cor:bounds` (Upper and lower bounds from the speed) | `cor_bounds` | — | **proved** |
| `thm:char` (Characteristic representation; k=1) | `characteristic_ac_iff`, `characteristic_iff`, `boundary_tail`, `char_boundary` and `thm_char` | `prop:deriv`, `def:c`, `cor:monotone` | **proved** |
| `prop:fourpoint` (A four-point example) | `prop_fourpoint` | `def:c` | **proved** |
| `prop:inner` (The L-side enrichment carries an inner term) | `prop_inner`, `prop_inner_feasible` | — | **proved** |
| `thm:sympath` | `thm_sympath_nosync` | shared cascade | **proved** |
| `cor:kbounds` | `cor_kbounds_nosync_selected` | shared cascade | **proved** |
| `prop:cone` | `cor_kbounds_nosync_hull` | shared cascade | **proved** |
| **`Limit/Hier.lean`** (sec:hier) | | | |
| `thm:hierid` (Hierarchical identity) | `thm_hierid`, `thm_hierid_random` | `lem:interp` | **proved** (`Limit/HierId.lean`, `Limit/HierLandscape.lean`) |
| `cor:hierub` (Conditional glassy upper bound) | `cor_hierub`, `cor_hierub_random` | `thm:hierid` | **proved** (`Limit/HierId.lean`) |
| `lem:hiercode` (The shared-X functional of the pure code) | `lem_hiercode_closed` | — | **proved** (`Limit/HierZero.lean`, `Limit/HierCodeFin.lean`) |
| `thm:hiersupinf` (The sup–inf is the limit) | `thm_hiersupinf_closed` (`Limit/HierZero.lean`), `thm_hiersupinf_lim` (`Limit/HierLim.lean`) | `lem:rootrep`, `prop:allcodes` | **proved** |
| `prop:hiercoupled` (The shared-X functional of the coupled code) | `prop_hiercoupled` | `lem:hiercode`, `thm:hiersupinf` | **proved** (`Limit/HierCoup.lean`) |
| `cor:hiersign` (The remainder of the pure code) | `cor_hiersign` | `thm:hierid`, `lem:hiercode`, `prop:allcodes`, `thm:hiersupinf` | **proved** (`Limit/HierSign.lean`) |
| `prop:hierend` (The integrand at t=1) | `prop_hierend`, `prop_hierend_random` | `thm:hierid` | **proved** |
| `cor:hierend` (Wrong sign at t=1 for the pure code) | `cor_hierend` | `thm:hiersupinf` | **proved** |
| `prop:hierad` (Adaptive identity) | `prop_hierad`, `prop_hierad_random` | `thm:hierid` | **proved** (`Limit/HierLandscape.lean`; continuous rates) |
| `lem:frozen` (Frozen soft minimum) | `lem_frozen_a` (`Limit/HierSupInf.lean`), `lem_frozen_b` (`Limit/HierLim.lean`) | `thm:hiersupinf`, `lem:rootrep`, `lem:qradial`, `prop:allcodes` | **proved** |
| `cor:hierad` (Self-consistent path and adaptive upper bound) | `cor_hierad_exists`, `Adaptive.exists_path`, `cor_hierad`, `adaptive_entropy`, `adaptive_vanishing`, `adaptive_infimum`, `adaptive_sequence`, `adaptive_optimum` | `prop:hierad`, `lem:frozen`, `lem:hiercode` | **proved** (`Limit/AdaptivePath.lean`, `Limit/HierAdUp.lean`) |
| `prop:rootcond` (The root is the condensate) | `rootcond_ratio`, `prop_rootcond_a` (**proved**), `prop_rootcond_b_gaussian` (`Limit/EdgeEndpoints.lean`) | `lem:qradial`, `lem:mpinv`, `cor:hierend`, `thm:hiersupinf` | **proved**. Exact conditioning band in [RatioRoot](../GaussianComparison/Limit/RatioRoot.lean) |
| `prop:jointrep` (Joint replicas at the original endpoint) | `Replica.original_pair_gaussian`, `original_weak_gaussian`, `mixed_joint`, `iterated_endpoint_gaussian` | `prop:rootcond`, `lem:frozen`, `cor:hierend` | Collision, conditional weak convergence and iterated remainder for the Gaussian ensemble, see [scope](#joint-replicas) |
| `prop:auxrep` (Distinct blocks at the auxiliary endpoint) | `Replica.auxiliary_pair_ratio`, `Replica.raw_conditioned`, `block_formula`, `joint_formula`, `auxiliary_pair`, `hard_auxiliary_pair` | `lem:hiercode`, `thm:hiersupinf` | **proved**. Gibbs sampling and hard minimisation in [RatioAux](../GaussianComparison/Limit/RatioAux.lean) |

The earlier map covered 60 labelled claims and the definition `def:c`. The revised map adds the following six labels, including the five lettered summaries. The two replica propositions have the scope below.

## Notes on the proofs

### `lem:frozen` and the corrected `cor:hierad` (2026-12-20)

The paper's `cor:hierad` rested on an unproved "frozen phase" claim. The error `𝗋` of `thm:hierid` is a priori
`log M/λ = O(n)`, and the claim was that it is `o(n)` for `λ > κ*`. The paper now proves this as `lem:frozen`, and
`cor:hierad` has a proof (Paper III, `app:adaptive`). Only the one-sided errors are needed: at `t = 0` the inner
entropy `n log(3/δ)/β`, at `t = 1` `E[V₁ − F_λ]`.

- `lem_frozen_a` (proved) is the linear bound `K(y²;B₀*) ≥ γ − ακ*(y − √s_q)` on `(0,1]`, and hence the bound for `I_q`
  and `ακ*(1 − √s_q) ≥ γ`. It uses `dual_point` (strong duality for `I_h` by the IVT) and the tangent plane `Rin_tangent`.
- `lem_frozen_b` (proved, `Limit/HierLim.lean`) is `E[V₁ − F_λ] = o(n)` for `λ > κ*`. Its lower bound on `F_λ` is a first
  moment. Its upper bound on `V₁` is `prop:allcodes`(b) (through `thm_hiersupinf_lim`): the frozen claim is as hard as the
  upper bound, so the corollary uses the spectral limit.
- Two errors in the old `cor:hierad` were corrected in the paper, the notes and the Lean statement. First, the hypothesis
  `(1/n)∫Cov_{t,0} dt → 0` was vacuous (Cov is O(1)), whereas the root term of the remainder is `(κn/2)∫Cov`; the
  hypothesis is now `limsup ∫Cov ≤ c`, and the bound carries `κc/2`. Second, `λ_j ↓ κ` along the sequence is replaced
  by a fixed `λ > κ`, with the error term `(1 + A₁)(λ − κ)`. The proof also needs uniform convergence of `𝒫^sh/n` in
  `B₀`, because it is evaluated at an `n`-dependent `B̄₀`. This comes from the Lipschitz bound `0 ≤ Ψ_n' ≤ κn/2`, by
  Gaussian integration by parts. The supremum is now over `B₀ ∈ [0,1]`.

### Proof of `lem:qradial` (2026-12-20)

`Limit/SpecLaw.lean` and `Limit/QRadial.lean` prove `lem_qradial` with no `sorry` (axioms `propext`,
`Classical.choice`, `Quot.sound`).

- *Spectral law of `W'` (`SpecLaw.lean`).* `cnt_upper` and `cnt_lower` give the eigenvalue counts: for every
  `λ`, the fraction of eigenvalues of `XᵀX` below `αλ` tends in probability to `μ'(−∞, λ]`. They are deduced from
  Paper I's almost-sure Marchenko–Pastur law (`Ridge/MPAS`) and transferred to every size sequence by
  `seq_transfer`. `edge_up` (no eigenvalue above `α(w'₊ + δ)`) comes from the operator-norm tail
  (`Gaussian/OpNorm`). `edge_low` (none below `α(w'₋ − δ)`) comes from Gordon's inequality for the smallest
  singular value (`gordon_smin`).
- *Empirical averages.* `emp_conv` gives `(1/p) Σ φ(λ_j/α) → ∫ φ dμ'` in probability for `φ` continuous on an
  interval `[a,b]` containing the support. It uses a Riemann-grid bound (`integral_close_of_cdf`). The mean of `μ'`
  is `1` (`integral_id_mpLaw'`, a semicircle integral).
- *Reduction.* `qprob_eq_gauss`: in the eigenbasis, `P(uᵀW'u ∈ S | X)` is the Gaussian probability that
  `Σ d_k z_k² / Σ z_k² ∈ S`.
- *(a)* (`qradial_a_low`, `qradial_a_high`) follows the paper: exponential Chebyshev at a fixed `t ∈ T(r)` within
  `ε/2` of the supremum, plus `emp_conv` for `log(1 + 2t(w − r))`. For `r = 1` the upper tail is trivial, since
  `I_q(1) ≤ 0` (`Iq_one_le`).
- *(b)* (`qradial_b`). One argument covers every `r`, condensed or not. Fix `t ∈ T(r)` and a point `e ≠ r` of the
  support. Tilt every coordinate, `κ_k = 1 + 2t(d_k − r)`. Set apart one coordinate `k₀` whose eigenvalue is within
  `δ` of `e` (`exists_eig_near`, from the counts). Put `z_{k₀}²` in a window of width `O(ηp)` that cancels the
  tilted mean `M' = Σ_{k≠k₀} c_k/κ_k ≈ p m_r(t)` of the other coordinates. Control the other coordinates by
  Chebyshev at scale `ηp` (`gauss_lower`, `qlower_finite`). This works when `e` lies on the side of `r` opposite to
  the sign of `m_r(t)`. The cost is `L_r(t) + κ(e)|m_r(t)|/|e − r|` (`qradial_b_core`). `exists_good_tilt` then
  chooses `t`:
  - if `m_r` changes sign on `T(r)`, the intermediate value theorem (`m_r` is continuous by dominated convergence,
    and `m_r(0) = 1 − r`) gives a zero `θ ∈ T(r)`. The cost is then `L_r(θ) ≤ I_q(r)`. No concavity or maximality
    of `θ` is used;
  - otherwise (the condensed case) take `e` the near edge and `t = (1 − s)t_e`. Then `κ(e) = s`, and `|m_r(t)|` is
    bounded by `w'₊ − r` (resp. `r − w'₋`), so the extra cost is `O(s)`.
  The paper's proof treats the interior and condensed cases separately and takes `t_p` through `λ₁`. The
  formalisation differs in these details, but the paper's steps suffice; see the remark added after the paper's proof.

### Proof of `prop:remclassq` and `prop:allcodes` (2026-12-20)

`Limit/RemClassQ.lean` and `Limit/AllCodes.lean` prove both with no `sorry` (axioms `propext`, `Classical.choice`,
`Quot.sound`).

- *Facts about `I_q`* (`RemClassQ.lean`, section IqProps). `I_q` is non-increasing on `(w'₋, 1]`, non-decreasing on
  `[1, w'₊)`, strictly decreasing below `1` where it is positive (`Iq_anti_low`, `Iq_mono_high`, `Iq_strict_low`),
  and exceeds any level near the edges (`Iq_edge_low`, `Iq_edge_high`). The paper uses the first three without proof.
- *`prop:remclassq`.* The lower tail (`remclassq_lower`) follows the proof of `prop:remclass`: a grid of radii between
  the edge cut-offs, `lem:qradial`(a) on each cell, the Lipschitz shift `eq:psilip`, and the union bound. The scale
  `|XR|²/n = c_p uᵀW'u` with `c_p = αp/n → 1` is handled explicitly (`sqn_mul_eq_quadF`, `scale_tendsto`). The upper
  tail reuses the proof of `prop:remclass` for any radial rate (`upper_v1_of_rate`), fed by `lem:qradial`(b) in the
  noise model (`qrad_gam_event`). The pure-code clause (`pure_thresholds`) computes `Λ_q⁻ = Λ_q⁺ = inf_{r ≤ x²} I_q(r)`
  and compares it with `γ` through the monotonicity of `I_q` and `I_q(s_q) = γ`. The paper's proof now states the
  factor `c_p`.
- *`prop:allcodes`(a)* does not use `cor:spectral`. `Xlaw_map_mul_orth`: the law of `X` is invariant under
  `X ↦ XO`. Hence (`fixed_eq_rand`), on any event `G` of `X` with the same invariance, a fixed codeword contributes
  exactly what a uniform codeword contributes. With `G` the good event of `lem:qradial`(a), the union bound gives
  `P(V₁ ≤ (√s_q − η)n) ≤ P(Gᶜ) + M e^{−p(I_q(r) − ε)} → 0` (`allcodes_a_prob`). The Gaussian concentration of
  `thm:secmom` turns this into `liminf E V₁/n ≥ √s_q` (`mean_ge_of_tail`).
- *`prop:allcodes`(b)* does not use `cor:spectral` or a second moment. Given `X`, a uniform random code misses the
  ball `{|XR|² ≤ x²n}` with probability `(1 − q(X))^M ≤ e^{−Mq(X)}`, which is doubly exponentially small on the good
  event of `lem:qradial`(b) (`upper_code_avg`). Markov's inequality and the Borel–Cantelli lemma (summable since the
  `p_j` are distinct; no independence across `j` is needed) give the upper tail for almost every code sequence
  (`allcodes_b_upper`). The lower tail is part (a). `L¹` follows from the bound `V₁/n ≤ |XR₁|/√n`.

### Proof of `thm:hiersupinf` (2026-12-20)

`Limit/HierSupInf.lean` proves the variational part with no `sorry`. Every supremum and infimum of the paper is
replaced by explicit inequalities, so no Lagrange duality or envelope theorem is needed.

- Step 1 (`Jt_le`, `Jt_ge`): two AM–GM bounds (`tilt_amgm`, `bterm_le`), `log x ≤ x − 1` and the split
  `C₂(v,w) = C(v) + C(w/√(1−v²))` (`log_C2_split`) give `𝖩_t ≤ (κ/2)(A₀ + τ² − A₀B₀) + (γ + D(B₀))/(ακ)` for every
  `B₀`. The bound is attained at `A₀ = v²/(ακ²(1−B₀)²)` once `C(v) + ½ log(1 + ακ²(1−v²)τ²) ≥ γ`.
- Step 2 (`ihf_le_Rin`, `Rin_opt`): weak duality `ihf_t(s) ≤ R_in(c,w) + t(c² + w − s)`, with equality at
  `(√B/(1+u), (1−B)/(1+u))`, `u = 2t(1−B)`.
- Step 3 (`Pinf_le`): the intermediate value theorem gives a point with `c² + w = s_q`. For `B₀ ≤ v_γ²` it then uses
  `K(s_q;B₀) ≤ I_q(s_q)` (`lem_rootrep`). For `B₀ > v_γ²` it uses `alpha_Ih_le`, via `c(u) ≥ e^{−2γ}` (`cU_ge_exp`).
- Step 4 (`hier_opt`, `Pform_opt_ge`, `Pform_opt_le`): `Rin_tangent` is the tangent plane of the convex map
  `(c,√w) ↦ R_in(c,w)` at the KKT point. With Cauchy–Schwarz (`cs_plane`) and `κ* = 2t*√s_q`, it gives
  `𝖯 ≥ √s_q`. `sq_spec` proves `I_q(s_q) = γ`; before this only `≤` was available.

**Paper updated.** Step 4 of the proof in `paper3.tex` and `notes/paper3_notes.tex` now gives this tangent-plane
argument. The old text used the differentiability of `F_{B₀*}` at `x_q` and the uniqueness of the maximiser `t*`,
neither of which was shown. It also shows `γ > −½ log c_{s_q}` strictly (`a(u*) > 0`), which gives `τ²_min > 0`.

### Proof of `thm:cubelm` (2026-12-19)

`Limit/CubeLM.lean` proves both parts (probability and `liminf E V₁/n`) for `n/p → α`, `α > 1`.

- Reduction (`cube_localmin`, `cube_finite_bound`): a minimiser has no improving flip; off
  `B = {max_j |G_j|² ≥ n(1+u)}` (`chi2_upper_tail`, `gauss_col`) the sign flips (`measurePreserving_flip`) and a union
  bound over the `2^p` sign vectors (`card_cubeSet`) leave `P(E₁)`.
- Two-copy decomposition (`measurePreserving_two_copy`, `T1`–`T3`, `key_bound`): `G ↦ GP + G'Q` keeps the law, so the
  row sums `v = G1` and the centred field `ξ − ξ̄` are independent standard Gaussians; this replaces the paper's
  conditioning on `v`.
- Gaussian rate (`gauss_cell_cRate`, `gauss_maxdev_le`): for every `p`,
  `P(max_j(g_j − ḡ) ≤ t) ≤ e^{−pM²/2} + Φ(t−M)^p + K e^{−p c(t+η)}` with `Kη ≥ 2M`.
- Combination (`bucket_bound`, `cube_step`, `thm_cubelm_prob`): grid `r_k = r_0 + kh`; the bucket `(r_k, r_{k+1}]`
  uses the rate at `r_k − h ∈ (0, s']`, via `t_0(r−h) − t_0(r) ≥ √α h` (`t0_gap`) and a Lipschitz bound on `I`
  (`Irate_sub_le`). The result is `P ≤ (p + 1 + N(2+K)) e^{−κp}` for large `p`.

**Paper updated.** The old proof let `η → 0` and used continuity of `I + c∘t_0`, and continuity of `c` was not shown.
Both `paper3.tex` and `notes/paper3_notes.tex` now give the shifted-grid argument with explicit parameters. They also
use the threshold `(1+u)n/p` on `|X_j|²`, so that only `n/p → α` is needed.

### `thm:spectral` (ii) (2026-12-19)

`thm:spectral` is split by part, following the suffix convention: `thm_spectral_i` (concentration, with the
constant `c₀`), `thm_spectral_ii` and `thm_spectral_iii` (conditional law of `XR` for `k = 1`). Part (ii) is proved.

- `Limit/CondMom.lean`, `condP_union_bounds`: for any finite family of measurable events `A_i` and any σ-algebra
  `σ(G)`, a.s. `P_𝔖(⋃A_i) ≤ Σ P_𝔖(A_i) = N` and, where `N > 0`, `N²/S ≤ P_𝔖(⋃A_i)` with
  `S = Σ_{i,j} P_𝔖(A_i ∩ A_j)`. The second bound comes from `E_𝔖[(Z − t1_E)²] ≥ 0`, `Z = Σ 1_{A_i}`, for every
  rational `t` on one null-set-free event; it is extended to real `t` by density, and `t = N/P_𝔖(E)` gives the
  bound (`pz_of_quadratic`).
- `Spectral.lean`: `measurable_PhiR` (`Φ_R` is lower semicontinuous) and `V1X_le_iff` (`V₁ ≤ x` iff some
  `Φ_R(XR) ≤ x`, the min over a finite code is attained). Then `{V₁ ≤ x} = ⋃_R {Φ_R(XR) ≤ x}` and the lemma applies.

Part (ii) uses nothing about `𝔖` or the law of `X`, as in the paper ("the proof of `thm:secmom`(ii),(iii) under
`P_𝔖`"). The `SVDModel` structure now also records `U ⊥ (V,Δ)`, so that `U`, `V`, `Δ` are mutually independent as
the paper assumes; this is needed for part (iii), not for (ii).

### Random codes: `prop_fixedcode_b` and `thm_spread_random` (2026-12-19)

Both follow the paper's argument: a first moment of the pair sum, Markov's inequality, and Borel–Cantelli over `p`.
The shared input is in `Limit/Overlap.lean` (no `sorry`):
- `lintegral_coord_law`: for `g` standard Gaussian in `ℝ^{m+1}`, `E F(g₁/|g|) = ∫₀^π F(cos θ) sin^{m−1}θ dθ / ∫₀^π sin^{m−1}θ dθ`.
  The proof splits off `g₁`, takes spherical coordinates in the other `m` coordinates
  (`measurePreserving_homeomorphUnitSphereProd`), then plane polar coordinates in `(g₁, |g_{2:m+1}|)`. The constant is
  fixed by `F ≡ 1`.
- `lintegral_overlap_law` (a fixed point of the sphere against a uniform one, by rotation) and `lintegral_code_pair`
  (two codewords of a random code, by independence).
- The integrand bounds `Tp_integrand_le` (`sin^{p−2}θ (1−β cos²θ)^{−n/2} ≤ (1−β)^{min((p−2)/(2β) − n/2, 0)}`, via
  `sin²θ ≤ (1 − β cos²θ)^{1/β}`) and `Sigma_integrand_le` (`sin^{p−2}θ min(sin^{−p}θ, M) ≤ M^{2/p}`), and
  `Bsin_ge` (`∫₀^π sin^{m−1} ≥ 1/√(m+1)`).
- `code_pairsum_markov` (Markov for `Σ_{i≠i'} G(Γ_{ii'})`) and `ae_eventually_code_notMem` (Borel–Cantelli along
  distinct `p_j`). The probability of the bad event is at most `C p e^{−cp}`.

For `T_p` the exponent condition `αβ ≤ 1` comes from `s_γ ≥ 1 − α^{−1/2}`. With `n ≤ (α + η)p` and
`η = ε/(−log(1−β))`, the bad event `T_p > ε` has probability at most `π e^{L/β} p e^{−εp/2}`.

### Proof of `lem:pairangle` (2026-12-19)

`lem_pairangle` is proved in `Limit/PairAngle.lean`, with the statement unchanged. The proof follows the paper,
except for one step, and the paper's proof was simplified to match (2026-12-19).
- `g_y(w₁, w₂) = P(Vᵀw₁ ∈ A_y, Vᵀw₂ ∈ A_y)` is invariant under `SO(p)`. This uses left invariance (`IsHaarSO.inv`)
  through the conjugate `V₀ᵀOᵀV₀`. `exists_SO_pair` shows that for `p ≥ 3`, `SO(p)` maps `(e₀, cos φ e₀ + sin φ e₁)` to any
  pair at angle `φ`; a reflection in a third coordinate fixes the determinant. So `g_y` depends only on the angle.
- Instead of the paper's map `T`, the pairs `(e₀, v_θ)` and `(e₀, v_φ)` are compared directly. `|v_θ − v_φ| ≤ |θ − φ|`
  (`sqn_pairVec_sub`), and `abs_quadF_sub_le` gives `|aᵀΛa − bᵀΛb| ≤ 2‖Λ‖|a − b|`, with `‖Λ‖ = opn Λ`.
- `q(y')² = E g_{y'}(u, u')`: by Tonelli on `η' × μ × μ`, since `(Vᵀu, Vᵀu')` is again a pair of independent
  uniform vectors (`unitUnif_map_orth`). The angle of `(u, u')` has density `∝ sin^{p−2}` (`lintegral_unit_pair`,
  from `Limit/Overlap.lean`).
- `exists_J` chooses the interval `J`, and `Bsin_eq_kappa` identifies the normaliser with `κ_p`.

### Proof of `thm:hierid` (2026-12-16)

`thm_hierid` and `cor_hierub` in `Limit/HierId.lean` use the recursive two-replica law described [above](#scope-of-the-formal-proofs).
The proof follows the paper. It reparametrises `t = sin²θ`, so the field is `sin θ u_X + f + Lin(sin θ γ₀ + cos θ γ₁) ξ`, and it differentiates `E T₀` in `θ`.
- `Limit/HierRec.lean`: Lipschitz and differentiability theory of the recursion `Trec`, the tilted averages `Wavg`, the splice bridge (`Wavg_bridge`), Gaussian integration by parts along a path coordinate (`casc_ibp`) and in `X` (`Xlaw_ibp`).
- `Limit/HierAlg.lean`: collecting the integration-by-parts terms into depth-cut kernels (`pointwise_family`), the bridge to `cascTerm` (`integral_Pi_V2`), and summation by parts into `ζ_{j+1} − ζ_j` together with `collect_shell` (`integral_total`).
- `Limit/HierId.lean`:
  - `DX_identity` and `integral_DX` give `d/dθ E T₀ = sin θ cos θ · nλ · hierPair(sin²θ)`;
  - `GT_diff` applies the fundamental theorem of calculus and the change of variables;
  - the endpoints are `GT_pi_div_two` (`F(u_X + f) + z_α`) and `abs_GT_zero_sub` (`|F − V| ≤ log|I_L|/β + log M/λ`, via `Trec_abs_sub_le`).

### Proof of `prop:remclass` (2026-12-20)

Proved in `Limit/RemClass.lean`, following the paper's proof, with these departures:
- *Lower bound in (i).* The paper compares each grid cell `[r_j, r_{j+1}]` with the point `(x+ε, r_j)` and then
  shifts to `Λ⁻(x+2ε)`. Lean compares directly at the minimiser `s_j = max(r_j, min(1, r_{j+1}))` of `I` on the cell.
  It uses `J⁻(x', s_j) > L − I(s_j)` for a real level `γ < L < Λ⁻(x')`, so the convention `e^{−p/ε}` for `J⁻ = ∞`
  is not needed. The Chernoff bound on a cell is `chi2_interval_ub`, and the upper chi-square tail is
  `chi2_upper_tail_ub` (new).
- *Thresholds.* With Lean's `sSup ∅ = 0`, the four threshold sets must be non-empty. They are: `ψ_n(x, r) = 0` for
  `x < −√r − C_f` and `= 1` for `x ≥ √r + C_f` (`SFM_nonempty`, `SW_nonempty`, `S00m_nonempty`, `S00_nonempty`;
  `SFM` uses `I(r) ≥ (α/2)(r/2 − 1)`). Unbounded sets are handled directly.
- *`L¹`.* The paper uses `eq:ui`, which needs `E‖X‖²` bounded. Lean avoids the operator norm. It uses
  `V₁/n ≥ −(max_i |XR_i|²/n)^{1/2} − C_f` and the log-sum-exp bound `E max_i |XR_i|² ≤ 4 log(M 2^{n/2})`
  (`integral_Smax_le`, from `pair_mgf` and Jensen in the form `log s ≤ s/K + log K − 1`). The paper's proof now
  mentions this route.

### Proof of `lem:radial` (2026-12-20)

Proved in `Limit/Radial.lean`, without spectral limits. Since 2026-12-29 the paper cites Guionnet–Maïda (2005),
Proposition 5.1, instead of giving a proof. That route tilts the spectrum of `XᵀX` given `X`, and needs Bai–Yin edge convergence and the Marchenko–Pastur law in probability; neither
is in the library. The Lean route is written out as `rem:radialcode` in `notes/paper3_notes.tex` only.
- *`r = 1`* (`lem_radial_one`). Chebyshev: `P(| |h|²/n − 1| > ε) ≤ C₄/(nε²)` (`cheb_hc`). Fubini over
  `gam ⊗ shellUnif` and Markov for slice masses (`prod_slice_markov`) give `q_X ≥ ½` with probability tending to one.
- *`r ≠ 1`* (`lem_radial_ne`). A random code of rate `I(r) + ε/2`, and `F = min_i | |XR_i| − √(rn)|`:
  - `F` is `1`-Lipschitz in `X` for a code on the shell (`Fwin_lip`, via `V1_lipschitz` with one codeword).
  - Witness events `|XR_i|²/n ∈ [r−δ, r+δ]`. Their probability is at least
    `½ e^{−(n/2)(J(r) + δ|1−r|/r)}` (`chi2_window_lb`, a two-sided version of `chi2_lower_tail_lb`).
  - Pairs are bounded by `e^{−nJ(s)}(1 − (1−s)²q²)^{−n/2}`, with `s` between `r` and `1` at distance `δ`
    (`pair_event_bound`). This needs the Gaussian moment generating function for `u ∈ (−½, 0)` (`pair_mgf`,
    `integral_exp_neg_mul_sq_N01'`), i.e. an upper tail when `r > 1`.
  - Paley–Zygmund + Gaussian concentration for any Lipschitz function (`expect_le_of_count_lip`) give the tail of
    `F` for one good code (`code_tail`, `good_code_tail`).
  - Random codes are good except on a set of probability `≤ π e^{L/β} p e^{−κp/2}` (`code_pair_bad`, the Markov
    step of `prop:fixedcode`(b) for any `M`), using `α(1−s)² ≤ 1`.
  - Union bound over codewords (`code_slice_le`) and Markov for slices give `M q_X ≥ ½` with probability tending to
    one. Then `q_X ≥ 1/(2M) ≥ e^{−p(I(r)+ε)}` (`window_sub_target` converts `| |XR| − √(rn)| ≤ 3η√n` into
    `| |XR|²/n − r| ≤ ε`).

### Proof of `prop:code` (2026-12-20)

Proved in `Limit/PureCode.lean` (the definitions `PureCode.Ω`, `μ`, `v1`, `v0` stay in `Limit/Codes.lean`). Parts (i),
(iii), (iv) and the effective tilt follow the paper. Part (ii) takes a different route. The paper's steps are
sufficient, so the paper was not changed.
- *(i).* For a code on the shell, `P(V₁ ≤ √s n) ≤ M e^{-(n/2)(s-1-log s)}` uniformly in the code (`prob_V1_code_le`
  in `SecMom.lean`). Fubini over the code gives the bound for the random code (`prob_v1_le`). The mean bound follows
  from `V₁ ≥ 0` (`code_i_mean`).
- *(ii).* The paper tilts the spectral measure given `X`. Lean derives (ii) from `prop:fixedcode` (a) and (b),
  which hold for almost every infinite sequence of codes. The sequence is drawn from
  `Measure.infinitePi` along any subsequence with `p` strictly increasing. Bounded convergence then gives
  `∫ P(|V₁/n − √s_γ| > ε | code) → 0` on every such subsequence (`tendsto_integral_code`), hence along the full
  sequence. `L¹` convergence then follows from convergence in probability and convergence of the means of nonnegative
  variables, a Scheffé argument (`convL1_of_nonneg`).
- *(iii).* `V₀^a = |h|√n + √(an/p) min_i ⟨g, R_i⟩` (`v0_eq`, via `V0_eq_sInf` in `Setting.lean`). Rotation invariance
  of the code law (`codeMeas_map_orth`) gives `E_code min_i ⟨g, R_i⟩ = |g| √p E min_i q_i`, with `q_i` the first
  coordinate of `R_i/√p` (`integral_iInf_frob`). The Gaussian norms satisfy `|E|g|/√p − 1| ≤ √(C₄/p)`
  (`pi_norm_mean`). `E min_i q_i → −√c_γ` (`qmin_mean`) uses explicit spherical-cap bounds (`cap_le'`, `cap_ge'`):
  - an upper tail `M π √p (1−y²)^{(p−2)/2}`, from a union bound;
  - a lower tail `exp(−M (arccos(−y') − arccos(−y)) (1−y'²)^{(p−2)/2}/π)`;
  - `|q_i| ≤ 1`.
- *(iv).* Via `ψ(y) > αy²`, with explicit series bounds for `−log(1−y)` (`code_gap`).
- *Effective tilt.* `a_eff ∈ (0,1)` (`aeff_mem`). The iff compares the limits of `E V₁/n` (from `L¹`) and
  `E V₀^a/n`. `a_eff → ½` as `γ → 0` (`aeff_tendsto_half`).

### Earlier proof by outer perturbation (2026-12-20)

All three are proved in `Limit/SymPath.lean`. For `k = 1` the skew term vanishes identically.
For larger `k` the proof uses `Static.syncFact` internally. The following notes describe the earlier manuscript only.
- *The perturbation.* Paper II's outer perturbation `Y_u = Σ_θ 2^{-(θ+1)} u_θ B_θ g` has variance up to `4/3`, while
  the statement asks for variance `≤ 1`. We use `½ Y_u + c_u z`, with one shared standard Gaussian `z` and
  `c_u² = 1 − ¼ Var Y_u`, so every variance is exactly `1` (`Yst`, `law_Yst`). It does not change the outer
  Gibbs measure, because it shifts all outer energies by the same constant (`pw_add_const`). The expected maximum
  `E max_R |Y(R)| ≤ √(2 log 2b)` then bounds the cost of the perturbation (`integral_max_Yst_le`).
- *Values on nets.* On a finite net, `EVc` equals the in-law value of `thm_path` (`EVc_range_eq`).
- *One perturbation.* `thm_path` is applied for each `u` (`path_u`). The covariance `C_{t,A(t)}` is clamped to
  `t ∈ [0,1]` (`Cp`), so the integrands are jointly measurable and bounded in `(u, t)`. This uses continuity of
  `(x, C) ↦ ∫ F(x, ζ) dN(0, C)` on PSD matrices (`continuousOn_integral_gaussCov_param`). The bracket splits as
  `Dsym + Dsk` (`Dfull_eq`). Averaging over `u` gives `core_avg`.
- *Skew term.* The skew average at a fixed `t` is written as Paper II's outer-overlap average (`skew_rep`). It tends to
  `0` by Paper II's `mgordon_step4` at each fixed `t` (the GG identity at a fixed time is `gg_slot_t`). Dominated
  convergence in `t` and then in `u` gives `skew_vanish`. For `k = 1` the skew part is identically `0`.
- *Assembly.* `size_bound` collects the net error `δ (E_net(Â) + E_net(Â₀))`, the modulus term, the perturbation, the
  skew term and the entropy `epsBM`. `thm_sympath` takes `C = max(C_L, C_R, 2C_m, 2, k(2 + 1/α))` and sets
  `ρ_j = max(0, |E_j| − C(δ + ϖ(δ) + log(C/δ)/β))`. The rate `τ_n = n^{3/8}` is `a8(n)³` (`a8_cube`).
- *`cor:kbounds`.* Given the outer replicas, the inner average of the symmetric bracket is
  `⟨sym(σ_Rᵀσ_{R'})/n − Λ, sym Γ_R − Q_R⟩_F` (`sum_om_frob`). On the diagonal `R = R'` this is `0` by the shell.
  Off the diagonal it is `≤ 0`, because `⟨E, Γ_R − Q_R⟩_F ≤ 0` for `E ⪰ 0` and the skew part of `Γ_R` is orthogonal
  to `E` (`avgPair_Dsym_nonpos`). Then `δ` is chosen small and `β` large.
- *`prop:cone`.* `Λ ≡ 0`, `Â₀ = 0`. Each `σ_R` is a convex combination of net points, so it lies in `K`
  (`Convex.sum_mem`). Closedness and the cone property of `K` are not used.

### Proof of `prop:hierad` (2026-12-20)

`prop_hierad` is proved in `Limit/HierAd.lean`, with generic machinery in `Limit/HierGen.lean`. One hypothesis changed.
- *Continuous rates.* `AdRates` now asks for continuous rates (field `cont`, formerly `meas`), and `cor_hierad` asks for
  `Continuous (B0 j code)`. With measurable rates the profiles are only absolutely continuous. The coefficients
  `√(a_l − a_{l−1})` etc. are then not obviously absolutely continuous, so the paper's "as for `thm:hierid`" does not
  give the derivative. For `cor:hierad`, [AdaptiveOverlap](../GaussianComparison/Limit/AdaptiveOverlap.lean) proves joint continuity and the unit-interval bound by conditioning on the root.
  [AdaptivePrimitive](../GaussianComparison/Limit/AdaptivePrimitive.lean) applies [compact fixed points and measurable selection](../GaussianComparison/Limit/AdaptiveFixed.lean) to the primitive. The covariance sign needed to remove the remainder is still conditional.
- *The argument.* The `sin²θ` reparametrisation of `thm:hierid` is specific to linear profiles. Instead, `E T₀` is
  differentiated directly in `t`. The coefficients are `√t` for `u_X` and `√v` for each increment `v`.
  - A non-negative `C¹` function `v` has `(√v)' = v'/(2√v)` where `v > 0`, and `(√v)' = 0` where `v ≡ 0` nearby (`Reg`,
    `hasDerivAt_sqrt_reg`). In both cases `√v · (√v)' = v'/2` (`sqrt_mul_sqd`).
  - Each increment is monotone in `t` and non-negative, so it has at most one non-regular point in `(0,1)`
    (`nonreg_subsingleton`).
  - At regular points the derivative is `(λn/2) E⟨(Γ_L − A_j)(Γ_R − B_j)⟩`: see `hasDerivAt_GA`,
    `integral_DXg_adaptive` and `kernel_adaptive`. `√v · (√v)' = v'/2` and the telescoping `Σ_{l≤j} v'_l` give the
    bracket.
  - `E T₀` is continuous on `[0,1]` (`continuousOn_GA`, by Lipschitz dependence on the coefficients). The fundamental
    theorem of calculus off a countable set (`integral_eq_of_hasDerivAt_off_countable_of_le`) then applies, with the
    bound `abs_hierPair_brA_le` for integrability.
  - The endpoints are `GA_zero` (the `t = 0` point of `thm:hierid` with `Ā, B̄`) and `GA_one` (`F(u_X + f)` minus the
    quadratic term in `C̄`).
- `Limit/HierGen.lean` restates the derivative identity of `HierId.lean` for general coefficients `(σ, τ, φ, ψ)`. The
  field is `σ u_X + f + Lin φ ξ`, with derivative coefficients `τ, ψ`, and the kernel identity is a hypothesis
  (`integral_DXg`). It contains the dominated differentiation in `X` on an open set of parameters
  (`hasDerivAt_FXg_curve`) and the Lipschitz bound in the parameters (`abs_FXg_param_le` in `HierAd.lean`).

### Proof of `thm:spread` (2026-12-21)

`thm_spread` (deterministic spread codes) is proved in `Limit/Spread.lean` by a route that differs from the paper's
original one; the proofs in `paper3.tex` and `notes/paper3_notes.tex` were rewritten to match.

- **No Haar matrix and no `cor:spectral`.** The original proof checked the hypothesis of `cor:spectral`(b), which rests on
  `thm:spectral`(i) (log-Sobolev concentration on `SO(n)`, then a stub; now proved, see below). The Lean proof instead bounds `E V₁` with the
  restricted second moment `cor:restricted` (`cor_restricted_finite`), with one good event `G_p` for all codewords, and
  gets the upper tail from Gaussian concentration (`thm_secmom`(i)). The lower tail is `prop:allcodes`(a).
- **Pairs in the Gaussian model** (`pairX`). The proof of `lem:pairangle` is run with the Haar matrix replaced by the
  invariance of the law of `X` under `X ↦ XO` (`Xlaw_map_mul_orth`) and conditioning replaced by restriction to `G_p`
  (which is invariant). The perturbation step uses `|Xv|² ≤ λ|v|²` on `G_p` (`abs_sqn_sub_le`), from the upper spectral
  edge `edge_up`, in place of `‖X‖ ≤ √α + 2` (Bai–Yin).
- **The good event** (`goodE`, `probTo1_goodE`): all eigenvalues of `XᵀX` at most `λ = α(w'₊+1)`,
  `q_X(s) ≥ a_p = e^{−p(I_q(s−ε)+ε)}` (from `qradial_b` at `r = s − ε`), `q_X(s') ≤ b_p = e^{−p(I_q(s')−ε)}`
  (`qradial_a_low` at `r = s' = s + 4(w'₊+1)δ`).
- **One codeword** (`single_bounds`, via `fixed_eq_rand`): `a_p P(G_p) ≤ P(X ∈ G_p, u_iᵀW'u_i ≤ s) ≤ b_p`.
- **Pair bound** (`pair_bound`): `P_ij ≤ K_p b_p² min{(1−Γ²)^{−p/2}, M}` with `K_p = max{1, (π/δ)(cos 2δ)^{−(p−2)}}`,
  using `κ_p ≤ π` (`kappaP_le_pi`), the trivial bound `P_ij ≤ b_p ≤ b_p²M` (since `b_pM ≥ 1` for large `p`) and the
  monotonicity `(1−Γ²)^{−(p−2)/2} ≤ (1−Γ²)^{−p/2}`.
- **The mean** (`finite_EV`, `spread_mean_upper`): `E V₁/n ≤ √(αps/n) + √(2 log(S/N²)/n)` with
  `S/N² ≤ (1+4max{1,π/δ}) e^{pc}`, `c = −log cos 2δ + 2(I_q(s−ε) − I_q(s') + 2ε) + ε'`; continuity of `I_q` on
  `(w'₋,1)` (`continuousOn_Iq`, extracted from `sq_spec`) makes `c` small.
- **Statement fix.** The old Lean `SigmaP` used `min{(1−Γ²)^{−p/2}, M}` literally; at `Γ = ±1` Lean's `0^{−p/2} = 0`
  made the pair weight `0` instead of `M`, so a code of `M` copies of one codeword had `Σ_p = 0` and the statement was
  false. The weight is now `sigW`, equal to `M` when `Γ² ≥ 1`, as in the paper (where `(1−Γ²)^{−p/2} = +∞`).
  `thm_spread_random` was re-proved for the new definition.
- `L¹` follows from convergence in probability and domination by `|XR₁|/√n` (`convL1_of_dom`), as in `prop_allcodes_b`.

### Haar measure and `thm:spectral` (iii) (2026-12-21)

`Limit/Haar.lean` adds Haar measure on `O(n)` and `SO(n)`.

- *Existence.* `haarO n` is the image under `Subtype.val` of Mathlib's `haarMeasure` on the compact group
  `orthogonalGroup (Fin n) ℝ`, normalised on the whole group (`isHaarO_haarO`, `exists_isHaarO`). It is compact
  because it is closed and its entries are bounded by 1. `haarSO n` is `haarO n` restricted to `{det = 1}` and
  renormalised (`isHaarSO_haarSO`, `exists_isHaarSO`). The set `{det = 1}` has positive mass, because a reflection
  maps it onto `{det = −1}`, and the two sets together carry mass 1.
- *Bi-invariance.* The predicates `IsHaarO`, `IsHaarSO` ask only for left invariance. `IsHaarO.transpose` and
  `IsHaarO.right` (likewise for `SO`) derive invariance under transposition and right multiplication by a Fubini
  argument (`map_transpose_of_leftInv`): `∫∫ 1_B(Vᵀ… )` is computed both ways on `η ⊗ η`.

`thm_spectral_iii` holds for all n ≥ 1 and p ≥ 3 in `Limit/SpectralIII.lean`.

- *Orbit averaging* (`orbit_avg`). For `η` Haar on `O(m)`, `m ≥ 2`, a weight `c(det O)` and `Ψ ≥ 0`,
  `∫ c(det O) Ψ(Oy) dη = (∫ c(det O) dη) · E_θ Ψ(|y|θ)`. The inner integral is invariant under `y ↦ Qy`, `Q ∈ SO(m)`
  (right invariance), and `SO(m)` is transitive on spheres (`exists_SO_map`; a reflection fixes the determinant).
  Averaging over `θ` and Tonelli finish the proof. This is the precise form of "given `𝔖`, `U` is Haar on a coset of `SO(n)`".
  The coset never appears: the weight `c` carries the conditioning on `det`.
- *Per-`Δ` identity* (`perD`): averaging both Haar factors in `1_C(D, det O, det W) 1{Φ(ODWᵀR) ≤ x}` gives
  `(∫∫ 1_C) · G(D)`. Here `G(D) = E_u P_θ(Φ(√(n uᵀW'u)θ) ≤ x)` (`Gang`); the `V` side uses transpose invariance and
  `|R|² = p`.
- *Joint law* (`svd_lintegral`): from `indep` and `indepU`, `(Δ, V, U)` has law `μ_Δ ⊗ η_V ⊗ η_U`.
- *Conclusion.* `G(Δ)` satisfies the defining identity of `P_𝔖(A)` on every `𝔖`-set
  (`ae_eq_condExp_of_forall_setIntegral_eq`). `G(UΔVᵀ) = G(Δ)` for orthogonal `U`, `V` (`Gang_orth`), which gives
  the stated right-hand side.
- *Sign and polar law.* At n = 1 a rotation on the right sends R to −R and preserves the determinant. Averaging the two signs gives the uniform law on the zero-sphere. `spectral_product` tests the conditional law against arbitrary Borel sets. `spectral_polar` proves independence of the radius and the uniform direction in that product representation.

### `thm:spectral` (i): concentration given the spectrum (2026-12-21)

`thm_spectral_i` is proved in `Limit/SpectralI.lean`, with `c₀ = 1/96`. The concentration on cosets is in
`Limit/HaarConc.lean`. Neither file has a `sorry`.

- **Correction to the paper.** The paper stated the bound `exp(−c₀t²/(c n s_max²))`. Its proof used the
  log-Sobolev inequality of the smaller group and took it to be `SO(p)`, so it assumed `p ≤ n`. For `n ≪ p` the bound
  is false. Take `n = 3`, a single `L = √3 e₁` and a dense code `R`. Then `V₁ ≈ −√(3p)|Δᵀu|` with `u` uniform on
  `S²`, which fluctuates by order `s√p`. The corrected bound has `n + p` in place of `n`:
  `exp(−c₀t²/(c(n+p)s_max²))`. For `p ≤ n` this is the old bound with `c₀` halved. `paper3.tex` and the notes now
  state the corrected bound, with the counterexample as `rem:spectralnp`. `cor:spectral` keeps its statement; its
  constants (`κ(δ)` and the exponent) now carry a factor `1 + α⁻¹`.
- **Coset concentration without log-Sobolev** (`HaarConc.lean`, `cosetHaar_mgf`). For `μ` Haar on a coset of `SO(n)` and
  `f` `L`-Lipschitz in the Frobenius norm: `∫ e^{λ(f − ∫f)} dμ ≤ e^{24λ²L²/n}`. The route is coarse Ricci curvature
  for the walk `K f(O) = E f(e^{εA}O)`, with `A` a standard Gaussian skew-symmetric matrix:
  - one step is sub-Gaussian (`kern_mgf_step`), by Gaussian concentration of `A ↦ f(e^{εA}O)`;
  - slopes contract by `√(1 − (n−2)ε²/8)` (`kern_slope_contract`), by coupling the steps from two nearby points
    (`coupling_err`, `contract_pt`, `contract_EW`);
  - iterating gives a bound on `∫ e^{λ(f−∫f)}` (`mgf_bounded`). The iterates converge to the mean, because `SO(n)` is
    path-connected by products of plane rotations of bounded cost (`exists_pathCost`);
  - Hoeffding (`cosetHaar_mgf_hoeffding`) covers `n ≤ 2`. For `n ≥ 3` the constant is `8/(n−2) ≤ 24/n`.
- **Tensorisation** (`prod_mgf`). On a product of cosets, `F` `L₁`-Lipschitz in `O` and `L₂`-Lipschitz in `W` gives
  `e^{24λ²(L₁²/n + L₂²/p)}`. Chernoff (`chernoff_prod`) gives the tail `exp(−t²/(96K²(1/n+1/p)))`.
- **Lipschitz bounds.** `V₁(ODWᵀ)` is `s_max √(cnp)`-Lipschitz in `O` and in `W` (`V1X_lip_left`, `V1X_lip_right`).
  Then `K²(1/n + 1/p) = s_max² c (n+p)`. `opn(UΔVᵀ) = opn Δ` for orthogonal `U`, `V` (`opn_orth`).
- **Conditional law given `𝔖`.** `svdKer` is the kernel `(Δ, d₁, d₂) ↦ ν_{d₁} ⊗ ν_{d₂}`, where `ν_d` is Haar
  restricted to `{det = d}` and normalised. `joint_law` shows that `(𝔖, (U, V))` has law `law(𝔖) ⊗ₘ svdKer`. Its
  proof uses `svd_lintegral` and splits along the determinant (`lintegral_kU`). Mathlib's
  `condDistrib_ae_eq_of_measure_eq_compProd` and `condExp_prod_ae_eq_integral_condDistrib'` then give
  `condP_tail_eq`: a.s., the conditional tail is the tail under `svdKer(𝔖)`. The matrix spaces get a
  `StandardBorelSpace` instance (`stdBorelMat`). `cosetHaar_restrict` identifies each `ν_d` as Haar on a coset of
  `SO(n)`.
- **`cor:spectral`** (`CorSpectral.lean`, `cor_spectral`). (a) `E N^𝔖 = N_n` (`integral_NS`) and Markov give `x_FM ≤ x_q`;
  `P(V₁ ≤ y) ≤ ε + P(N^𝔖(y) > ε)` (`prob_le_NS`). The bound on `E V₁/n` uses `E|V₁ − EV₁| ≤ √(4cn e^{1/2})`
  (`absdev_svd`) instead of the uniform integrability `eq:ui`, so `max|f| ≤ C_f n` is not needed; the paper now says so.
  (b) On `{N^𝔖 > 0, S^𝔖/(N^𝔖)² ≤ e^{δn}, ‖Δ‖ ≤ √α + 2}` (a `σ(𝔖)`-event), `E_𝔖V₁ ≤ xn + √(96c̄(n+p)C²(δn+1))`
  with `c̄ = c + 1`, `C = √α + 2` (`upper_single`, using `spectral_i_le`, the a.s. form of `thm:spectral`(i) with any
  `C ≥ s_max`); `P(s_max > √α + 2) → 0` by `opn_tail_Xlaw` (Gordon, any `α > 0`) and `opn_orth`. `L¹` from
  convergence in probability, `absdev_svd`, and convergence of the means.
- **`thm:edgeub`** (`Planted.lean`). The Lean statement (`limsup E V₁/n ≤ √s_q`, pure code, annealed) follows at once
  from `thm_hiersupinf_lim` (`lim E V₁/n = √s_q`), which comes from `prop:allcodes`(b) and the quenched radial lemma
  in all regimes. The paper's edge-conditioning proof, whose point is to avoid the condensed case of `lem:qradial`, is
  not formalised; it would need `lem:radial` for `W'` restricted to `e₁^⊥` (a spectrum with one eigenvalue removed).
- **`prop:plantedub`** (`Planted.lean`). `ê`, `f̂` are the first basis vectors. The residual `P^⊥X'P^⊥` on the last
  `n − 1` rows and `p − 1` columns is `√((p−1)/p)` times the `Xc` of the residual problem, built from the noise
  restricted to those indices (`resid`, law `gam (n−1) (p−1) 1` by `pi_map_comp_injective`). Deterministically,
  `V₁(X̂)/n ≤ √(w'₋(m+δ) + (1−m+δ)Y²)` with `Y` the residual value over `n − 1` (`V1hat_le`). The right side is
  `√(1−m+δ)`-Lipschitz in `Y`, and `prop:fixedcode`(a) (convergence in probability and of the mean, `Y ≥ 0`) gives
  `Y → √s_{γ'}` in `L¹`. The paper's proof stopped at the bound in probability; the expectation step is now in the
  paper too.
- **Random planted codes.** `mask_law` conditions on the entire selection mask. [ResidualTp](../GaussianComparison/Limit/ResidualTp.lean) integrates a summable failure bound uniform in the count. [ResidualCount](../GaussianComparison/Limit/ResidualCount.lean) proves the almost-sure count exponent γ − C(√a) on [a,a+2δ]. `Planted.random_upper` uses the two-phase identity with residual level max(s_q,y_*) and lets δ decrease along a countable sequence. No independence across dimensions is needed.

### Proof of `prop:finiterank` (2026-12-21)

`Limit/FiniteRank.lean`, theorem `prop_finiterank`; no `sorry`. The Lean route avoids the density of the projection
used in the paper's proof of (a).

- **The probability.** `ψ_n(x,r) = η{O : φ(r, UᵀOθ₀) ≤ x}` (`psi_eq`). The map `O ↦ Φ_O` is only a.e. measurable,
  since `φ(r,·)` is continuous on the ball only: `aemeas_F` compares it with `φ(r, rball ·)`, where `rball` is the
  radial retraction onto the ball. On orthogonal `O`, `UᵀOθ₀` lies in the ball (`cO_ball`, via `sqn_proj_le`).
  Orbit averaging (`haar_real_eq`, from `orbit_avg`) replaces `Oθ₀` by a uniform unit vector. A rotation `Q` with
  `UᵀQ = Eᵀ` (or `R Eᵀ`, `R` taking `e₁` to `c₀/|c₀|`) moves `U` to the first `m` coordinates (`exists_rot`), and
  `unitUnif_real_eq_gauss` writes the uniform vector as `z/|z|`, `z` standard Gaussian.
- **Upper bound** (`proj_upper`, `psi_upper`, `fr_upper`). `P(Σ_{k<m} z_k² ≥ ρ²|z|²) ≤ exp(½(n−m) log(1−ρ²) + ½m log n + 1)`
  by `chernoff_quad` with `2t = (1−1/n)/(1−ρ²)`. For `L < inf_K C`, `ρ² = 1 − e^{−2L}` gives `K ⊆ {|c|² ≥ ρ²}`.
- **Lower bound** (`F_lower`, `incl_bound`, `proj_lower_gauss`, `psi_lower`, `fr_lower`). With `a = |c₀| < 1` and
  `w = 1 − a²`: `z₁ ∈ [√n a, √n a + 1]` (`gauss_interval`), and the coordinates `k ≥ 2` in the window
  `Σ_{k≥2} z_k² ∈ nw(1 ± η)` with `Σ_{2≤k≤m} z_k² ≤ ηn`. The window is bounded below by tilting the coordinates `k > m`
  to variance `w` (`tilt_lower`), with Chebyshev under the tilted law (`cheb_finset`, from `pi_sumsq_dev`). On this event
  `|Eᵀz/|z| − a e₁|² ≤ 2(32/n + 2η² + η)` (`incl_bound`). Hence `ψ_n(x',r) ≥ exp(−n(C(a) + η/w + 1/√n + 3/n))`, and
  `η → 0` after `n → ∞`. The case `m = 0` is trivial (the event is sure).
- **(b), (c).** Abstract threshold lemmas (`thresh_chain`, `thresh_flat`, `thresh_countable`) for antitone `EReal`
  functions. Non-emptiness: `j(x,r) = ⊤` for `x < −√w'₊ − C_f − 1` (from (a) and `Jp_eq_top`, which uses
  `psiN_eq_zero`); `Λ_j(φ(1,0)) ≤ I_q(1) ≤ 0`. Countability: a rational in each interval `(x_j⁻, x_j⁺)`, injective
  since `Λ_j` takes the value `γ` there. Convergence from `prop_remclassq_gen` and `prop_remclass`. The paper's proof
  of (b) now states the non-emptiness of the threshold sets, and (a) has a paragraph on the Gaussian route.

### Proof of `lem:ranktwo` (2026-12-21)

`Limit/RankTwo.lean` proves `lem_ranktwo` by a joint tilt on the open interval. `Limit/RankExtended.lean` gives `ranktwo_extended` for all s below the upper edge. Its scaled log is −∞ at zero probability and its rate is +∞ on an empty feasible set.

- **Reduction to a Gaussian pair** (`haar_pair_ge`, `p ≥ 3`). The pair probability `g(w₁,w₂)` depends only on the
  angle (`SO(p)` invariance, as in `lem:pairangle`). Take `z₁, z₂` i.i.d. standard Gaussian and `x_i = z_i/|z_i|`.
  Put `ρ = x₁·x₂`, `b = (x₂ − ρx₁)/√(1−ρ²)` and `w_± = √((1+q)/2) x₁ ± √((1−q)/2) b` (`wv`). Then `w₊·w₋ = q`
  (`wv_dot`), and `(z₁,z₂) ↦ (Oz₁,Oz₂)` maps `w_±` to `Ow_±` (`wv_orth`). Fubini on `η' ⊗ (γ⊗γ)` gives
  `P_z(w₊, w₋ ∈ A_s) ≤ g(u₁,u₂)`. `specDiag_event` replaces `Λ` by `diag(dW)` (a rotation of `(z₁,z₂)`).
- **Rank-two algebra** (`pair_quad_le`, `rank2_real`). Suppose the Rayleigh quotients are `≤ m_± + ε`, and
  `|ρ|, |x₁ᵀΛx₂| ≤ θ ≤ 1/2`. Then `w_±ᵀΛw_± ≤ ((1+q)(m₊+ε) + (1−q)(m₋+ε))/2 + 6θ(1+K)`.
- **Joint tilt** (`pair_gauss_lower`, `pair_qlower_finite`). Both vectors are tilted at once, as in `lem:qradial` (b).
  Each has its own tilt `t_±` and its own condensation coordinate, with `k₀ ≠ k₁`. Each Rayleigh-quotient window
  costs `e^{−p(I_q(m_±)+ε)}` (the one-vector analysis, `side_prep`, with the Chebyshev budget `1/8`). The cross sums
  `Σ z₁ₖz₂ₖ` and `Σ dₖz₁ₖz₂ₖ` stay at most `θ√(|z₁|²|z₂|²)` with probability at least `1/2` under the tilted
  product law. This comes from Chebyshev for the bilinear form off the coordinates `k₀, k₁` (`cheb_bilin`), and from
  `|z₂,k₀|, |z₁,k₁| ≤ 4/√κ` on them (`cheb_coord`). The cross terms are therefore `O(√p) = o(p)`.
- **Asymptotics** (`qhyp_core`, `exists_two_eig_near`, `pair_sizes`, `ranktwo_lower`). `qhyp_core` is
  `qradial_b_core` restated so that, with probability tending to one, the bundle `QHyp` holds at every index near
  `e`. With probability tending to one there are two distinct eigenvalues within `δ` of `e`, by the gap of `Φ` and
  `cnt_upper`/`cnt_lower`. The paper's step of lowering the radius is not needed: the slack in
  `(1+q)m₊ + (1−q)m₋ < 2s` absorbs `ε` and `θ`.
- **The `R_q` form** (`strict_pair`, `ranktwo_rq`). A near-optimal pair with `≤ 2s` is made strict at a cost of `γ`
  in `I_q`. If one coordinate is `> 1`, it is lowered (`Iq_mono_high`). If it is `< 1`, continuity (`continuousOn_Iq`)
  is used. At `m = 1`, the bound `I_q(r) < γ` for `r ∈ (s_γ, 1)` (`Iq_lt_of_gt_sq`) is used, together with
  `I_q ≥ 0` (`Iq_nonneg`).

### Proof of `prop:rootcond`(b) (2026-12-21)

`Limit/RootCond.lean`, theorem `prop_rootcond_b`; no `sorry`, standard axioms only. The theorem takes the two hypotheses below. Their derivation is in [edge estimates](#edge-estimates).

- `EdgeGap α n p`: for every `C > 0`, with probability `→ 1` some index `k₁` has `d_{k₁} + C log p / p ≤ d_k` for all
  `k ≠ k₁` (the bottom eigenvalue is simple, with a gap much larger than `log p / p`);
- `EdgeStieltjes α n p`: `p⁻¹ Σ_{k ≠ k₁} 1/(d_k − d_{k₁}) → 𝖦(w'₋)` in probability at the bottom index `k₁`.

The direct proof in Appendix A.8 uses an integration by parts identity at a spectral parameter that moves with the minimum.
`λ₁ → w'₋` is proved (`edge_low`, `exists_eig_near`). The paper's proof now names these inputs as (E1)–(E2).

- **Eigenbasis** (`range_eigs_smul`, `frob_Oev_sq`, `event_eq`). The `sInf` of the eigenvalues in the statement is
  `min d`. When the bottom is simple, every unit `e₁` with `W'e₁ = λ₁e₁` has `frob(Ou, e₁)² = u_{k₁}²`, so both events
  become Gaussian events `Wset ∩ Dset`, `Wset` in the eigenbasis.
- **Split and tilt** (`gauss_split`, `window_iff`, `tilt_lintegral`). Fubini over the bottom coordinate `ζ`. The
  window's section is `ζ² ∈ [A, A']` with `A = Σ(κ_j − 1)z_j²`, `κ_j = (d_j − λ)/(r₊ − λ)`. Integrating `e^{−A/2}`
  against the bulk gives `Π κ_j^{−1/2}` times the tilted law `Q_κ`.
- **Upper/lower bounds** (`core_upper`, `core_lower`, `core_incl`). `P(W ∩ D) ≤ √p Π E_Q[e^{C₂/2p}; Goodᶜ]` and
  `P(W) ≥ c₀(2p)^{−1/2} Π Q(Good)`, with `Good = {|Σκz² − n| ≤ δn, |Σz² − Σκ⁻¹| ≤ δn}`.
- **Tails** (`wchi_upper`, `wchi_lower`, `tilt_bad_le`, `tilt_bad_exp`). `Q(Goodᶜ) ≤ 2e^{−δ²n/16} + 2e^{−κ_min δ²n/(16K)}`.
- **Good event** (`pure_dev`, `good_props`, `mval`). On `Good` the condensed fraction lies within `ε` of
  `1 − (s_q − w'₋)𝖦(w'₋) = 1 − c(s_q) = m`, and `0 < m < 1` (below the window `c(s_q) < 1`).
- **Assembly** (`det_bound`, `per_X`, `asym_real`). With `C = 192ρ₀K/δ²`, `κ_min n ≥ 3 log p`, and the ratio bound
  `P(W ∩ D) ≤ ε P(W)` holds for `p` large.

<a id="paper-III-future"></a>
## Revised symmetric path

The transport identity uses time 1−t in Paper V, depth p, variance p^(−1/2), and equal inverse temperatures. Conditional on the common inner field and outer replicas, the inner means are unchanged. The new statement concerns replicas sharing a prefix. It makes no claim that these are the original independently perturbed replicas. Inner positivity remains an assumption. For the cone case the convex hull of each inner set lies in the cone.

### Edge estimates

These modules use `GaussianComparison.Limit`. The conclusions concern the original `Xlaw`, with the squared singular values divided by the limiting aspect α.

**Direct Gaussian proof (Appendix A.8).** [EdgeUniform](../GaussianComparison/Limit/EdgeUniform.lean) proves `Edge.gaussian_sparse` and `Edge.gaussian_inputs` from α > 1 and `Sizes α n p` alone. With probability tending to one the number of other eigenvalues within t of any bottom eigenvalue is at most K p t^(6/5), simultaneously for all t ≥ 0. [EdgeInputs](../GaussianComparison/Limit/EdgeInputs.lean) converts this to (E1) and (E2).

1. `EdgeBottom`, `EdgeMoving`, `EdgeDifferential` and `EdgeDivergence` differentiate the resolvent field at the minimum minus t. `EdgeGrowth`, `EdgeStein`, `EdgeSource` and `EdgeCoordinate` justify Gaussian integration by parts. [EdgeLoop](../GaussianComparison/Limit/EdgeLoop.lean) proves `loop_equation`, including the derivative of the moving minimum.
2. `EdgeSplit`, [EdgeBarrier](../GaussianComparison/Limit/EdgeBarrier.lean) and `EdgeTest` compare the traces after removing one minimum at shifts p^(−2) and r². `EdgeGordon` and `EdgeRare` control a low minimum using the finite aspect n/p.
3. For r = k^(−10) and p ≥ k^48, `EdgeCharge`, `EdgeNeighbours` and [EdgeGrid](../GaussianComparison/Limit/EdgeGrid.lean) give a summable O(k^(−2)) probability bound. The final cell includes all widths down to zero. [EdgeFixed](../GaussianComparison/Limit/EdgeFixed.lean) uses the Marchenko–Pastur law for each fixed cell. Dominated convergence and rescaling by α finish the proof in `EdgeUniform`.

**Additional results.** In [EdgeSimple](../GaussianComparison/Limit/EdgeSimple.lean), [EdgeDensity](../GaussianComparison/Limit/EdgeDensity.lean), `simple_dW_ae` proves almost-sure simplicity of the entire spectrum for n ≥ p > 0. The determinant of the matrix of power traces is the squared Vandermonde determinant. A rectangular diagonal example makes it nonzero. On each affine line through that example its zeros form a finite set. Fubini, translation and scaling give the volume-null result, which passes to the Gaussian law. This rules out ties without giving a rate for small positive spacings.

In [EdgeResolvent](../GaussianComparison/Limit/EdgeResolvent.lean), `edgeStieltjes_lower` proves that the probability of falling below the target by any fixed ε > 0 tends to zero for α > 1 and arbitrary `Sizes`. Write w for the limiting lower edge and T(z) for the empirical trace of the resolvent divided by p. On the event |λ₁ − w| ≤ δ/2, the singular sum is bounded below by 2T(w − 3δ) − T(w − δ). The combined kernel is nonpositive at the minimum, even for ties. Both fixed traces converge by `emp_conv`, and `mpG_left` handles δ decreasing to zero.

**Alternative route via spacing and rigidity.**

1. [EdgeSpacing](../GaussianComparison/Limit/EdgeSpacing.lean) proves `PositiveSpacingLimit.gap` via the closed-set inequality for weak convergence. The limit of p^(2/3)(λ₂ − λ₁) must give zero mass to (−∞, 0]. This suffices for the p^(−3/4) lower bound with high probability and hence (E1).
2. [EdgeClassical](../GaussianComparison/Limit/EdgeClassical.lean), [EdgeRigidity](../GaussianComparison/Limit/EdgeRigidity.lean) prove the uniform upper bound K s^(3/2) for the Marchenko–Pastur mass within s of the moving lower edge, with a change of constant K. At q = n/p, `EdgeRigidity` allows a common error of order oₚ(p^(−3/5)) in the eigenvalues rescaled by α/q. It requires an upper bound on the minimum and lower quantile bounds at ranks r starting at zero. `EdgeRigidity.bulk` yields separation of order (r/p)^(2/3) above rank p^(1/10).
3. [EdgeRanks](../GaussianComparison/Limit/EdgeRanks.lean), [EdgeCrowding](../GaussianComparison/Limit/EdgeCrowding.lean), [EdgeInputs](../GaussianComparison/Limit/EdgeInputs.lean) combine the two scales. The split at p^(1/10) allows a weaker rigidity hypothesis than the paper’s split at p^(1/12). The number of other eigenvalues at distance at most t from the minimum is bounded by K p t^(6/5) simultaneously for all t ≥ 0. A dyadic sum gives a bound of 64 K u on the normalised inverse-gap sum within u^5. Away from this interval a fixed resolvent controls the upper tail. `SparseEdge.inputs` therefore gives both (E1) and (E2) directly from the counting estimate.

The alternative route still assumes `PositiveSpacingLimit` and `EdgeRigidity`. Neither is needed by [EdgeEndpoints](../GaussianComparison/Limit/EdgeEndpoints.lean).

### Joint replicas

The modules below use the namespace `GaussianComparison.Limit.Replica`. At sequence index `j`, the band argument uses `dimB j = p j − 1` bulk coordinates. The column counts can repeat or skip values. The inverse temperature is called `β` in the collision theorem and `λ` in the manuscript. The inner level is already at zero temperature.

| Step | Proof in Lean | Inputs and scope |
|---|---|---|
| Energy selection | [ReplicaSelection](../GaussianComparison/Limit/ReplicaSelection.lean), `energy_tail` | Finite exponential bound against the partition sum at the smaller inverse temperature. The entropy argument below also controls the mean absolute deviation. |
| Uniform angular estimate | [Replica](../GaussianComparison/Limit/Replica.lean), `peak_tail`, `window`, `select_window`, `gibbs_condensation` | A buffer below the energy band lets the layer-cake argument handle every level of the decreasing weight. The conclusion controls root mass and the maximum squared bulk coordinate together. |
| Spectral data | [ReplicaLimit](../GaussianComparison/Limit/ReplicaLimit.lean), `spectralBand`, `selected_record`, `compact_test` | Deterministic edge convergence, gap times dimension dominating every multiple of log dimension, convergence of the mean inverse spacing and diverging buffer width in extensive units give the band estimates. `Selection` encodes the one-word distribution and energy localisation. |
| Collision | [Replica](../GaussianComparison/Limit/Replica.lean), `stein_weight`, and [JointReplica](../GaussianComparison/Limit/JointReplica.lean), `collision_bound`, `collision`, `collision_vanish` | The site measure includes the multiplicity of the marked word. It has a standard normal bottom coordinate independent of the other data. The weight is the actual logistic expression conditional on those data. Normalisation and integrability are explicit in `Regular`. |
| Joint law | [JointReplica](../GaussianComparison/Limit/JointReplica.lean), `spin_sq`, `pair_mse`, `joint_mse`, `distinct_limit`, `endpoint_limit`, and [ReplicaLimit](../GaussianComparison/Limit/ReplicaLimit.lean), `prop_jointrep`, `signed_tests` | The two squared errors use the same coordinate signs. The off-diagonal mass tends to κ/λ, so division is justified. The conditional mean-square limit yields the symmetric two-atom law for Lipschitz tests after disintegration on the fair root sign. The λ-weighted kernel tends to 2κAB for a fixed last level. |
| Auxiliary blocks | [ReplicaSelection](../GaussianComparison/Limit/ReplicaSelection.lean) and [ReplicaLimit](../GaussianComparison/Limit/ReplicaLimit.lean), `auxiliary_limit` | Given a leaf probability majorant, a vanishing largest typical weight and vanishing weighted exceptional masses, the diagonal probability and the expected nonnegative pair error vanish. |
| Original code and spectrum | [ReplicaEnsemble](../GaussianComparison/Limit/ReplicaEnsemble.lean), `marked_code`, `orig_collision`, `orig_spectral`, `mix_normalised` | Marking one of the m+1 i.i.d. words leaves m competitors. The first and second moments of the conditional logistic weight give the selected law and collision probability. Rotation and Gaussian normalisation give the Rayleigh quotient. |
| Identification of the site | [ReplicaRadius](../GaussianComparison/Limit/ReplicaRadius.lean), [ReplicaRecord](../GaussianComparison/Limit/ReplicaRecord.lean), [ReplicaSite](../GaussianComparison/Limit/ReplicaSite.lean) | `radial_mean` applies to homogeneous directional tests. `of_weight` constructs the record distribution. `matrix_regular`, `Frame.bottom`, `Frame.score_law` and `ensemble_diagonal` verify the finite identities at a positive minimum eigenvalue. |
| Collision limit for the original ensemble | [ReplicaConditional](../GaussianComparison/Limit/ReplicaConditional.lean), `conditional_diagonal`, and [ReplicaAverage](../GaussianComparison/Limit/ReplicaAverage.lean), `average_good`, `orig_limit` | For every matrix sequence in the given good sets, a spectral band and energy localisation yield the conditional limit. Boundedness and vanishing probability of the complements give the limit of `orig0` with the diagonal indicator. `collision_vanish` applies as λ decreases to κ. |
| Poisson cascade | [ReplicaMarks](../GaussianComparison/Limit/ReplicaMarks.lean), `poisson_marking`, `distinct_marks`, `separation_pos` | For diffuse marks and 0 < ζ < 1, the unnormalised law on distinct leaves equals a positive factor depending only on ζ times the product of the tilted laws. This suffices to remove the conditioning bias without evaluating the factor. |
| Gaussian outer field | [ReplicaOuter](../GaussianComparison/Limit/ReplicaOuter.lean), `Outer.cascade_pair`, `selected_index`, `probabilities`, and [ReplicaOuterLimit](../GaussianComparison/Limit/ReplicaOuterLimit.lean), `Outer.outer_limit` | For an inner factor with specified normalised tilt and an affine Gaussian outer field, the two tilted factors separate. The index law integrates the Gibbs probabilities against the outer tilt. Gaussian moments bound the probability of a repeated index or an atypical right overlap under explicit rate assumptions. |
| Original overlaps | [ReplicaOrbit](../GaussianComparison/Limit/ReplicaOrbit.lean), [ReplicaAxes](../GaussianComparison/Limit/ReplicaAxes.lean), [ReplicaPair](../GaussianComparison/Limit/ReplicaPair.lean), [ReplicaMarginal](../GaussianComparison/Limit/ReplicaMarginal.lean), [ReplicaLoss](../GaussianComparison/Limit/ReplicaLoss.lean), [ReplicaOff](../GaussianComparison/Limit/ReplicaOff.lean), [ReplicaSigned](../GaussianComparison/Limit/ReplicaSigned.lean), `orbit_test`, `meanK_orbit`, `code_record`, `pair_loss`, `orig_joint_limit` | Reflect the first distinct word in the eigenbasis. The same signs act on both overlaps, and the marginal error bound survives integration against the actual code. Normalising by the off-diagonal probability gives the symmetric two-atom law for bounded Lipschitz tests. |
| Selected energy | [ReplicaEnergy](../GaussianComparison/Limit/ReplicaEnergy.lean), [ReplicaBand](../GaussianComparison/Limit/ReplicaBand.lean), `gibbs_excess`, `selected_energy`, `shrinking_window`, `spill_ray` | Relative entropy at a smaller inverse temperature, the frozen free energy and the minimum lower tail give mean absolute convergence. Two applications of Markov’s inequality control the conditional mass outside a shrinking window under Xlaw. |
| Original endpoint | [ReplicaSpectral](../GaussianComparison/Limit/ReplicaSpectral.lean), [ReplicaEdge](../GaussianComparison/Limit/ReplicaEdge.lean), `original_spectral_limits`, `below_us`, `optimal_original`, `original_edge_limits` | Intersect the spectral sets with the energy sets, choose a buffer of width 1/√j and apply spectralBand. The collision limit and conditional joint law use the paper’s optimal A, B and κ. |
| Inner Gaussian tilt | [ReplicaInner](../GaussianComparison/Limit/ReplicaInner.lean), [ReplicaTilt](../GaussianComparison/Limit/ReplicaTilt.lean), [ReplicaAngular](../GaussianComparison/Limit/ReplicaAngular.lean), [ReplicaLeft](../GaussianComparison/Limit/ReplicaLeft.lean), [ReplicaPhysical](../GaussianComparison/Limit/ReplicaPhysical.lean), `inner_gap`, `inner_tail`, `inner_concentration`, `transverse_pair`, `left_concentration`, `physical_left` | The midpoint rate gap yields exponential concentration. The transverse second moment is at most 1/(n−1) for n > 1. The left observable equals the normalised inner product of the shifted fields. |
| Outer large deviations | [ReplicaCaps](../GaussianComparison/Limit/ReplicaCaps.lean), [ReplicaFree](../GaussianComparison/Limit/ReplicaFree.lean), [ReplicaMass](../GaussianComparison/Limit/ReplicaMass.lean), `cap_moment`, `normalizer_lower`, `boosted_totals` | A two-direction spherical exponential moment controls both exceptional sums. The hard maximum supplies the normaliser lower bound. |
| Selected indices | [ReplicaTransverse](../GaussianComparison/Limit/ReplicaTransverse.lean), [ReplicaRight](../GaussianComparison/Limit/ReplicaRight.lean), [ReplicaGood](../GaussianComparison/Limit/ReplicaGood.lean), [ReplicaOptimal](../GaussianComparison/Limit/ReplicaOptimal.lean), `transverse_bound`, `right_good`, `right_concentration`, `auxiliary_optimal` | For deterministic root norm ratios tending to one, the conditional probability of a repeated index or an atypical right overlap tends to zero in code probability. The same theorem gives left concentration at the optimal parameters. |
| Gaussian cascade | [ReplicaLeaves](../GaussianComparison/Limit/ReplicaLeaves.lean), [ReplicaConditioned](../GaussianComparison/Limit/ReplicaConditioned.lean), `gaussian_leaves`, `gaussian_conditioned`, `sampled_right` | Conditioning on distinct leaves gives a product of the tilted laws. Integrating the two sampled indices yields the right error probability. |
| Spectral sets | [ReplicaTypical](../GaussianComparison/Limit/ReplicaTypical.lean), [ReplicaSets](../GaussianComparison/Limit/ReplicaSets.lean), [ReplicaPaths](../GaussianComparison/Limit/ReplicaPaths.lean), `diagonal_sets`, `edge_data`, `typical_sets`, `typical_path` | Take measurable hulls of the bad events and choose increasing tolerances for the gap and decreasing tolerances for the edge and inverse spacing. Correct the eigenvalue scale from α to n/p and the bulk normalisation from p to p−1. A finite prefix can be replaced by square matrices and singleton identity sets without changing the limits. |
| Original Gibbs limits | [ReplicaOriginal](../GaussianComparison/Limit/ReplicaOriginal.lean), [ReplicaEndpoint](../GaussianComparison/Limit/ReplicaEndpoint.lean), `original_pair`, `mixed_target`, `mixed_joint`, `remainder_eq`, `iterated_endpoint` | The clipped product test agrees almost surely with the physical mixed overlap. Specialising cor_hierend to one level gives the finite remainder. Taking the dimension limit first and then β ↓ κ gives collision probability zero and scaled remainder 2κAB. |
| Random radii | [ReplicaRoots](../GaussianComparison/Limit/ReplicaRoots.lean), [ReplicaLeftRoot](../GaussianComparison/Limit/ReplicaLeftRoot.lean), [ReplicaRightRoot](../GaussianComparison/Limit/ReplicaRightRoot.lean), `gaussian_average`, `innerFail_meas`, `left_root_limit`, `right_root_limit` | Gaussian norm concentration transfers the deterministic sequence estimates to integrated errors. The right error includes a repeated word and is first averaged over the spherical code. |
| Return to the original coordinates | [ReplicaRotate](../GaussianComparison/Limit/ReplicaRotate.lean), [ReplicaOuterRotate](../GaussianComparison/Limit/ReplicaOuterRotate.lean), `rotate_law`, `raw_align`, `index_rotate`, `outer_align` | Rotate the shifted inner field and its tilted measure. Rotate the code and the leaf noise together for the outer index probabilities. The argument includes a zero root and needs no measurable choice of rotation. |
| Joint auxiliary law | [ReplicaRawLeaves](../GaussianComparison/Limit/ReplicaRawLeaves.lean), [ReplicaBlock](../GaussianComparison/Limit/ReplicaBlock.lean), [ReplicaAuxiliary](../GaussianComparison/Limit/ReplicaAuxiliary.lean), `raw_conditioned`, `raw_sample`, `block_formula`, `joint_formula`, `auxiliary_pair` | The distinct-block mass is constant in the roots and code. The conditioned law is the square of the product tilt. The probability of a repeated index or either overlap error tends to zero after integrating both Gaussian roots and the code. |
| Conditional probability measure | [ReplicaLaw](../GaussianComparison/Limit/ReplicaLaw.lean), [ReplicaWeak](../GaussianComparison/Limit/ReplicaWeak.lean), `off_mass`, `off_integral`, `tests_weak`, `original_weak` | Push the off-diagonal Gibbs weights through the original overlap map and normalise by their total mass. That mass tends to κ/λ > 0, so the zero-mass fallback is eventually irrelevant. Mathlib’s Lipschitz criterion yields weak convergence to equal masses at (A,B) and (−A,−B). |
| Hard winner | [ReplicaWinner](../GaussianComparison/Limit/ReplicaWinner.lean), [ReplicaHardIndex](../GaussianComparison/Limit/ReplicaHardIndex.lean), [ReplicaHardRoot](../GaussianComparison/Limit/ReplicaHardRoot.lean), `winner_max`, `hard_probs`, `winner_concentration`, `hard_root_limit` | Select the least maximiser after reversing the field signs. The tilted winner probabilities obey the same first-moment bound with the hard maximum as normaliser. The outer bound integrates the code and root. |
| Hard distinct blocks | [ReplicaHardLeaves](../GaussianComparison/Limit/ReplicaHardLeaves.lean), [ReplicaHardBlock](../GaussianComparison/Limit/ReplicaHardBlock.lean), [ReplicaHardLimit](../GaussianComparison/Limit/ReplicaHardLimit.lean), `hard_conditioned`, `winner_pair`, `hard_block_formula`, `hard_joint_formula`, `hard_auxiliary_pair` | The Poisson tilt of the largest Boltzmann factor gives the hard mark law. Normalising by the distinct-block mass and integrating both roots and the code gives the joint limit. |

**Scope of the results**

- **10.15.** For arbitrary admissible dimension sequences below the window, `original_pair_gaussian` proves the fixed-temperature collision and conditional test limits. `original_weak_gaussian` gives the conditional two-atom law in the weak topology. `iterated_endpoint_gaussian` proves vanishing collision and the scaled remainder limit as β decreases to κ after the dimension limit. All three use the [direct Gaussian count](#edge-estimates).
- **10.16.** `auxiliary_pair` and `hard_auxiliary_pair` apply to general size sequences with fixed β > κ and τ² ≥ τ²_min. For every ε > 0, each of `jointError` and `hardJointError` controls the union of a repeated word, a left error ≥ ε and a right error > ε. Only distinct blocks are conditioned upon. The outer Gaussian signs are reversed as in the manuscript. Hard minimisation changes the leaf selection rule while keeping β finite. The conditional hard mark law is independent of β.

Neither endpoint theorem asserts a limit at intermediate interpolation times.

### Weaker tests

`cor_secmom` and `cor_secmompos` use a right liminf. `spectral_ratio_bound` gives the averaged spectral test in `cor_spectral` without a uniform landscape envelope. [Level](../GaussianComparison/Limit/Level.lean) proves necessity and sufficiency of the boundary inequalities and identifies the weighted tail integrals. The adaptive entropy condition is now log(3/δ)/β → 0. [AdaptiveOpt](../GaussianComparison/Limit/AdaptiveOpt.lean) gives a sequence criterion and the comparison at the spectral optimum without a covariance sign proof.


## Lettered results and general form in the rewrite

Each row identifies the supporting declarations.

| Claim | Lean declarations | Basis | Scope |
|---|---|---|---|
| `thm:mainA` | `thm_secmom`, `cor_secmom` | Two moments | Expectation and probability. The absolute first moment follows by integrating the tails. |
| `thm:mainB` | `cor_spectral`, `spectral_product`, `qradial_ratio`, `prop_allcodes_a`, `thm_spread`, `thm_spread_random` | Spectral counts and spread | The threshold identification requires the count argument in the audit. Part (c) inherits α > 1. |
| `thm:mainC` | `thm_twophase`, `thm_edgeub` | Two-phase minimum and upper bound | The alternative proof by shrinking bands is outside Lean. |
| `thm:mainD` | `thm_cubelm`, `prop_cubelift`, `cube1rsb_optimum`, `prop_cubesm` | Hypercube | Critical energy is −ℱ/α. The overlap hypothesis is universal. |
| `thm:mainE` | `cor_kbounds_nosync_hull`, `lem_hiercode_closed`, `thm_hiersupinf_closed`, `thm_hiersupinf_lim` | Cone and pure-code identities | The optimisation uses B₀ < 1 and A₁ − A₀ ≥ 0. |
| `prop:remclassgen` | `prop_remclass`, `prop_remclassq_gen` | Angular lower and upper rates | Parts (i)–(ii) and (iii), respectively. No angular limit required. |

### Zero-margin perceptron

These two arguments in the text around `prop:frozenkm` are unnumbered. The declarations below belong to `GaussianComparison.Limit.Perc`. The [audit script](../scratch/check_paper3.py) checks their axiom reports separately from the numbered statements.

#### Removing the cap

* [PercTrunc](../GaussianComparison/Limit/PercTrunc.lean) proves `truncation` for every positive pair of dimensions and every natural cap M. The expected absolute difference of the normalised minima is at most E[(Z₊² − M)₊] for standard normal Z. We fix all rows except one, choose a minimiser for the remaining rows and integrate the deleted row first. This avoids choosing a measurable minimiser. The bound tends to zero by `tail_zero`.
* [PercLimit](../GaussianComparison/Limit/PercLimit.lean) proves the error bound p log 2/(nβ) in `soft_error`. Given convergence in L¹ of the bounded free energies, `ground_limit` proves convergence in L¹ of the capped minima and then of the full minimum. The limits run in the order dimension, inverse temperature β = b + 1, then cap M, with b and M natural numbers.
* [PercValue](../GaussianComparison/Limit/PercValue.lean) proves `value_limit` for the maximum on the nonnegative sphere. When all fields are negative this maximum can be negative. A bound uniform in the signs makes the difference from the square root of the full minimum vanish in probability.
* [PercPressure](../GaussianComparison/Limit/PercPressure.lean) combines these steps in `bounded_to_value`. The sole free energy input is convergence in probability to a deterministic value at each fixed M and b along the given sequence with n/p → α > 0. Boundedness gives L¹ convergence at fixed M and b. The conclusion gives convergence of the full loss in L¹ and of V₁/n in probability to the square root of its limit. The bounded-potential theorem and its variational formula (OpenAI, 2026) are external. Equality with the one-level value above capacity remains open.

#### Existence and uniqueness

We prove the zero-margin result of Nakajima (Theorem 1) by a different argument. Write t = √q̂ and u = 1/(1−q). A `Saddle` has 0 < q < 1 and t > 0. It satisfies q = E tanh²(tZ) and the derivative in q of the weighted row term equals −t²/2.

* [PercRow](../GaussianComparison/Limit/PercRow.lean) proves `row_convex` for R(u) = E log Φ(√(u−1) Z) on u ≥ 1. Symmetry pairs Φ(x) with Φ(−x). Their product times π is the integral over 0 ≤ y ≤ 1 of exp(−(1+y²)x²/2)/(1+y²). Taking the logarithm gives convexity in x². The continuous slope tends to −1/4 by `slope_limit`.
* [PercSpin](../GaussianComparison/Limit/PercSpin.lean) proves strict convexity of E log(2 cosh(tZ)). Its derivative is t r(t), where r(t) = E sech²(tZ) decreases strictly from 1 to 0 on the positive half-line. The derivative tends to √(2/π). At r(t) = 1−q, `dual_strict` and `entropy_eq` identify the unique dual maximiser and the entropy.
* [PercSaddle](../GaussianComparison/Limit/PercSaddle.lean) proves `Saddle.minimum` by testing a competing u′ at t′ = t u′/u. The tangent bounds for the spin and row terms cancel the change in the quadratic penalty, with strict inequality for u′ ≠ u. This covers q′ = 0 as well. Hence `Saddle.unique` gives both coordinates and `Saddle.value` evaluates the extended-real infimum.
* [PercExist](../GaussianComparison/Limit/PercExist.lean) proves `existsUnique_saddle` for 0 < α < 4/π. Along the spin equation, (t r(t))²/2 + α R′(1/r(t)) starts negative and tends to 1/π − α/4. We use the continuous extension of the slope at u = 1. An interior zero gives the saddle.
* `Saddle.threshold` assumes a saddle with zero entropy and uses `prop_frozenkm` and `cor_frozencap` to prove that both one-level values vanish up to that density and are positive above it. Identifying this zero with the quoted Krauth–Mézard capacity and certifying the numerical values remain outside this proof.
