[← Back to README](../README.md)

<a id="paper-III"></a>
# Paper III — The Limit of Non-Convex Gaussian Min–Max Problems: First Moments, the Spectrum, and Condensation

**Status: in progress (35 of 65 statements proved, 30 stubs remaining).** Every rigorous claim of `paper3.tex` is stated in Lean, in
`FrozenCGMT/Limit/`. `Limit/Setting.lean` (`lem_process`), `Limit/MP.lean` (`lem_mp`, `lem_mpinv`, `lem_rootrep`, `thm_twophase`),
`Limit/Codes.lean` (`prop_fm_finite`, `prop_fm`, `prop_rotinv_finite`, `prop_rotinv`), `Limit/SecMom.lean` (`thm_secmom`, `cor_secmom`, `cor_restricted_finite`, `cor_restricted`, `prop_fixedcode_a`),
`Limit/Cube.lean` (`lem_lifted1`, `prop_cubelift`, `prop_cube1rsb`), `Limit/Perceptron.lean` (`prop_frozenkm`, `lem_frozenred`, `cor_frozencap`, `prop_percval`),
`Limit/Transport.lean` (`lem_interp`, `prop_deriv`, `cor_monotone`, `cor_monotone_compact`, `thm_path`, `def_c_wellposed`,
`cor_bounds`, `thm_char`, `prop_fourpoint`, `prop_inner`), and `Limit/Hier.lean` (`prop_hierend`, `cor_hierend`)
are proved with zero `sorry`s and zero custom axioms; the remaining statements are stubs with proof `sorry` (apart from the
helper `Mcode_pos`). All files build with no errors and are imported by `FrozenCGMT.lean`. `scratch/Axioms.lean` lists every claim.

Statements were transcribed from `paper3.tex` (the paper version, not `notes/paper3_notes.tex`). The Lean names
follow the paper's labels (`thm:hierid` ↦ `thm_hierid`). Where one label holds several statements, the Lean name has
a suffix (`prop_fixedcode_a`, `prop_fixedcode_b`), or there is a finite-`n` and an asymptotic version
(`prop_fm_finite`, `prop_fm`).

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
  abstract model `UΔVᵀ` of `X` (`SVDModel`). Conditional probabilities given `𝔖 = σ(Δ, det U, det V)` are
  conditional expectations with respect to a `comap` σ-algebra.
- *Angular rates* take values in `EReal`, with `−(1/p) log 0 = +∞`.
- *Nested Gibbs measures* (`Transport.lean`, `Hier.lean`) are Paper II's `Fnest`, `wt`, `avgPair` and `avgSame`.
  Gaussian fields with a prescribed covariance are written `gaussCov C`, the law of `U D^{1/2} g`.
- *Ruelle cascades* (`Hier.lean`) are written through their recursive representation. This is the recursion `Trec`
  for the free energy, together with explicit two-replica averages (`cascPair`) over Gaussian paths in the tree.
  That these agree with averages over a Ruelle probability cascade is classical (Panchenko's book, Thm 2.9) and is
  not formalised.
- *Cited results enter as hypotheses.* Panchenko's synchronization theorem is Paper II's `SyncFact`. `thm_sympath`
  and `cor_kbounds` take it as a hypothesis. So does `prop_cone`, in the form `k = 1 ∨ SyncFact`.
- *Operator norms and `λ_min`* are replaced by Loewner bounds, as in Paper II.
- *Departures from the paper* (each is noted in the docstring):
  - `cor:kbounds` asks inner positivity for every net, which is at least as strong as the paper's hypothesis.
  - `cor:hiersign` and `cor:hierad` fix the nets as explicit sequences of points.
  - In `Hier.lean` the infima over `τ²` are taken over `τ² > 0`.
  - `prop:rootcond` states the identities `m = B₀*`, `m_L = A₀*` and the condensation of near-minimal directions on
    `e₁`. Its statements about the pair overlaps of the optimal cascade are not stated.
  - In `Perceptron.lean`, `sinf α = inf_{q ∈ [0,1)} s_α(q)` is valued in `EReal` (rather than `ℝ`), since `s_α(q) → -∞`
    as `q → 1⁻` for `α > 4/π` (where `Real.sInf` would return `0`).
  - `lem:frozenred` bounds `(κ/n)𝒫^sh_1` for every `n` by `G` at the finite ratio `n/p` (`Gfz (n_j/p_j)`), and by
    `G` at `α` only in the `limsup`. The paper's statement and proof were changed to match (2026-12-16).
  - `prop:rotinv` (asymptotic part) assumes `0 < α` (matching Paper III's standing regime `n/p → α > 0`, so `n → ∞`).
    The proof of Step 3 and the uniform-integrability argument in `paper3.tex` were also corrected (2026-12-16): the
    inequality `1 − a/2 ≤ (1 − a)^{1/2}` previously used in Step 3 goes the wrong way and was replaced by convexity of
    `u ↦ u^M` on `[0, ∞)` (`M ≥ 1`), and uniform integrability of `(V₁/n − v_n)_+` is established via the single-candidate
    upper bound `V₁ ≤ Φ₁(XR₁)`.
  - `prop:plantedub` takes `ê`, `f̂` to be the first basis vectors. For deterministic codes this is no loss of
    generality.

<a id="paper-III-outline"></a>
## Outline: what needs to be proven

Each row gives a claim, its Lean name(s), and the claims that the paper's proof uses (extracted from the `\cref`s
inside the proof, main text or `app:proofs`). Outside results (Gordon's inequality, Paper II's `thm:mgordon`, the
Bai–Yin theorem, Hoeffding, Chebyshev, Prokhorov, …) are not listed.

| Claim | Lean | Uses (paper's proof) | Status |
|---|---|---|---|
| **`Limit/Setting.lean`** (sec:setting) | | | |
| `lem:process` (The inner fields form a Gaussian process indexed by R) | `lem_process` | — | **proved** |
| **`Limit/MP.lean`** (sec:remclass, sec:spectral) | | | |
| `lem:mp` (A Marchenko–Pastur identity) | `lem_mp` | — | **proved** |
| `lem:mpinv` (Inverse Stieltjes parametrisation) | `lem_mpinv` | — | **proved** |
| `lem:rootrep` (Root representation of the quenched rate) | `lem_rootrep` | `lem:mpinv` | **proved** |
| `thm:twophase` (Two-phase form of the quenched rate) | `thm_twophase` | `lem:mp`, `lem:rootrep` | **proved** |
| **`Limit/Codes.lean`** (sec:firstmoment) | | | |
| `prop:code` (Random spherical codes) | `prop_code` | `lem:process`, `lem:mp` | stub |
| `prop:fm` (A shared first-moment bound) | `prop_fm_finite`, `prop_fm` | `lem:process` | **proved** |
| `prop:rotinv` (Inner positivity for rotation-invariant landscapes; every k) | `prop_rotinv_finite`, `prop_rotinv` | `lem:process`, `prop:fm` | **proved** |
| `lem:radial` (Quenched radial large deviations) | `lem_radial` | `prop:code`, `lem:mp` | stub |
| `prop:remclass` (First-moment limit for random codes with invariant landscapes) | `prop_remclass` | `lem:process`, `lem:radial`, `prop:rotinv` | stub |
| **`Limit/SecMom.lean`** (sec:secmom) | | | |
| `thm:secmom` (First and second moment with concentration) | `thm_secmom` | — | **proved** |
| `cor:secmom` (Identification under a two-replica condition) | `cor_secmom` | `thm:secmom`, `prop:fm` | **proved** |
| `cor:restricted` (Restricted second moment) | `cor_restricted_finite`, `cor_restricted` | `thm:secmom`, `cor:secmom` | **proved** |
| `prop:fixedcode` (Fixed spherical codes) | `prop_fixedcode_a` (**proved**), `prop_fixedcode_b` (stub) | `cor:secmom` | partial |
| **`Limit/Spectral.lean`** (sec:spectral) | | | |
| `lem:qradial` (Quenched radial large deviations, all regimes) | `lem_qradial` | `lem:radial`, `prop:code`, `lem:mp` | stub |
| `prop:remclassq` (Random codes with invariant landscapes, all regimes) | `prop_remclassq` | `prop:remclass`, `lem:qradial`, `lem:radial` | stub |
| `prop:finiterank` (Finite-rank landscapes) | `prop_finiterank` | `prop:remclassq` | stub |
| `thm:spectral` (Spectral first and second moment) | `thm_spectral` | `thm:secmom` | stub |
| `cor:spectral` (Spectral identification) | `cor_spectral` | `prop:fm`, `thm:secmom` | stub |
| `prop:allcodes` (All spherical codes, every rate) | `prop_allcodes_a`, `prop_allcodes_cube`, `prop_allcodes_b` | `thm:spectral`, `lem:qradial`, `cor:spectral` | stub |
| `lem:pairangle` (Pairs at a fixed angle, given the spectrum) | `lem_pairangle` | — | stub |
| `lem:ranktwo` (Pairs given the spectrum: a lower bound) | `lem_ranktwo` | `lem:qradial`, `lem:pairangle` | stub |
| `thm:spread` (Spread codes, every rate) | `thm_spread`, `thm_spread_random` | `prop:allcodes`, `cor:spectral`, `lem:qradial`, `thm:spectral`, `lem:pairangle` | stub |
| **`Limit/Edge.lean`** (end of sec:spectral) | | | |
| `thm:edgeub` (Upper bound by edge conditioning) | `thm_edgeub` | `lem:mp`, `prop:code`, `prop:fixedcode`, `thm:twophase`, `lem:radial`, `thm:secmom` | stub |
| `prop:plantedub` (Planted model, fixed codes) | `prop_plantedub` | `thm:edgeub`, `prop:fixedcode` | stub |
| **`Limit/Cube.lean`** (sec:cube) | | | |
| `thm:cubelm` (The hypercube: a local-minimum first moment) | `thm_cubelm` | — | stub |
| `lem:lifted1` (One-level lifted Gordon inequality) | `lem_lifted1` | `thm:hierid`, `lem:interp` | **proved** |
| `prop:cubelift` (A lifted lower bound for the hypercube) | `prop_cubelift` | `cor:hiersign`, `lem:lifted1`, `thm:secmom`, `cor:secmom` | **proved** |
| `prop:cube1rsb` (The lifted bound is a 1RSB critical point) | `prop_cube1rsb` | — | **proved** |
| `prop:cubesm` (A restricted second moment for the hypercube) | `prop_cubesm` | `thm:cubelm`, `cor:restricted` | stub |
| **`Limit/Perceptron.lean`** (rem:perceptron ff.) | | | |
| `prop:frozenkm` (Frozen functional and replica-symmetric entropy) | `prop_frozenkm` | — | **proved** |
| `lem:frozenred` (The frozen limit of the perceptron functional) | `lem_frozenred` | — | **proved** |
| `cor:frozencap` (The one-level formula finds the replica-symmetric capacity) | `cor_frozencap` | `prop:frozenkm`, `lem:frozenred` | **proved** |
| `prop:percval` (The one-level value for the perceptron) | `prop_percval` | `lem:frozenred`, `prop:frozenkm`, `cor:frozencap` | **proved** |
| **`Limit/Transport.lean`** (sec:transport) | | | |
| `lem:interp` (Gaussian interpolation along an affine family) | `lem_interp` | — | **proved** |
| `prop:deriv` (Derivatives of the nested free energy) | `prop_deriv` | `lem:interp` | **proved** |
| `cor:monotone` (Monotonicity in A) | `cor_monotone`, `cor_monotone_compact` | `prop:deriv` | **proved** |
| `thm:path` (Path identity) | `thm_path` | `prop:deriv` | **proved** |
| `def:c` (Weighted cross-overlap) | `wta`, `cta`, `def_c_wellposed` | — | **proved** |
| `cor:bounds` (Upper and lower bounds from the speed) | `cor_bounds` | — | **proved** |
| `thm:char` (Characteristic representation; k=1) | `thm_char` | `prop:deriv`, `def:c`, `cor:monotone` | **proved** |
| `prop:fourpoint` (A four-point example) | `prop_fourpoint` | `def:c` | **proved** |
| `prop:inner` (The L-side enrichment carries an inner term) | `prop_inner` | — | **proved** |
| `thm:sympath` (Symmetric path identity; k\ge1) | `thm_sympath` | `thm:path` | stub (modulo `SyncFact`) |
| `cor:kbounds` (Upper bounds for k\ge1) | `cor_kbounds` | `thm:sympath` | stub (modulo `SyncFact`) |
| `prop:cone` (Sign-constrained inner sets) | `prop_cone` | `thm:sympath`, `cor:kbounds` | stub (`k = 1`; `k > 1` modulo `SyncFact`) |
| **`Limit/Hier.lean`** (sec:hier) | | | |
| `thm:hierid` (Hierarchical identity) | `thm_hierid` | `lem:interp` | **proved** (`Limit/HierId.lean`) |
| `cor:hierub` (Conditional glassy upper bound) | `cor_hierub` | `thm:hierid` | **proved** (`Limit/HierId.lean`) |
| `lem:hiercode` (The shared-X functional of the pure code) | `lem_hiercode` | — | stub |
| `thm:hiersupinf` (The sup–inf is the limit) | `thm_hiersupinf` | `lem:rootrep`, `prop:allcodes` | stub |
| `prop:hiercoupled` (The shared-X functional of the coupled code) | `prop_hiercoupled` | `lem:hiercode`, `thm:hiersupinf` | stub |
| `cor:hiersign` (The remainder of the pure code) | `cor_hiersign` | `thm:hierid`, `lem:hiercode`, `prop:allcodes`, `thm:hiersupinf` | stub |
| `prop:hierend` (The integrand at t=1) | `prop_hierend` | `thm:hierid` | **proved** |
| `cor:hierend` (Wrong sign at t=1 for the pure code) | `cor_hierend` | `thm:hiersupinf` | **proved** |
| `prop:hierad` (Adaptive identity) | `prop_hierad` | `thm:hierid` | stub |
| `cor:hierad` (Conditional adaptive upper bound) | `cor_hierad` | — | stub |
| `prop:rootcond` (The root is the condensate) | `prop_rootcond` | `lem:qradial`, `lem:mpinv`, `cor:hierend`, `thm:hiersupinf` | stub |

Count: 57 labelled claims, 65 Lean statements (34 proved, 31 stubs remaining, plus the proved helper `Mcode_pos`).

## Suggested order and existing infrastructure

1. **Deterministic analysis first.** These need no probability: `lem:mp`, `lem:mpinv`, `lem:rootrep`,
   `thm:twophase`, `prop:cube1rsb`, `prop:frozenkm`, `def:c` and `prop:hierend` (algebra over the cascade),
   `cor:hierend` (the identity part), and the closed forms in `thm:hiersupinf` (given `lem:hiercode`). Paper I's
   `Ridge/MPDensity`, `Ridge/Stieltjes` and `Ridge/MPAS` already give the Marchenko–Pastur density and Stieltjes
   transform; they may need a change of normalisation.
2. **Finite-`n` Gaussian identities.** Next come `lem:process`, `prop_fm_finite`, `prop_rotinv_finite`,
   `lem:interp`, `prop:deriv`, `thm:path`, `prop:inner`, `thm:hierid`, `prop:hierad` and `lem:lifted1`. They reuse
   Paper II's derivative of the nested free energy (`Static/Nested`: `collect`, `dw`), its interpolation
   (`Static/Interp`, `Static/RsbGauss`), and Gaussian integration by parts (`Gaussian/IBP`).
3. **Moments.** Then `thm:secmom`, `cor:secmom`, `cor:restricted`, `prop:fixedcode`. These use Gaussian
   concentration and the Paley–Zygmund inequality; Paper II proves Gaussian concentration in `L¹`
   form for the proof of `thm:mgordon` (`Static/MGordon`).
4. **Large deviations.** The radial lemmas `lem:radial` and `lem:qradial`, `prop:code`, `prop:remclass(q)`,
   `thm:cubelm` and `prop:cubesm` (Cramér and tilting arguments), `lem:hiercode`, `lem:frozenred`, `prop:percval`.
5. **Haar measure and the spectrum.** Last come `thm:spectral`, `lem:pairangle`, `lem:ranktwo`, `thm:spread` and
   `thm:edgeub`. These need the bi-orthogonal invariance of `X`, which Mathlib does not have, and the Bai–Yin
   theorem (Paper I proves `‖X‖ ≤ √α + 2` with high probability, `Gaussian/OpNorm`).

### Proof of `thm:hierid` (2026-12-16)

`thm_hierid` and `cor_hierub` are proved in `Limit/HierId.lean`, with no change to the statement.
The proof follows the paper. It reparametrises `t = sin²θ`, so the field is `sin θ u_X + f + Lin(sin θ γ₀ + cos θ γ₁) ξ`, and it differentiates `E T₀` in `θ`.
- `Limit/HierRec.lean`: Lipschitz and differentiability theory of the recursion `Trec`, the tilted averages `Wavg`, the splice bridge (`Wavg_bridge`), Gaussian integration by parts along a path coordinate (`casc_ibp`) and in `X` (`Xlaw_ibp`).
- `Limit/HierAlg.lean`: collecting the integration-by-parts terms into depth-cut kernels (`pointwise_family`), the bridge to `cascTerm` (`integral_Pi_V2`), and summation by parts into `ζ_{j+1} − ζ_j` together with `collect_shell` (`integral_total`).
- `Limit/HierId.lean`:
  - `DX_identity` and `integral_DX` give `d/dθ E T₀ = sin θ cos θ · nλ · hierPair(sin²θ)`;
  - `GT_diff` applies the fundamental theorem of calculus and the change of variables;
  - the endpoints are `GT_pi_div_two` (`F(u_X + f) + z_α`) and `abs_GT_zero_sub` (`|F − V| ≤ log|I_L|/β + log M/λ`, via `Trec_abs_sub_le`).
