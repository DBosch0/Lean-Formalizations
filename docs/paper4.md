[← Back to README](../README.md) · [Paper PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf) · [Scripts](https://github.com/DBosch0/Papers/tree/main/paper4/python) · [Results](https://github.com/DBosch0/Papers/tree/main/paper4/results)

<a id="paper-IV"></a>
# Paper IV — Positional and Semantic Learning in Dot-Product Attention: Gaussian Comparison Bounds for the Empirical Risk

**Scope.** The numbered theorems, lemmas, propositions and corollaries are proved under their stated hypotheses in `GaussianComparison/Attention/`, with no
`sorry` and no custom axiom. `lem_offshell_u` and `thm_lbk` use the proved weighted comparison in `Static/Separated`. `scratch/Axioms.lean` lists every claim.

**Labels.** Part (a) of `thm:limit` follows from `HypConv` or finite-schedule sharpness. The value witness need not be stationary or be at the projected minimiser. Part (b) uses [Projected](../GaussianComparison/Attention/Projected.lean) for the entire compact projected set and `ProjectedUnique` for the single-pair conclusion. Part (c) uses `HypBranch` and `HypConv`. The event covers every global minimiser at once. The jump test for failure of `HypConv` must hold for every pair satisfying the value bound at the specified overlaps and variance. Computations at individual optima cannot establish this premise.

**Scope of the reduction.** `lem_gram` uses sizes alone. The rotation lemmas express uniformity by joint-law invariance under measurable stabilizer rotations. Normalize a residual only on the nonzero or full-rank event. For frames use the inverse formula on the event that the input Gram matrix is invertible.

**What is excluded.** The remarks (`rem:overlaps`, `rem:branches`, `rem:replica`, `rem:ridge`, `rem:linub-gordon`,
`rem:branch-status`, `rem:general-L`, …), the sketched block extensions of the notes, and every numerical claim. The
excluded numbers include `α_c ≈ 1.25`, the transition in `(1.15, 1.3)`, which `cor:uncond` gives only after a numerical
evaluation of its hypotheses, the values of `δ` in `cor:localise`, and the tables. `cor:localise` requires the strict inequality only for nonempty regions. Verifying the numerical inequalities at the sampled α remains outside Lean.

## How the Lean statements are formulated

- *Data.* A data set is `x : Fin n → Matrix (Fin 2) (Fin d) ℝ`, with all entries i.i.d. `N(0, σ²)` (`dataLaw`).
  The fixed parameters `σ, ω, A, λ` form a structure `Params` (`Model.lean`).
- *Teacher and positional direction.* These are deterministic sequences `Q*_j`, `u_j` (`AttnSeq`), with `|u| = 1` and
  `|Q*|²/d → 1`. They are also taken **orthogonal**. The paper reduces to this case in `sec:split`, with an
  `O(d^{-1/2})` change in `m`. That reduction needs `u·Q*/|Q*| = O(d^{-1/2})`, which holds for a random teacher. For a
  fixed teacher, orthogonality is an assumption; `sec:split` now says so.
- *Minima* over `Q ∈ ℝ^d` are infima (`minRisk`). The restricted minimum is over `{Q : (θ'(Q), m(Q)) ∈ C}`
  (`ovSet`). The set `C` is asked to be non-empty, because an infimum over the empty set is `0` in Lean.
- *The Gordon potential* `ePot` is written with `sSup`/`sInf` over `β ≥ 0`, `Λ > 0` and `h ∈ ℝ²`. The Gaussian
  vector `z = (z_{il})` lives on `Fin 2 × Fin 2 → ℝ` (`Potential.lean`).
- *Asymptotics* reuse `Sizes`, `ConvProb`, `ProbTo1` and `LiminfGe` from `Limit/Setting.lean`, with `p` read as
  `d`.
- *Almost surely* (`prop:explicit`). The data for all `j` are random variables on one probability space, with any
  coupling, assuming `Summable (fun j => ((n j : ℝ) ^ 2)⁻¹)` (as holds for `d_j = j` and `n/d → α > 0`, used for
  Borel–Cantelli on the triangular array). `AttnSeq` includes `hα : 0 < α` as in `def:model`.
- *`lem:rotinv`.* Weak convergence in probability of the spectral law is written through moments,
  `N⁻¹ tr Pᵏ → ∫ xᵏ dρ`. The passage from weak convergence on uniformly bounded spectra to these trace moments is proved in [SpectralMoments](../GaussianComparison/Attention/SpectralMoments.lean). Conditional uniformity of
  `ξ/|ξ|` is written as invariance of the joint law of `(v, a, |ξ|, ξ)` under every measurable rotation `R(v)`
  that fixes `v`.
- *The Marchenko–Pastur law with ratio `γ`* (`mpRatio`). It is given by its density plus an atom `(1 − 1/γ)₊` at
  `0`.

- *State evolution* (`prop:ampub`, `prop:amp`). [SEUnique](../GaussianComparison/Attention/SEUnique.lean) proves existence and uniqueness at every finite horizon for both `IsSE` and `IsSEk` with bounded measurable maps, including singular covariances. The law of `(z, P)` is `seLaw`: `z` standard on `ℝ⁴`, and, independently,
  the two coordinates of `(P⁰,…,P^T)` are i.i.d. `N(0, K)` (Mathlib's `multivariateGaussian`). The infinite recursion
  of `prop:amp` is `K : ℕ → ℕ → ℝ` whose restriction to every `{0,…,T}²` satisfies `IsSE`.
- *Output maps.* The optimised set `UampSet` uses all bounded jointly measurable maps. `AdmOut` also asks for a uniform Lipschitz bound in the first argument.
  `softProx_adm` is `lem:softprox` (the smoothed maps are admissible). The Lipschitz condition is not needed:
  `prop_ampub_bdd` and `prop_ampubk_bdd` hold for measurable bounded maps, which is what the paper now states.
- *Proximal maps* (`lem:se-fixed`, `prop:amp`). [ProxSelect](../GaussianComparison/Attention/ProxSelect.lean) constructs the measurable selector required by `lem_se_fixed` in `proxSel_exists`. `Φ(β,Λ,Q)` is `PhiFn`, and stationarity is
  `HasFDerivAt Φ 0`.
- *`lem:offshell-u`.* The outer variable is a pair `(R, u)` in a compact subset of `ℝ^{p×k} × ℝ^m`, with `m ≤ Cn`,
  `|u| ≤ C√n`; `f` is continuous with modulus `ϖ` in `d + |Δu|/√n` (`ModContU`). The statement mirrors Paper II's
  `thm_offshell` (`Static/Separated.lean`), with normalisation by `n` instead of `N` (equivalent, `n/p → α`). [ExactShell](../GaussianComparison/Attention/ExactShell.lean) proves the exact inner-shell consequence as `exact_shell_u`.
- *`lem:se-fixed`.* The GAMP form of the second equation holds when `κτ ≠ 1`. At `κτ = 1`, `τ_r` is infinite. The paper now
  states this condition.
- *`k` columns* (`GenModel`). `L` tokens, `k` trainable and `k*` teacher columns, `s` fixed directions, loss
  `g ∈ [0, G]` satisfying `eq:glip`. `E_j` has orthonormal columns, the teacher is `W* = √d EΘ*` (so
  `H*_l = x_l^⊤EΘ*`). The positional encodings are `p_l = E a_l`, so that the fields carry `a_l^⊤Θ`; an earlier version of
  `def:general` had `√d E a_l`, which was wrong by the factor `√d`. Matrix square roots are `CFC.sqrt`.
- *`thm:lbk`* is stated for every `Ξ ≻ 0`, which is equivalent to the paper's `sup_Ξ` and avoids `sSup` of a possibly
  unbounded set. The inner infimum is bounded below, so `sInf` is the true infimum.
- *`k`-column state evolution* (`IsSEk`). Blocks `K_{t,r} ∈ ℝ^{k×k}`; the rows `l ≤ L` of `(P⁰,…,P^T)` are i.i.d.
  `N(0, bigCov K)` on `ℝ^{(T+1)×k}`. The output maps (`AdmOutK`) are bounded and `C¹` in the first argument with
  bounded Jacobian, written on `Fin L → Fin k → ℝ`, where Mathlib has a norm.
- *`lem:rotinvk`.* Convergence in probability is entrywise. Conditional uniformity of the frame `Ξ(Ξ^⊤Ξ)^{-1/2}` given
  `(V, A, Ξ^⊤Ξ)` is invariance of the joint law of `(V, A, Ξ^⊤Ξ, Ξ)` under every measurable rotation `R(V)` fixing
  the columns of `V`, as in `lem_rotinv`.

<a id="paper-IV-outline"></a>
## Claim by claim

| Claim | Lean | File | Uses (paper's proof) | Status |
|---|---|---|---|---|
| `def:model` (tied rank-one attention) | `Params`, `Sm`, `Tm`, `fields`, `tfields`, `risk`, `AttnSeq` | `Attention/Model.lean` | — | definition |
| `lem:gram` (reduction to the fields, uniformly in `Q`) | `lem_gram` (with `gLoss`, `riskF`) | `Attention/Model.lean` | — | **proved** |
| `def:potential` (the Gordon potential) | `Menv`, `ePot`, `eC`, `eStar` | `Attention/Potential.lean` | — | definition |
| `thm:lb` (lower bound) | `thm_lb` | `Attention/Uncond.lean` | `lem:gram`, `def:potential`; Gordon's inequality | **proved** |
| `prop:explicit` (explicit upper bound) | `prop_explicit` (with `Uexpl`) | `Attention/Upper.lean` | `lem:gram`; Hoeffding + Borel–Cantelli | **proved** |
| `lem:rotinv` (rotation-invariant matrix on an independent vector) | `lem_rotinv` | `Attention/RotInv.lean` | Gaussian swap (no Haar measure) | **proved** |
| `prop:linub` (upper bound from a linear estimator) | `prop_linub` (with `mpRatio`, `kapS`, `kapQ`, `Ulin`) | `Attention/LinUB.lean` | as `prop:linubk` (`AchAttn.lean`); `lem:gram` | **proved** |
| `cor:uncond` (phase statements) | `cor_uncond`, `cor_uncond_abc` (with `Ubar` = inf `U_lin` only, a weaker form) | `Attention/Uncond.lean` | `thm:lb`, `prop:linub` | **proved** |
| `def:softprox` (smoothed proximal map) | `softProx` (with `softF`, `gibbsD`) | `Attention/Amp.lean` | — | definition |
| `prop:ampub` (upper bound from finitely many GAMP steps) | `prop_ampub`, `prop_ampub_bdd` (with `IsSE`, `seLaw`, `AdmOut`, `Uamp`) | `Attention/AmpUB.lean` | `lem:gram`, `prop:ach`, `lem:segram` | **proved** |
| `lem:softprox` (the smoothed maps are bounded and Lipschitz) | `softProx_adm`, `softProxK_adm` | `Attention/Amp.lean`, `Attention/SoftK.lean` | — | **proved** |
| `lem:explore`, `prop:ach`, `lem:segram` (exploration, achievable laws, state evolution as Gram–Schmidt) | see "Proof routes" | `Attention/Explore.lean`, `ExploreLim.lean`, `Achieve.lean`, `AchGen.lean`, `SEGram.lean`, `SELaw.lean` | — | **proved** |
| `lem:se-fixed` (SE fixed points = stationary points of `e`) | `lem_se_fixed` (with `PhiFn`, `ProxSel`, `sHard`) | `Attention/SEFixed.lean` | Danskin; dominated convergence | **proved** |
| `prop:amp` (achievability) | `prop_amp` (with `TwoTimeConv`, `sSched`, `Kfin`) | `Attention/SEFixed.lean` | `prop:ampub`, `lem:se-fixed` | **proved** |
| `hyp:branch` (the infimum lies on a branch) | `HypBranch` (with `ePos`, `eSem`) | `Attention/Limit.lean` | — | hypothesis (numerical) |
| `hyp:conv` (two-time convergence with a value bound) | `HypConv` | `Attention/Limit.lean` | — | hypothesis (see the quantified criterion in `cor:noconv`) |
| `lem:jump` (the proximal map jumps) | `lem_jump_a`, `lem_jump_b`, `lem_jump_c`, `lem_jump_d` (with `aMax`, `minSet`, `dot2`, `perp2`) | `Attention/Jump.lean` | Rademacher's theorem; concave envelopes; explicit inverse off the diagonal; compactness localisation | **proved** (all four parts, assuming `ω < 1` for (a)–(c)) |
| `prop:noconv` (no two-time convergence, any schedule; (b) stationary constant step) | `prop_noconv_a`, `prop_noconv_b` (with `vRes`) | `Attention/Jump.lean` | `lem:jump`; Gaussian conditioning; residual variance `v_t` | **proved** (both parts) |
| `cor:noconv` (`hyp:conv` fails) | `cor_noconv` | `Attention/Jump.lean` | `prop:noconv`(a) | **proved** |
| `thm:limit` (a) | `thm_limit_a`, `limit_of_finite_amp` | `Attention/LimitThm.lean` | `thm:lb`, `prop:amp`, `lem:se-fixed` | **proved** (either value hypothesis) |
| `thm:limit` (a)–(c) | `thm_limit` | `Attention/LimitThm.lean` | `thm:lb`, `prop:amp`, `lem:se-fixed`, `hyp:branch` | **proved** (conditional on `HypConv`, `HypBranch`) |
| `thm:limit` (c), both overlap coordinates for every minimiser | `strict_branch`, `thm_limit_c` | [BranchLimit](../GaussianComparison/Attention/BranchLimit.lean) | `HypBranch` gives the nonzero coordinate under strict ordering. `HypConv` supplies the empirical upper bound. | **proved** |
| Attainment of empirical infima | `minRisk_attained`, `minRiskK_attained` | [RiskAttainment](../GaussianComparison/Attention/RiskAttainment.lean) | Positive sample size, nonempty closed feasible set, positive ridge | **proved** |
| `lem:rotinv`, `lem:rotinvk`, spectral input | `trace_moments_of_weak` | [SpectralMoments](../GaussianComparison/Attention/SpectralMoments.lean) | Weak convergence in probability and uniformly bounded eigenvalues | **proved** |
| `cor:uncond` with the paper's `Ū = min(inf U_lin, inf U_amp)` | `cor_uncond_full` (with `UampSet`, `UbarFull`) | `Attention/Uncond.lean` | `thm:lb`, `prop:linub`, `prop:ampub` | **proved** |
| `cor:localise` (localisation without `hyp:branch`) | `cor_localise_pos`, `cor_localise_sem` | `Attention/Uncond.lean` | `cor_uncond_full` on three closed sets | **proved** (the inequalities `e_C > Ū` are hypotheses) |
| `def:general` (attention layers with `k` columns) | `GenModel`, `fieldsK`, `tfieldsK`, `riskK`, `ThOvK`, `GenSeq` | `Attention/General.lean` | — | definition |
| `def:potentialk` (matrix Gordon potential) | `MenvK`, `ePotK`, `eKC` | `Attention/General.lean` | — | definition |
| `lem:offshell-u` (outer variables that do not meet `X`) | `lem_offshell_u` (with `ModContU`, `EV1u`, `EVauxu`) | `Attention/OffShellU.lean` | Paper II `thm:offshell` with a weight on the outer distance (`thm_offshell_aniso`) | **proved** |
| `thm:lbk` (lower bound for `k` columns) | `thm_lbk` | `Attention/LowerBoundK.lean` | `lem:offshell-u` | **proved** |
| `lem:rotinvk` (rotation-invariant matrices on independent frames) | `lem_rotinvk` | `Attention/RotInv.lean` | as `lem:rotinv` | **proved** |
| `prop:linubk` (ridge upper bound, `k` columns) | `prop_linubk` (with `SigDelta`, `AdmDeltaK`, `UlinK`) | `Attention/LinUB.lean` | `prop:ach`, `lem:segram`; Marchenko–Pastur closed forms (`MPRatio.lean`) | **proved** |
| `def:softproxk` | `softProxK` (with `gibbsDK`) | `Attention/General.lean` | — | definition |
| `prop:ampubk` (GAMP upper bound, `k` columns) | `prop_ampubk`, `prop_ampubk_bdd` (with `IsSEk`, `seLawK`, `bigCov`, `AdmOutK`, `UampK`) | `Attention/AmpK.lean` | `prop:ach`, `lem:segram` | **proved** |

The strict phase comparison concerns the limiting overlaps. The hypotheses on the branch and on convergence are separate from the numerical evidence.

## Proof routes

`paper4.tex` was updated where the formalised proof differs from the earlier text.

- *`thm:lb`* (`GordonLag`, `LowerBound`, `Uncond`). Gordon's inequality in probability, then finitely many multipliers `β > 0`
  (compact cover) and a finite grid of `Λ`. The bound holds with probability tending to one. No concentration of the
  restricted minimum is used, and the expectation follows since the risk is non-negative.
- *`prop:ampub`, `prop:ampubk`* (`Explore`, `ExploreLim`, `SEGram`, `SELaw`, `Achieve`, `AchAttn`, `AchGen`, `AmpUB`, `AmpK`).
  No state-evolution theorem is cited. The Gaussian matrix is explored along Gram–Schmidt directions of the predicted fields
  (`lem:explore`). This realises the law of the state evolution at a fixed number of steps, for bounded measurable output
  maps and singular covariances. There is no Onsager term and no added noise.
- *`prop:linub`, `prop:linubk`* (`LinUB`, `MPRatio`). The linear recursion `s(P; z) = Δ(z) + bP` with `b = −𝗆₁`, fed into the same
  exploration argument, and the closed forms of `κ_Q`, `κ_s`. The paper keeps its ridge-regression proof and adds this
  one. `lem:rotinv` and `lem:rotinvk` are proved separately.
- *`prop:amp`* (`SEFixed`). `prop_ampub_bdd` applies to the unsmoothed proximal map, which is bounded. No smoothing step.
- *`lem:offshell-u`* (`EmbedU`, `OffShellU`). The variable `u` is stored in extra rows of `R`, scaled by a small `ζ`. The constant
  of Paper II's theorem is uniform in a weight `A ≥ 1` on the outer distance (`Static.thm_offshell_aniso`), so `ζ → 0`.
- *`thm:lbk`* (`KAux`, `KEvents`, `KLinAlg`, `KPoint`, `KPrim`, `KShell`, `KLocal`, `KLocalThm`, `LowerBoundK`). A local lower bound near each
  `(Θ₀, Q₀)`, then a finite cover. Extra Gaussian columns keep the outer Gram matrix positive definite, and the auxiliary
  problem is bounded pathwise with finitely many `Λ`.

<a id="paper-IV-future"></a>
## Weighted off-shell comparison

`thm_offshell_aniso` has a constant independent of the weight A ≥ 1. The proof fixes A before sending the dimensions to infinity. This is sufficient for the extra-variable embedding in `lem_offshell_u`, then `shell_uniform`, `local_lb`, `lbk_prob` and `thm_lbk`. Both `thm_lb` and `thm_lbk` assume a nonempty closed overlap region. Numerical classifications do not prove a unique transition.
