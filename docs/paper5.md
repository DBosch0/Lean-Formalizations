[← Back to README](../README.md)

<a id="paper-V"></a>
# Paper V — Upper Bounds for Non-Convex Gaussian Min–Max Problems: Shared Cascades, Cavity, and the Hypercube

**Status: in progress, 9 of 72 theorems proved.** Every theorem, proposition, lemma and corollary of `paper5.tex` is stated in
Lean, in `FrozenCGMT/Cascade/`. All of `Setting.lean` is proved (`lem:exchange`, `eq:split`, `lem:cascade` (iii)–(iv) and the
finiteness of the recursion). In `Interp.lean`, `lem:sumrule` (a), (b) and `lem:onesided` are proved.
**The other 63 theorems are stubs** whose proof is `sorry`, and `scratch/Axioms.lean` shows
`sorryAx` for each. That the statements say what the paper says has been checked by reading only. The definitions are complete
(no `sorry` in a definition).

**What the proved part means.** `lem_cascade_iii`, `lem_cascade_iv`, `lem_sumrule_*` and `lem_onesided` are about Gibbs averages in the *recursive* form (see
below). That these agree with averages over a genuine Ruelle cascade is `ruelle_log`, `lem_cascade_i` and `lem_cascade_ii`,
which are not proved yet.

**Hypotheses of the paper.** `hyp:Cjoint` and `hyp:Ctype_k` are assumptions in the paper, not claims. In Lean they are the
definitions `HypCjoint` and `HypCtype`.

**Cited results taken as hypotheses.** These are definitions of type `Prop`, passed as arguments to the theorems that use
them. They are not axioms.

| Lean | File | What it is | Assumed by |
|---|---|---|---|
| `SyncPos` | `Ruelle.lean` | `fact:sync`: Talagrand's positivity principle (`PosFact`) and Panchenko's synchronization (Paper II's `SyncFact`) | everything marked "sync" below |
| `CubeConvFact` | `HighT.lean` | convexity of the hypercube functional `ψ` (Chen–Issa–Mourrat, Props. 2.2, 2.4; Ho, Thm 1.8) | `thm_highT_a`, `thm_cubelimit` |
| `BMConvFact` | `Product.lean` | convexity of `g_m` for `{±1}` at every mean (Boursier–Mourrat, Prop. 6.10) | `lem_twopoint_k_cvx`, `cor_matrix_compact_two` |
| `AmpSEFact` | `CubeLim.lean` | state evolution of AMP with memory and Lipschitz separable nonlinearities | `lem_ampse`, `prop_ampcube` |

`AmpSEFact` is stated for an arbitrary joint law of the matrices of different sizes, with strictly increasing `p`. Before it is
used, compare this with the exact form in the cited papers.

**What is excluded.** The remarks (`rem:P3`, `rem:Cjoint`, `rem:mixed`, `rem:fields`, `rem:ampcont`), the numerical claims and
tables (`tab:typecvx`, `tab:amp`, the cascade values at `r = 1, 2, 3`), and the open problems. The sentences after
`thm:lowerall_k` on finite outer sets, and after `thm:highT` on zero temperature, are not stated separately.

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
  `repE`. `ruelle_log`, `lem_cascade_i` and `lem_cascade_ii` say that the two forms agree. In the paper this is
  cited (Panchenko's book, Ch. 2); here it is a stub to prove, and the contact-point and cavity parts depend on it.
- *Tuples and paths.* A tuple `(a_0,…,a_r)` is a function `ℕ → KM k` of which only `l ≤ r` matters. The set `𝒬` is `QP k`,
  functions on `ℝ` of which only `[0,1)` matters. Functionals on `𝒬` are limits along the samples `q(lδ)`
  (`psiF`, `TinQ`); `lem_functionals_a_psi` and `lem_functionals_a_in` say that these limits exist and extend the values on
  step paths.
- *Constants.* "`C` depends only on …" is written by the order of the quantifiers. In `NoSync.lean` the dependence on
  `α` is through a bound `ab` on `n/p` and `p/n`, and the statements hold at every `n, p`.
- *Second derivatives.* `D²Φ ⪯ K` is "`(K/2)|Y|² − Φ` is convex" (`HessLe`), and the conclusion `∇²U ⪰ δΣ∇²F̂_l` of `lem:logconc`
  is "`U − δΣF̂_l` is convex".
- *GG defects.* The paper enumerates the test functions and takes the first `M`. In Lean `lem_finsync` provides a finite set of
  explicit indices `DIdx`.
- *Gaussian perturbation fields* (contact points and cavity) are built explicitly from marks: a Gaussian tensor at each vertex,
  contracted with a tensor power of a feature vector (`Yk`, `CavB.Ym`).
- *Cavity constants.* `C_*` must not depend on the depth `r` or on the list of kernels. In Lean it is chosen from the data
  `CavB` before `r` and `T`.
- *Limits in `λ`.* "`lim_n = lim_{λ→∞} …`" is written as the existence of a real `L` that is both limits.

<a id="paper-V-outline"></a>
## Claim by claim

Files are in `FrozenCGMT/Cascade/`. "Uses" lists the inputs of the paper's proof within Paper V. "Sync" means that the statement
takes `SyncPos` as a hypothesis. Entries marked **proved** have a complete proof; every other entry is stated only.

### Setting and interpolation (`sec:setting`, `sec:interp`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `lem:exchange` | `lem_exchange`, `lem_exchange_lim` (**proved**) | `Setting` | — | — |
| `eq:ruelle` | `ruelle_log` | `Ruelle` | cited in the paper | — |
| `eq:split` | `eq_split` (**proved**) | `Setting` | — | — |
| `lem:cascade` | `lem_cascade_i`, `lem_cascade_ii` | `Ruelle` | cited in part | — |
| | `lem_cascade_iii`, `lem_cascade_iv` (**proved**) | `Setting` | `lem:cascade`(ii) | — |
| (auxiliary) | `state_recFin` (**proved**) | `Setting` | — | — |
| `lem:sumrule` | `lem_sumrule_a`, `lem_sumrule_b` (**proved**; at every `t`: `Sys.Good.F_cost`) | `Interp`, `PathInt` | `lem:cascade` | — |
| `lem:onesided` | `lem_onesided` (**proved**) | `Interp` | `lem:cascade` | — |
| `lem:skew_vanish`, `eq:thetap` | `lem_skew_vanish`, `lem_skew_vanish_theta` | `Interp` | `lem:cascade` | — |

### Matrix comparison without synchronization (`sec:nosync`, `app:shells`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `lem:compact_shells` | `lem_compact_shells_a`, `lem_compact_shells_b` | `NoSync` | — | — |
| `thm:sympath_nosync` | `thm_sympath_nosync` | `NoSync` | `lem:sumrule`, `lem:skew_vanish`, `lem:compact_shells` | — |
| `cor:gordon_nosync` | `cor_gordon_nosync` | `NoSync` | `thm:sympath_nosync` | — |
| `cor:kbounds_nosync` | `cor_kbounds_nosync`, `cor_kbounds_nosync_hull` | `NoSync` | `thm:sympath_nosync` | — |

Once proved, these three should allow removing `SyncFact` from the Gram-shell statements `thm_mgordon` (Paper II) and `thm_sympath`,
`cor_kbounds`, `prop_cone` (Paper III).

### High temperature (`sec:highT`, `app:conc`, `app:stiefel`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `hyp:Cjoint` | `HypCjoint` (definition) | `HighT` | — | — |
| `thm:upper_brouwer` | `thm_upper_brouwer_a`, `thm_upper_brouwer_b`, `thm_upper_brouwer_c` | `HighT` | `lem:sumrule`, `lem:onesided`, `lem:skew_vanish`; Brouwer for (c) | `HypCjoint` for (c) |
| `lem:logconc` | `lem_logconc` | `HighT` | — | — |
| `thm:conc_k` | `thm_conc_k` | `HighT` | `lem:logconc`, `lem:skew_vanish`; Brascamp–Lieb (cited) | — |
| `eq:cubeTout` | `eq_cubeTout` | `HighT` | — | — |
| `prop:stiefel_cvx` | `prop_stiefel_cvx_a`, `prop_stiefel_cvx_b` | `HighT` | `lem:logZ` for (a) | — |
| `thm:highT` | `thm_highT_a` (hypercube) | `HighT` | `thm:upper_brouwer`, `thm:conc_k` | `CubeConvFact` |
| | `thm_highT_b` (Stiefel) | `HighT` | the same, `prop:stiefel_cvx` | — |
| `lem:typemod` | `lem_typemod` | `HighT` | — | — |
| `thm:matrix_hj_slice` | `thm_matrix_hj_slice_a`, `thm_matrix_hj_slice_b` | `HighT` | `thm:conc_k`, `thm:upper_brouwer`, `lem:typemod`; Peano, Fekete | — |

### Lower bound at every temperature (`sec:lower`, `app:contact`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `fact:sync` | `PosFact`, `SyncPos` (definitions) | `Ruelle` | cited | — |
| `lem:finsync` | `lem_finsync` | `Lower` | `fact:sync` | sync |
| `lem:ggibp` | `lem_ggibp` | `Lower` | — | — |
| `lem:logZ` | `lem_logZ` | `Ruelle` | invariance of Poisson processes (cited) | — |
| (auxiliary) | `Pn_zero` | `Lower` | — | — |
| `lem:contactgg` | `lem_contactgg` | `Lower` | `lem:ggibp`, `lem:logZ` | — |
| `thm:lowerall_k` | `thm_lowerall_k` | `Lower` | `lem:contactgg`, `lem:finsync`, `lem:skew_vanish`, `lem:onesided`, `lem:sumrule` | sync |

### Product sets at every temperature (`sec:product`, `app:cavity`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `lem:functionals` | `lem_functionals_a_psi`, `lem_functionals_a_in`, `lem_functionals_b`, `lem_functionals_c` | `Types` | `lem:cascade` | — |
| `lem:gtype` | `lem_gtype_a`, `lem_gtype_b`, `lem_gtype_c` | `Types` | `lem:functionals` | — |
| `lem:usc` | `lem_usc` | `Types` | `lem:functionals`, `lem:gtype` | — |
| `lem:huber` | `lem_huber` | `Cavity` | — | — |
| `lem:cavconc` | `lem_cavconc` | `Cavity` | `lem:logZ`, `lem:ggibp` | — |
| `lem:cavoverlap` | `lem_cavoverlap` | `Cavity` | `lem:cavconc`, `lem:finsync`, `lem:skew_vanish` | sync |
| `lem:cavinc` | `lem_cavinc` | `Cavity` | — | — |
| `lem:cavfun` | `lem_cavfun` | `Cavity` | `lem:cavinc` | — |
| `lem:cavcons` | `lem_cavcons` | `Cavity` | `lem:cavinc`, `lem:cavfun` | — |
| `thm:matrix_typeall` | `thm_matrix_typeall_a` | `Product` | `thm:lowerall_k`, `lem:functionals`, `lem:huber` | sync |
| | `thm_matrix_typeall_b` | `Product` | the cavity lemmas, `lem:gtype`, `lem:typemod` | sync |
| | `thm_matrix_typeall_c` | `Product` | (a), (b), `lem:usc`, `lem:huber` | sync, `Hyperplane` |
| `cor:statbound` | `cor_statbound` | `Product` | `thm:matrix_typeall`(b) | sync |
| `hyp:Ctype_k` | `HypCtype` (definition) | `Product` | — | — |
| `lem:twopoint_k` | `lem_twopoint_k` (formula) | `Product` | `lem:functionals` | — |
| | `lem_twopoint_k_cvx` (`hyp:Ctype_k` holds) | `Product` | the formula | `BMConvFact` |
| `cor:matrix_compact` | `cor_matrix_compact_ab` | `Product` | `thm:matrix_typeall`, `lem:usc`, `lem:exchange` | sync, `HypCtype` |
| | `cor_matrix_compact_two` | `Product` | (a), `lem:twopoint_k` | sync, `BMConvFact` |
| | `cor_matrix_compact_c_ub` | `Product` | `cor:statbound` | sync |
| | `cor_matrix_compact_c_lim` | `Product` | (a) | sync, `HypCtype` for the nets |
| `lem:nuc_red` | `lem_nuc_red_a`, `lem_nuc_red_b` | `Product` | — | — |
| `lem:tinquad_k`, `eq:tinquad` | `lem_tinquad_k`, `lem_tinquad_scalar` | `Product` | `lem:functionals` | — |
| `cor:matrix_gramshell` | `cor_matrix_gramshell_ub` | `Product` | `lem:nuc_red`, `cor:statbound` | sync |
| | `cor_matrix_gramshell_lim` | `Product` | `lem:nuc_red`, `cor:matrix_compact`(a) | sync, `HypCtype` |

### The hypercube (`sec:cube`, `app:amp`)

| Claim | Lean | File | Uses (paper's proof) | Hypotheses |
|---|---|---|---|---|
| `thm:cubelimit` | `thm_cubelimit` | `CubeLim` | `cor:matrix_compact`(a), `lem:tinquad_k`, `lem:gtype` | sync, `CubeConvFact` |
| `lem:ampse` | `lem_ampse` | `CubeLim` | state evolution (cited) | `AmpSEFact` |
| `prop:ampcube` | `prop_ampcube` | `CubeLim` | `lem:ampse` | `AmpSEFact` |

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
- `PathInt.lean`. Continuity in the state, the mean value theorem on segments (`Sys.Good.mvt`), the regularisation
  `a + ε(l+1)I`, and integration along Lipschitz paths (`Sys.Good.integral_path`). This gives `lem_sumrule_a` and `lem_sumrule_b`.

## What formalising changed in the paper

`lem:sumrule` (2026-12-23). The paper now has the proof used in Lean. It integrates by parts along the recursion `eq:ruelle`.
The earlier proof truncated the tree and approximated `π` by finitely supported measures; neither step is needed. Part (b)
is now stated at every `t ∈ [0,1]`, not only for `t = 0`, `a = b = 0` and for `t = 1`.

## Plan for `lem_skew_vanish`

This is the next step. It has not been started in Lean.

- *No second derivatives are needed.* Define `H_l = Ẽ[ssᵀ|𝒢_l] − δΣ_{i>l} Ẽ[M_iM_iᵀ|𝒢_l] − ζ_{l+1}M_lM_lᵀ`, with `s = vec S(R)` and
  `M_i = Ẽ[s|𝒢_i]`. By `ibp_dcond`, `Cov(z, M_l | 𝒢_{l−1}) = T H_{l−1}` and `Cov(z | 𝒢_{l−1}) = I + ζ_l T H_{l−1} T`, where
  `T² = Σ_l − Σ_{l−1}`. Jensen gives `ζ_{l+1}C_l ⪯ H_l` directly, and the trace estimate is one Cauchy–Schwarz inequality.
- *The stub may be too general for the present tools.* It allows arbitrary measurable marks with a finite recursion. The
  tools need an exponent that is Lipschitz in marks with exponential moments. The state `(t,a,b)` satisfies this. If the
  statement is restricted, say so here. The restriction is needed only given the root mark, because the estimate holds
  conditionally on `𝒢_0`.

## Suggested order of work

1. **Without synchronization.** `Setting.lean`, `lem_sumrule_*` and `lem_onesided` are done. Next: `lem_skew_vanish`, then
   `thm_sympath_nosync` and `cor_gordon_nosync`. This part uses only the recursive form of the cascade, does not need `SyncPos`, and is what
   Papers II and III would use.
2. **Independent pieces**, provable in any order: `lem_typemod`, `lem_nuc_red_a`, `lem_tinquad_k`,
   `lem_twopoint_k`, `prop_stiefel_cvx_b`, `lem_logconc`, `lem_ampse`.
3. **The agreement of the two forms of the cascade** (`ruelle_log`, `lem_cascade_i`, `lem_cascade_ii`, `lem_logZ`). It needs
   Poisson processes, and everything in `Lower.lean` and `Cavity.lean` depends on it.
4. **The cavity argument** (`Cavity.lean`). The paper asks for an independent check of this proof, so formalising it is
   the most useful as verification, and probably the hardest.
