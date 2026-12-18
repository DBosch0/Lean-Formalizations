[← Back to README](../README.md)

<a id="paper-IV"></a>
# Paper IV — Positional and Semantic Learning in Dot-Product Attention: Gaussian Comparison Bounds for the Empirical Risk

**Status: stubbed (14 December 2026; extended 15 and 16 December 2026).** Every rigorous claim of `paper4.tex` is stated in
Lean, in `FrozenCGMT/Attention/`, with proof `sorry`. None is proved yet. The files build with no errors and are
imported by `FrozenCGMT.lean`. `scratch/Axioms.lean` lists every stub (section "Paper III and Paper IV STUBS"), and
each reports `sorryAx`.

**Labels.** `hyp:branch` and `hyp:conv` are hypotheses of the paper. `hyp:branch` is checked numerically there; `hyp:conv` fails
whenever `Λ⋆ < σ² a_max` (`cor:noconv`, via `prop:noconv`(a), any schedule), which covers every computed `α`. In Lean they are the
definitions `HypBranch` and `HypConv`, not theorems. `prop:amp` is now proved in the paper (`app:amp`), and its stub
`prop_amp` states it in full: the unsmoothed state-evolution recursion, two-time convergence (`TwoTimeConv`), and the
conclusion. `thm:limit` (a) assumes `HypConv` (`thm_limit_a`); (b), (c) assume `HypConv` and `HypBranch` at the same
point (`thm_limit`). `thm:lbk` and `lem:offshell-u` rest, as in the paper, on Panchenko's synchronization theorem,
taken as the hypothesis `SyncFact` of Paper II's formalisation. `prop:ampubk` cites the matrix state evolution of
Gerbelot–Berthier (Lemma 2 of arXiv:2109.11905v1); formalising it is part of the proof of the stub.

**What is excluded.** The remarks (`rem:overlaps`, `rem:branches`, `rem:replica`, `rem:ridge`, `rem:linub-gordon`,
`rem:branch-status`, `rem:general-L`, …), the sketched block extensions of the notes, and every numerical claim. The
excluded numbers include `α_c ≈ 1.25`, the transition in `(1.15, 1.3)`, which `cor:uncond` gives only after a numerical
evaluation of its hypotheses, the values of `δ` in `cor:localise`, and the tables. `cor:localise` is stated with its three
inequalities `e_C > Ū` as hypotheses; that they hold at the computed `α` is numerical.

## How the Lean statements are formulated

- *Data.* A data set is `x : Fin n → Matrix (Fin 2) (Fin d) ℝ`, with all entries i.i.d. `N(0, σ²)` (`dataLaw`).
  The fixed parameters `σ, ω, A, λ` form a structure `Params` (`Model.lean`).
- *Teacher and positional direction.* These are deterministic sequences `Q*_j`, `u_j` (`AttnSeq`), with `|u| = 1` and
  `|Q*|²/d → 1`. They are also taken **orthogonal**. The paper reduces to this case in `sec:split`, with an
  `O(d^{-1/2})` change in `m`. That reduction needs `u·Q*/|Q*| = O(d^{-1/2})`, which holds for a random teacher. For a
  fixed teacher, orthogonality is an assumption of the Lean statements.
- *Minima* over `Q ∈ ℝ^d` are infima (`minRisk`). The restricted minimum is over `{Q : (θ'(Q), m(Q)) ∈ C}`
  (`ovSet`). The set `C` is asked to be non-empty, because an infimum over the empty set is `0` in Lean.
- *The Gordon potential* `ePot` is written with `sSup`/`sInf` over `β ≥ 0`, `Λ > 0` and `h ∈ ℝ²`. The Gaussian
  vector `z = (z_{il})` lives on `Fin 2 × Fin 2 → ℝ` (`Potential.lean`).
- *Asymptotics* reuse `Sizes`, `ConvProb`, `ProbTo1` and `LiminfGe` from `Limit/Setting.lean`, with `p` read as
  `d`.
- *Almost surely* (`prop:explicit`). The data for all `j` are random variables on one probability space, with any
  coupling.
- *`lem:rotinv`.* Weak convergence in probability of the spectral law is written through moments,
  `N⁻¹ tr Pᵏ → ∫ xᵏ dρ`. For bounded `P` and compactly supported `ρ` this is equivalent. Conditional uniformity of
  `ξ/|ξ|` is written as invariance of the joint law of `(v, a, |ξ|, ξ)` under every measurable rotation `R(v)`
  that fixes `v`.
- *The Marchenko–Pastur law with ratio `γ`* (`mpRatio`). It is given by its density plus an atom `(1 − 1/γ)₊` at
  `0`.

- *State evolution* (`prop:ampub`, `prop:amp`). The array `K` is any matrix satisfying the recursion (`IsSE`); by
  induction on `t` there is exactly one. The law of `(z, P)` is `seLaw`: `z` standard on `ℝ⁴`, and, independently,
  the two coordinates of `(P⁰,…,P^T)` are i.i.d. `N(0, K)` (Mathlib's `multivariateGaussian`). The infinite recursion
  of `prop:amp` is `K : ℕ → ℕ → ℝ` whose restriction to every `{0,…,T}²` satisfies `IsSE`.
- *Output maps* (`AdmOut`): jointly measurable, bounded, Lipschitz in the first argument uniformly in the second.
  `softProx_adm` records Step 1 of `app:ampub` (the smoothed maps are admissible).
- *Proximal maps* (`lem:se-fixed`, `prop:amp`). A measurable selection `hhat` of minimisers (`ProxSel`) is a
  hypothesis; one exists since `g` is continuous and bounded. `Φ(β,Λ,Q)` is `PhiFn`, and stationarity is
  `HasFDerivAt Φ 0`.
- *`lem:offshell-u`.* The outer variable is a pair `(R, u)` in a compact subset of `ℝ^{p×k} × ℝ^m`, with `m ≤ Cn`,
  `|u| ≤ C√n`; `f` is continuous with modulus `ϖ` in `d + |Δu|/√n` (`ModContU`). The statement mirrors Paper II's
  `thm_offshell` (`Static/OffShell.lean`), with normalisation by `n` instead of `N` (equivalent, `n/p → α`). The
  paper's "in particular" for exact inner shells is not stated separately.
- *`k` columns* (`GenModel`). `L` tokens, `k` trainable and `k*` teacher columns, `s` fixed directions, loss
  `g ∈ [0, G]` satisfying `eq:glip`. `E_j` has orthonormal columns, the teacher is `W* = √d EΘ*` (so
  `H*_l = x_l^⊤EΘ*`), and `p_l = √d E a_l`. Matrix square roots are `CFC.sqrt`.
- *`thm:lbk`* is stated for every `Ξ ≻ 0`, which is equivalent to the paper's `sup_Ξ` and avoids `sSup` of a possibly
  unbounded set. The inner infimum is bounded below, so `sInf` is the true infimum.
- *`k`-column state evolution* (`IsSEk`). Blocks `K_{t,r} ∈ ℝ^{k×k}`; the rows `l ≤ L` of `(P⁰,…,P^T)` are i.i.d.
  `N(0, bigCov K)` on `ℝ^{(T+1)×k}`. The output maps (`AdmOutK`) are bounded and `C¹` in the first argument with
  bounded Jacobian, written on `Fin L → Fin k → ℝ`, where Mathlib has a norm.
- *`lem:rotinvk`.* Convergence in probability is entrywise. Conditional uniformity of the frame `Ξ(Ξ^⊤Ξ)^{-1/2}` given
  `(V, A, Ξ^⊤Ξ)` is invariance of the joint law of `(V, A, Ξ^⊤Ξ, Ξ)` under every measurable rotation `R(V)` fixing
  the columns of `V`, as in `lem_rotinv`.

<a id="paper-IV-outline"></a>
## Outline: what needs to be proven

| Claim | Lean | File | Uses (paper's proof) | Status |
|---|---|---|---|---|
| `def:model` (tied rank-one attention) | `Params`, `Sm`, `Tm`, `fields`, `tfields`, `risk`, `AttnSeq` | `Attention/Model.lean` | — | definition |
| `lem:gram` (reduction to the fields, uniformly in `Q`) | `lem_gram` (with `gLoss`, `riskF`) | `Attention/Model.lean` | — | stub |
| `def:potential` (the Gordon potential) | `Menv`, `ePot`, `eC`, `eStar` | `Attention/Potential.lean` | — | definition |
| `thm:lb` (lower bound) | `thm_lb` | `Attention/Potential.lean` | `lem:gram`, `def:potential`; Gordon's inequality | stub |
| `prop:explicit` (explicit upper bound) | `prop_explicit` (with `Uexpl`) | `Attention/Upper.lean` | `lem:gram`; strong law | stub |
| `lem:rotinv` (rotation-invariant matrix on an independent vector) | `lem_rotinv` | `Attention/Upper.lean` | — | stub |
| `prop:linub` (upper bound from a linear estimator) | `prop_linub` (with `mpRatio`, `kapS`, `kapQ`, `Ulin`) | `Attention/Upper.lean` | `lem:gram`, `prop:explicit`, `lem:rotinv` | stub |
| `cor:uncond` (phase statements) | `cor_uncond`, `cor_uncond_abc` (with `Ubar` = inf `U_lin` only, a weaker form) | `Attention/Upper.lean` | `thm:lb`, `prop:linub`; concentration (`app:lb`, Step 6) | stub |
| `def:softprox` (smoothed proximal map) | `softProx` (with `softF`, `gibbsD`) | `Attention/Amp.lean` | — | definition |
| `prop:ampub` (upper bound from finitely many GAMP steps) | `prop_ampub` (with `IsSE`, `seLaw`, `AdmOut`, `Uamp`), `softProx_adm` | `Attention/Amp.lean` | `lem:gram`, `prop:explicit`; GAMP state evolution (cited: Bayati–Montanari, Gerbelot–Berthier) | stub |
| `lem:se-fixed` (SE fixed points = stationary points of `e`) | `lem_se_fixed` (with `PhiFn`, `ProxSel`, `sHard`) | `Attention/Amp.lean` | Danskin; dominated convergence | stub |
| `prop:amp` (achievability) | `prop_amp` (with `TwoTimeConv`, `sSched`, `Kfin`) | `Attention/Amp.lean` | `prop:ampub`, `lem:se-fixed`; Laplace principle | stub |
| `hyp:branch` (the infimum lies on a branch) | `HypBranch` (with `ePos`, `eSem`) | `Attention/Limit.lean` | — | hypothesis (numerical) |
| `hyp:conv` (two-time convergence at the minimiser) | `HypConv` | `Attention/Limit.lean` | — | hypothesis (fails when `Λ⋆ < σ² a_max` by `cor:noconv`) |
| `lem:jump` (the proximal map jumps) | `lem_jump_a`, `lem_jump_b`, `lem_jump_c`, `lem_jump_d` (with `aMax`, `minSet`, `dot2`, `perp2`) | `Attention/Jump.lean` | Danskin; concave envelopes; inverse function theorem off the diagonal | stub |
| `prop:noconv` (no two-time convergence, any schedule; (b) stationary constant step) | `prop_noconv_a`, `prop_noconv_b` (with `vRes`) | `Attention/Jump.lean` | `lem:jump`; Gaussian conditioning; residual variance `v_t` | stub |
| `cor:noconv` (`hyp:conv` fails) | `cor_noconv` | `Attention/Jump.lean` | `prop:noconv`(a) | stub |
| `thm:limit` (a) | `thm_limit_a` | `Attention/Limit.lean` | `thm:lb`, `prop:amp`, `lem:se-fixed`; concentration | stub (conditional on `HypConv`) |
| `thm:limit` (a)–(c) | `thm_limit` | `Attention/Limit.lean` | `thm:lb`, `prop:amp`, `lem:se-fixed`, `hyp:branch`; concentration | stub (conditional) |
| `cor:uncond` with the paper's `Ū = min(inf U_lin, inf U_amp)` | `cor_uncond_full` (with `UampSet`, `UbarFull`) | `Attention/Limit.lean` | `thm:lb`, `prop:linub`, `prop:ampub`; concentration | stub |
| `cor:localise` (localisation without `hyp:branch`) | `cor_localise_pos`, `cor_localise_sem` | `Attention/Limit.lean` | `cor_uncond_full` on three closed sets | stub (the inequalities `e_C > Ū` are hypotheses) |
| `def:general` (attention layers with `k` columns) | `GenModel`, `fieldsK`, `tfieldsK`, `riskK`, `ThOvK`, `GenSeq` | `Attention/General.lean` | — | definition |
| `def:potentialk` (matrix Gordon potential) | `MenvK`, `ePotK`, `eKC` | `Attention/General.lean` | — | definition |
| `lem:offshell-u` (outer variables that do not meet `X`) | `lem_offshell_u` (with `ModContU`, `EV1u`, `EVauxu`) | `Attention/OffShellU.lean` | Paper II `thm:offshell` (formalised, `Static/OffShell.lean`), `SyncFact` | stub |
| `thm:lbk` (lower bound for `k` columns) | `thm_lbk` | `Attention/General.lean` | `lem:offshell-u`, `SyncFact`; exact auxiliary problem (`app:lbk`) | stub (modulo synchronization) |
| `lem:rotinvk` (rotation-invariant matrices on independent frames) | `lem_rotinvk` | `Attention/General.lean` | as `lem:rotinv`; Stiefel uniqueness of invariant measure | stub |
| `prop:linubk` (ridge upper bound, `k` columns) | `prop_linubk` (with `SigDelta`, `AdmDeltaK`, `UlinK`) | `Attention/General.lean` | `lem:rotinvk`, Marchenko–Pastur | stub |
| `def:softproxk` | `softProxK` (with `gibbsDK`) | `Attention/General.lean` | — | definition |
| `prop:ampubk` (GAMP upper bound, `k` columns) | `prop_ampubk` (with `IsSEk`, `seLawK`, `bigCov`, `AdmOutK`, `UampK`), `softProxK_adm` | `Attention/General.lean` | Gerbelot–Berthier Lemma 2 + Lemma 1 (cited), `ε`-noise | stub |

Count: 21 claims besides the six definitions (two of them the hypotheses `hyp:branch`, `hyp:conv`), and 29 Lean
statements with `sorry` (`lem:jump` is split in four, `cor:uncond` in three, `prop:noconv`, `thm:limit` and `cor:localise` in two each, and the
admissibility of the smoothed maps is stated for `k = 1` and for general `k`).

## Suggested order and existing infrastructure

1. `lem:gram` is elementary. `T − S` has entries in `[−1, 1]`, and the token Gram matrix concentrates.
2. `prop:explicit` follows from `lem:gram` and a strong law for bounded i.i.d. terms.
3. `thm:lb` reduces to the scalar (`k = 1`) Gordon inequality. Paper I proves it (`Gaussian/Gordon`,
   `Gaussian/GordonCGMT`, `Gaussian/GordonCompact`), and the compact version applies after truncating `|Q|`. Then
   comes the exact computation of the auxiliary problem (`app:lb`).
4. `lem:rotinv` needs the Haar measure on `O(N)`, as in Paper III's `Spectral.lean`. `prop:linub` also needs the
   Marchenko–Pastur law at ratio `γ = 1/(2α)`. Paper I's `Ridge/` files have a Marchenko–Pastur law, which may need a change of normalisation.
5. `cor:uncond`, `cor:localise` and `thm:limit` are short given the above and the concentration of the restricted minimum.
6. `prop:ampub` and `prop:ampubk` need AMP state evolution for non-separable Lipschitz maps (Bayati–Montanari;
   Gerbelot–Berthier for matrix iterates), which is not in Mathlib and is the largest missing piece. `lem:se-fixed` is
   real analysis (Danskin's theorem, dominated convergence); `prop:amp` then needs a Laplace principle.
   `lem:jump` is real analysis in two variables (it does not need state evolution), and `prop:noconv` adds a
   Gaussian crossing estimate for the residual `v_t` and an elementary iteration; `cor:noconv` is then immediate.
7. `lem:offshell-u` should follow by re-running Paper II's proof of `thm_offshell` (`Static/OffShell.lean`) with the
   extra variable; `thm:lbk` then needs the explicit solution of the auxiliary problem (`app:lbk`, Steps 2–5).
8. `lem:rotinvk` and `prop:linubk` extend step 4 above to `k` columns (Stiefel manifolds instead of spheres).
