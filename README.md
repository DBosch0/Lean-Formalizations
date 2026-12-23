# Lean 4 Formalisation of Gaussian Comparison Papers

Lean 4 (`leanprover/lean4:v4.37.0-rc1`) + Mathlib formalisation of a series of papers on Gaussian comparison for high-dimensional matrix variables. Papers I–IV are fully formalised. Paper V is stated, and **only partly proved** (6 of 72 theorems):

1. **Paper I — *A Frozen Gaussian Comparison for High-Dimensional Training Dynamics*** ([detailed claim map & notes](docs/paper1.md))
2. **Paper II — *A Matrix Gordon Inequality for Non-Convex Min–Max Problems via Nested Gibbs Measures*** ([detailed claim map & notes](docs/paper2.md))
3. **Paper III — *The Limit of Non-Convex Gaussian Min–Max Problems: First Moments, the Spectrum, and Condensation*** ([detailed claim map & notes](docs/paper3.md))
4. **Paper IV — *Positional and Semantic Learning in Dot-Product Attention: Gaussian Comparison Bounds for the Empirical Risk*** ([detailed claim map & notes](docs/paper4.md))
5. **Paper V — *Upper Bounds for Non-Convex Gaussian Min–Max Problems: Shared Cascades, Cavity, and the Hypercube*** — in progress ([claim map & formulation notes](docs/paper5.md))

**Verification status.** Every rigorous theorem, proposition, lemma, and corollary of Papers I–IV is formally proved with **zero `sorry`s** and **zero custom axioms** (only Lean's standard `{propext, Classical.choice, Quot.sound}`). In Paper II, the one published structural result cited from the literature — Panchenko's synchronization theorem (`fact:sync`) — enters explicitly as the hypothesis `SyncFact` (`FrozenCGMT/Static/Panchenko.lean`).

**Cited results taken as hypotheses in Papers III and IV.** `SyncFact` is also assumed by `thm_sympath`, `cor_kbounds` and `prop_cone` (Paper III, `k > 1` only) and by `lem_offshell_u` and `thm_lbk` (Paper IV). `prop_rootcond_b` (Paper III) assumes two facts on the edge of the spectrum, `EdgeGap` and `EdgeStieltjes` (`FrozenCGMT/Limit/RootCond.lean`). Paper IV's own hypotheses `hyp:branch` and `hyp:conv` are the definitions `HypBranch` and `HypConv`, assumed by `thm_limit`; the paper proves that `hyp:conv` fails at the computed parameters. Conjectures, open problems, remarks and numerical claims are not stated. The claim-by-claim maps are in [docs/paper3.md](docs/paper3.md) and [docs/paper4.md](docs/paper4.md).

**Paper V is not verified yet.** `FrozenCGMT/Cascade/` contains the definitions and the statements of all its claims, as 72 theorems. 9 of them are proved: the 6 theorems of `Setting.lean`, and `lem:sumrule` (a), (b) and `lem:onesided` in `Interp.lean`. The proofs of the other 63 are `sorry`. No file of Papers I–IV imports this folder. Its hypotheses `hyp:Cjoint` and `hyp:Ctype_k` are the definitions `HypCjoint` and `HypCtype`, and its cited inputs are the definitions `SyncPos` (which contains `SyncFact`), `CubeConvFact`, `BMConvFact` and `AmpSEFact`. See [docs/paper5.md](docs/paper5.md).


---

## Building and Verifying

Requires [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager). From this directory (`lean/`):

```sh
lake exe cache get   # once: fetch prebuilt Mathlib oleans
lake build           # build all modules in FrozenCGMT
```

To audit every theorem for `sorryAx` or custom axioms, remove the three standard axioms from each line and keep the lines with anything left:

```sh
lake env lean scratch/Axioms.lean | sed -E 's/propext|Classical\.choice|Quot\.sound//g' \
  | grep -vE "axioms: \[[ ,]*\]|does not depend on any axioms" \
  | grep -v "FrozenCGMT.Cascade"
```

Expected output: **empty**. The last line leaves out Paper V. Without it, the output is one line with `sorryAx` for each unproved statement of Paper V (66 at present); remove that line when Paper V is proved. `lake build` also prints a `declaration uses sorry` warning for each of them.

(Lean prints all axioms of a theorem on one line, so a filter that drops every line containing `propext` would also drop lines with `sorryAx`; the command above does not.)

---

## Main Results at a Glance

### Paper I — Frozen Gaussian Comparison for Training Dynamics

See [docs/paper1.md](docs/paper1.md) for the complete theorem-by-theorem reference, coverage notes, and architecture details.

| Paper I Claim | Lean Module | Key Theorems |
|---|---|---|
| Block-definite saddle points & frozen path (`lem:B`, `thm:blockdef`) | [`BlockDefinite.lean`](FrozenCGMT/BlockDefinite.lean), [`Existence.lean`](FrozenCGMT/Existence.lean), [`SaddleSmooth.lean`](FrozenCGMT/SaddleSmooth.lean) | `existsUnique_zero_of_deriv`, `saddle_contDiff`, `inv_fromBlocks_schur` |
| Fixed-point existence & uniqueness (`prop:fp-exist`, `cor:fp-unique`) | [`Frozen/FPExist.lean`](FrozenCGMT/Frozen/FPExist.lean), [`W2/PopSeq.lean`](FrozenCGMT/W2/PopSeq.lean) | `FPData.fp_exist_sym`, `PopSol.unique`, `fp_unique_of_eqs` |
| Exact IBP identities (`prop:O1`, `prop:O2`, `prop:V`) | [`Frozen/O1.lean`](FrozenCGMT/Frozen/O1.lean), [`Frozen/O2.lean`](FrozenCGMT/Frozen/O2.lean), [`Frozen/V.lean`](FrozenCGMT/Frozen/V.lean) | `prop_O1`, `prop_O2`, `prop_V` |
| Main frozen comparison & row laws (`thm:main`, `cor:rowlaw`) | [`Frozen/VarBound.lean`](FrozenCGMT/Frozen/VarBound.lean), [`Frozen/RowJoint.lean`](FrozenCGMT/Frozen/RowJoint.lean), [`General/ValueCubic.lean`](FrozenCGMT/General/ValueCubic.lean) | `frozen_comparison_full`, `joint_order`, `joint_rowlaw_L`, `joint_value_fluct_cubic` |
| Smooth observables, `W₂`, & chaos (`thm:obs`, `cor:obs-smooth`, `thm:obs-w2`, `cor:chaos`) | [`Annealed/Paper.lean`](FrozenCGMT/Annealed/Paper.lean), [`W2/RatesPaper.lean`](FrozenCGMT/W2/RatesPaper.lean), [`W2/ChaosJoint.lean`](FrozenCGMT/W2/ChaosJoint.lean), [`Annealed/BlockES.lean`](FrozenCGMT/Annealed/BlockES.lean) | `PopSol.obs_paper`, `PopSol.obs_smooth_paper`, `obs_w2_paper`, `chaos_joint`, `PopSol.obs_smooth_paper_block` |
| Non-convex GD & SGD (`thm:nonconvex`, `thm:sgd`) | [`MSR/NonConvex.lean`](FrozenCGMT/MSR/NonConvex.lean), [`MSR/SGD.lean`](FrozenCGMT/MSR/SGD.lean), [`MSR/SGDLimit.lean`](FrozenCGMT/MSR/SGDLimit.lean), [`MSR/ObsVarBlockLam.lean`](FrozenCGMT/MSR/ObsVarBlockLam.lean) | `thm_nonconvex`, `thm_sgd`, `sgd_limit`, `obs_var_tail_ann_sgd_lam` |
| Long-time limit & Gordon edge (`thm:longtime`, `lem:gedge`, `prop:Scrit`) | [`MSR/LongTimeGD.lean`](FrozenCGMT/MSR/LongTimeGD.lean), [`Gaussian/GedgeLimit.lean`](FrozenCGMT/Gaussian/GedgeLimit.lean), [`Gaussian/Scrit.lean`](FrozenCGMT/Gaussian/Scrit.lean) | `longtime_W2_full`, `gedge_AO`, `scrit_AO` |
| Convex dynamics: BEN, Galerkin, merely convex (`prop:ben-principle`, `lem:galerkin`, `thm:ben-ct`, `thm:reg`, `thm:convex`) | [`BEN/PrincipleDomain.lean`](FrozenCGMT/BEN/PrincipleDomain.lean), [`BEN/GalerkinH1.lean`](FrozenCGMT/BEN/GalerkinH1.lean), [`BEN/CtInstances.lean`](FrozenCGMT/BEN/CtInstances.lean), [`Convex/ClassA.lean`](FrozenCGMT/Convex/ClassA.lean), [`Convex/ClassB.lean`](FrozenCGMT/Convex/ClassB.lean), [`Convex/ClassBBlock.lean`](FrozenCGMT/Convex/ClassBBlock.lean) | `gs_principle_L2`, `galerkin_rate_H1`, `ben_ct`, `reg_ct`, `convex_a`, `convex_b`, `convex_b_block`, `convexGen_b_block` |
| Ridge cross-check & Marchenko–Pastur (`thm:ridge`, `prop:svd`, `prop:mp`) | [`Ridge/Action.lean`](FrozenCGMT/Ridge/Action.lean), [`Ridge/MPAS.lean`](FrozenCGMT/Ridge/MPAS.lean), [`Ridge/MPIdentLow.lean`](FrozenCGMT/Ridge/MPIdentLow.lean) | `ridge_concl`, `marchenko_pastur_ae`, `ridge_mp_all` |
| Classical Gordon auxiliary problem (`lem:psiold`, `lem:reduction`, `prop:gordon`) | [`Gaussian/GordonAux.lean`](FrozenCGMT/Gaussian/GordonAux.lean), [`Gaussian/GordonValue.lean`](FrozenCGMT/Gaussian/GordonValue.lean) | `gordon_reduction`, `prop_gordon` |

### Paper II — Matrix Gordon Inequality via Nested Gibbs Measures

See [docs/paper2.md](docs/paper2.md) for the complete claim-by-claim outline, coverage tables, and formulation notes.

| Paper II Claim | Lean Module | Key Theorems |
|---|---|---|
| Covariances & matrix Cauchy–Schwarz (`lem:cov`, `lem:mcs`) | [`Static/Cov.lean`](FrozenCGMT/Static/Cov.lean), [`Static/Shell.lean`](FrozenCGMT/Static/Shell.lean) | `lem_cov`, `mcs_sym`, `mcs_skew`, `abs_piSkew_le` |
| Two-level nested identity & scalar Gordon (`prop:rsb`, `thm:rsb`, `cor:rsb-gap`) | [`Static/Interp.lean`](FrozenCGMT/Static/Interp.lean), [`Static/RsbGauss.lean`](FrozenCGMT/Static/RsbGauss.lean), [`Static/RsbCases.lean`](FrozenCGMT/Static/RsbCases.lean) | `prop_rsb_shell`, `rsb_identity`, `thm_rsb`, `thm_rsb_k1`, `cor_rsb_gap` |
| Exact skew decomposition & intra-basin bound (`lem:skewdec`, `cor:intra`) | [`Static/SkewDec.lean`](FrozenCGMT/Static/SkewDec.lean), [`Static/RsbCases.lean`](FrozenCGMT/Static/RsbCases.lean) | `skewdec`, `skewdec_bound`, `cor_intra`, `cor_intra_int` |
| Level-crossing & jittered identities, spacing (`prop:crossing`, `rem:crossing-size`, `cor:spacing`) | [`Static/Crossing.lean`](FrozenCGMT/Static/Crossing.lean) | `prop_crossing`, `prop_crossing_jitter`, `cor_spacing` |
| GG identities & Panchenko symmetry (`lem:gg`, `lem:near`, `lem:tourn`, `thm:panchenko`) | [`Static/GGPert.lean`](FrozenCGMT/Static/GGPert.lean), [`Static/Near.lean`](FrozenCGMT/Static/Near.lean), [`Static/Tournament.lean`](FrozenCGMT/Static/Tournament.lean), [`Static/Panchenko.lean`](FrozenCGMT/Static/Panchenko.lean) | `lem_gg`, `lem_near`, `exists_transitive`, `thm_panchenko` |
| Asymptotic matrix Gordon on shells (`thm:mgordon`) | [`Static/MGordon.lean`](FrozenCGMT/Static/MGordon.lean), [`Static/MGordonQuant.lean`](FrozenCGMT/Static/MGordonQuant.lean) | `mgordon_step4`, `mgordon_quant`, `thm_mgordon` |
| Finite-`n` counterexample for `k ≥ 2` (`prop:counter`) | [`Static/Orbit.lean`](FrozenCGMT/Static/Orbit.lean), [`Static/Counter.lean`](FrozenCGMT/Static/Counter.lean) | `orbit_reduction`, `prop_counter`, `prop_counter_gap`, `prop_counter_k` |
| Off-shell asymptotic Gordon & identity (`thm:offshell`, `lem:offshell`) | [`Static/OffShell.lean`](FrozenCGMT/Static/OffShell.lean), [`Static/MaureyPisier.lean`](FrozenCGMT/Static/MaureyPisier.lean) | `sqrt_sub_le`, `proj_shell`, `expect_min_ge`, `offshell_identity`, `thm_offshell` |

### Paper III — The Limit of Non-Convex Gaussian Min–Max Problems

See [docs/paper3.md](docs/paper3.md) for the claim-by-claim map (Lean name, dependencies, file).

| Paper III Section | Lean Module | Key Theorems |
|---|---|---|
| Setting, Marchenko–Pastur rates (`lem:process`, `lem:mp`, `lem:mpinv`, `lem:rootrep`, `thm:twophase`) | [`Limit/Setting.lean`](FrozenCGMT/Limit/Setting.lean), [`Limit/MP.lean`](FrozenCGMT/Limit/MP.lean) | `lem_process`, `lem_mp`, `lem_mpinv`, `lem_rootrep`, `thm_twophase` (**proved**) |
| First moments and random codes (`prop:code`, `prop:fm`, `prop:rotinv`, `lem:radial`, `prop:remclass`) | [`Limit/Codes.lean`](FrozenCGMT/Limit/Codes.lean), [`Limit/PureCode.lean`](FrozenCGMT/Limit/PureCode.lean), [`Limit/Radial.lean`](FrozenCGMT/Limit/Radial.lean), [`Limit/RemClass.lean`](FrozenCGMT/Limit/RemClass.lean) | `prop_fm_finite`, `prop_fm`, `prop_rotinv_finite`, `prop_rotinv`, `prop_code`, `lem_radial`, `prop_remclass` (**all proved**) |
| Second moments (`thm:secmom`, `cor:secmom`, `cor:restricted`, `prop:fixedcode`) | [`Limit/SecMom.lean`](FrozenCGMT/Limit/SecMom.lean) | `thm_secmom`, `cor_secmom`, `cor_secmompos`, `cor_restricted_finite`, `cor_restricted`, `prop_fixedcode_a`, `prop_fixedcode_b` (**proved**) |
| Conditioning on the spectrum (`lem:qradial` … `thm:spread`) | [`Limit/Spectral.lean`](FrozenCGMT/Limit/Spectral.lean), [`Limit/SpecLaw.lean`](FrozenCGMT/Limit/SpecLaw.lean), [`Limit/QRadial.lean`](FrozenCGMT/Limit/QRadial.lean), [`Limit/RemClassQ.lean`](FrozenCGMT/Limit/RemClassQ.lean), [`Limit/AllCodes.lean`](FrozenCGMT/Limit/AllCodes.lean), [`Limit/Spread.lean`](FrozenCGMT/Limit/Spread.lean), [`Limit/Haar.lean`](FrozenCGMT/Limit/Haar.lean), [`Limit/SpectralIII.lean`](FrozenCGMT/Limit/SpectralIII.lean), [`Limit/HaarConc.lean`](FrozenCGMT/Limit/HaarConc.lean), [`Limit/SpectralI.lean`](FrozenCGMT/Limit/SpectralI.lean), [`Limit/RankTwo.lean`](FrozenCGMT/Limit/RankTwo.lean) | `lem_qradial`, `prop_remclassq`, `prop_allcodes_a/cube/b`, `lem_pairangle`, `thm_spread`, `thm_spread_random`, `thm_spectral_i` (bound with `n + p`), `thm_spectral_ii`, `thm_spectral_iii`, `lem_ranktwo` (**proved**; Haar existence `exists_isHaarO/SO`, coset concentration `cosetHaar_mgf`; `lem_ranktwo` by a joint tilt of a Gram–Schmidt Gaussian pair); `cor_spectral`, … |
| Edge conditioning (`thm:edgeub`, `prop:plantedub`) | [`Limit/Edge.lean`](FrozenCGMT/Limit/Edge.lean) | `thm_edgeub`, `prop_plantedub` |
| Hypercube (`thm:cubelm`, `lem:lifted1`, `prop:cubelift`, `prop:cube1rsb`, `prop:cubesm`) | [`Limit/Cube.lean`](FrozenCGMT/Limit/Cube.lean), [`Limit/CubeLM.lean`](FrozenCGMT/Limit/CubeLM.lean) | `lem_lifted1`, `prop_cubelift`, `prop_cube1rsb`, `thm_cubelm`, `prop_cubesm` ([`Limit/CubeSM.lean`](FrozenCGMT/Limit/CubeSM.lean)) |
| Ising perceptron (`prop:frozenkm`, `lem:frozenred`, `cor:frozencap`, `prop:percval`) | [`Limit/Perceptron.lean`](FrozenCGMT/Limit/Perceptron.lean) | `prop_frozenkm`, `lem_frozenred`, `cor_frozencap`, `prop_percval` (**proved**) |
| Transport identity and inner positivity (`lem:interp` … `prop:cone`) | [`Limit/Transport.lean`](FrozenCGMT/Limit/Transport.lean), [`Limit/SymPath.lean`](FrozenCGMT/Limit/SymPath.lean) | `prop_deriv`, `thm_path`, `thm_char`, `prop_fourpoint`, `thm_sympath`, `cor_kbounds`, `prop_cone` (all **proved**; the last three modulo `SyncFact` for `k > 1`) |
| Hierarchical identity with `X` shared (`thm:hierid` … `prop:rootcond`) | [`Limit/Hier.lean`](FrozenCGMT/Limit/Hier.lean), [`Limit/HierRec.lean`](FrozenCGMT/Limit/HierRec.lean), [`Limit/HierAlg.lean`](FrozenCGMT/Limit/HierAlg.lean), [`Limit/HierId.lean`](FrozenCGMT/Limit/HierId.lean), [`Limit/HierSupInf.lean`](FrozenCGMT/Limit/HierSupInf.lean), [`Limit/HierLim.lean`](FrozenCGMT/Limit/HierLim.lean), [`Limit/HierGen.lean`](FrozenCGMT/Limit/HierGen.lean), [`Limit/HierAd.lean`](FrozenCGMT/Limit/HierAd.lean) | `thm_hierid`, `cor_hierub`, `prop_hierend`, `cor_hierend`, `thm_hiersupinf`, `thm_hiersupinf_lim`, `lem_frozen_a`, `lem_frozen_b`, `prop_hierad`, `prop_rootcond_a`, `prop_rootcond_b` (**proved**; `prop_rootcond_b` in [`Limit/RootCond.lean`](FrozenCGMT/Limit/RootCond.lean), given the cited edge inputs `EdgeGap`, `EdgeStieltjes`); `lem_hiercode` ([`Limit/HierCodeFin.lean`](FrozenCGMT/Limit/HierCodeFin.lean)), `prop_hiercoupled` ([`Limit/HierCoup.lean`](FrozenCGMT/Limit/HierCoup.lean)), `cor_hiersign` ([`Limit/HierSign.lean`](FrozenCGMT/Limit/HierSign.lean)), `cor_hierad` ([`Limit/HierAdUp.lean`](FrozenCGMT/Limit/HierAdUp.lean)) |

### Paper IV — Positional and Semantic Learning in Dot-Product Attention

See [docs/paper4.md](docs/paper4.md) for the claim-by-claim map and the proof routes.

| Paper IV Claim | Lean Module | Key Theorems |
|---|---|---|
| Model and reduction to token fields (`def:model`, `lem:gram`) | [`Attention/Model.lean`](FrozenCGMT/Attention/Model.lean) | `lem_gram` (**proved**) |
| Gordon potential and lower bound (`def:potential`, `thm:lb`) | [`Attention/Potential.lean`](FrozenCGMT/Attention/Potential.lean), [`Attention/LowerBound.lean`](FrozenCGMT/Attention/LowerBound.lean), [`Attention/Uncond.lean`](FrozenCGMT/Attention/Uncond.lean) | `thm_lb` |
| Upper bounds and phase statements (`prop:explicit`, `lem:rotinv`, `prop:linub`, `cor:uncond`, `cor:localise`) | [`Attention/Upper.lean`](FrozenCGMT/Attention/Upper.lean), [`Attention/RotInv.lean`](FrozenCGMT/Attention/RotInv.lean), [`Attention/LinUB.lean`](FrozenCGMT/Attention/LinUB.lean), [`Attention/Uncond.lean`](FrozenCGMT/Attention/Uncond.lean) | `prop_explicit`, `lem_rotinv`, `prop_linub`, `cor_uncond`, `cor_uncond_abc`, `cor_uncond_full`, `cor_localise_pos`, `cor_localise_sem` |
| GAMP upper bound by exploration (`def:softprox`, `lem:explore`, `prop:ach`, `lem:segram`, `prop:ampub`) | [`Attention/Amp.lean`](FrozenCGMT/Attention/Amp.lean), [`Attention/Explore.lean`](FrozenCGMT/Attention/Explore.lean), [`Attention/SEGram.lean`](FrozenCGMT/Attention/SEGram.lean), [`Attention/AchGen.lean`](FrozenCGMT/Attention/AchGen.lean), [`Attention/AmpUB.lean`](FrozenCGMT/Attention/AmpUB.lean) | `softProx_adm`, `prop_ampub`, `prop_ampub_bdd` |
| Fixed points and achievability (`lem:se-fixed`, `prop:amp`) | [`Attention/SEFixed.lean`](FrozenCGMT/Attention/SEFixed.lean) | `lem_se_fixed`, `prop_amp` |
| Jumps and failure of two-time convergence (`lem:jump`, `prop:noconv`, `cor:noconv`) | [`Attention/Jump.lean`](FrozenCGMT/Attention/Jump.lean) | `lem_jump_a`–`d`, `prop_noconv_a`–`b`, `cor_noconv` |
| Limit under hypotheses (`hyp:branch`, `hyp:conv`, `thm:limit`) | [`Attention/Limit.lean`](FrozenCGMT/Attention/Limit.lean), [`Attention/LimitThm.lean`](FrozenCGMT/Attention/LimitThm.lean) | `HypBranch`, `HypConv` (definitions), `thm_limit_a`, `thm_limit` |
| Off-shell matrix Gordon with outer variables not meeting `X` (`lem:offshell-u`) | [`Attention/EmbedU.lean`](FrozenCGMT/Attention/EmbedU.lean), [`Attention/OffShellU.lean`](FrozenCGMT/Attention/OffShellU.lean) | `lem_offshell_u` (with `SyncFact`) |
| `k` columns (`def:general`, `def:potentialk`, `thm:lbk`, `lem:rotinvk`, `prop:linubk`, `prop:ampubk`) | [`Attention/General.lean`](FrozenCGMT/Attention/General.lean), [`Attention/KLocalThm.lean`](FrozenCGMT/Attention/KLocalThm.lean), [`Attention/LowerBoundK.lean`](FrozenCGMT/Attention/LowerBoundK.lean), [`Attention/RotInv.lean`](FrozenCGMT/Attention/RotInv.lean), [`Attention/LinUB.lean`](FrozenCGMT/Attention/LinUB.lean), [`Attention/AmpK.lean`](FrozenCGMT/Attention/AmpK.lean), [`Attention/SoftK.lean`](FrozenCGMT/Attention/SoftK.lean) | `thm_lbk` (with `SyncFact`), `lem_rotinvk`, `prop_linubk`, `prop_ampubk`, `softProxK_adm` |

### Paper V — Upper Bounds for Non-Convex Gaussian Min–Max Problems (in progress)

Only the row marked **proved** is proved; the other statements are `sorry`. See [docs/paper5.md](docs/paper5.md) for the claim-by-claim map, the dependencies and a suggested order of work.

| Paper V Claim | Lean Module | Statements |
|---|---|---|
| Ruelle cascades, `fact:sync` (`eq:ruelle`, `lem:cascade`, `lem:logZ`) | [`Cascade/Ruelle.lean`](FrozenCGMT/Cascade/Ruelle.lean) | `ruelle_log`, `lem_cascade_i`, `lem_cascade_ii`, `lem_logZ`; `SyncPos` (definition) |
| Soft minimum, cascade functional, states (`lem:exchange`, `eq:split`, `lem:cascade`) | [`Cascade/Setting.lean`](FrozenCGMT/Cascade/Setting.lean) | `lem_exchange`, `lem_exchange_lim`, `eq_split`, `lem_cascade_iii`, `lem_cascade_iv` (**proved**, with the tools of [`RecLip.lean`](FrozenCGMT/Cascade/RecLip.lean), [`RecAvg.lean`](FrozenCGMT/Cascade/RecAvg.lean), [`RecCont.lean`](FrozenCGMT/Cascade/RecCont.lean)) |
| Interpolation, vanishing skew overlaps (`lem:sumrule`, `lem:onesided`, `lem:skew_vanish`) | [`Cascade/Interp.lean`](FrozenCGMT/Cascade/Interp.lean) | `lem_sumrule_a`, `lem_sumrule_b`, `lem_onesided` (**proved**, with the tools of [`RecDer.lean`](FrozenCGMT/Cascade/RecDer.lean), [`RecIbp.lean`](FrozenCGMT/Cascade/RecIbp.lean), [`GaussDer.lean`](FrozenCGMT/Cascade/GaussDer.lean), [`StateDer.lean`](FrozenCGMT/Cascade/StateDer.lean), [`PathInt.lean`](FrozenCGMT/Cascade/PathInt.lean)); `lem_skew_vanish`, `lem_skew_vanish_theta` |
| Matrix comparison without synchronization (`lem:compact_shells`, `thm:sympath_nosync`, `cor:gordon_nosync`, `cor:kbounds_nosync`) | [`Cascade/NoSync.lean`](FrozenCGMT/Cascade/NoSync.lean) | `lem_compact_shells_a`/`b`, `thm_sympath_nosync`, `cor_gordon_nosync`, `cor_kbounds_nosync`, `cor_kbounds_nosync_hull` |
| High temperature (`thm:upper_brouwer`, `thm:conc_k`, `lem:logconc`, `prop:stiefel_cvx`, `thm:highT`, `lem:typemod`, `thm:matrix_hj_slice`) | [`Cascade/HighT.lean`](FrozenCGMT/Cascade/HighT.lean) | `thm_upper_brouwer_a`–`c`, `thm_conc_k`, `lem_logconc`, `prop_stiefel_cvx_a`/`b`, `thm_highT_a` (with `CubeConvFact`), `thm_highT_b`, `lem_typemod`, `thm_matrix_hj_slice_a`/`b` |
| Lower bound at every temperature (`lem:finsync`, `lem:ggibp`, `lem:contactgg`, `thm:lowerall_k`) | [`Cascade/Lower.lean`](FrozenCGMT/Cascade/Lower.lean) | `lem_finsync`, `lem_ggibp`, `lem_contactgg`, `thm_lowerall_k` (with `SyncPos`) |
| One-body functionals at fixed type (`lem:functionals`, `lem:gtype`, `lem:usc`) | [`Cascade/Types.lean`](FrozenCGMT/Cascade/Types.lean) | `lem_functionals_a_psi`, `lem_functionals_a_in`, `lem_functionals_b`/`c`, `lem_gtype_a`–`c`, `lem_usc` |
| Product sets, two-point sets, Gram-shell problem (`thm:matrix_typeall`, `cor:statbound`, `lem:twopoint_k`, `cor:matrix_compact`, `lem:nuc_red`, `lem:tinquad_k`, `cor:matrix_gramshell`) | [`Cascade/Product.lean`](FrozenCGMT/Cascade/Product.lean) | `thm_matrix_typeall_a`–`c`, `cor_statbound`, `lem_twopoint_k`, `cor_matrix_compact_ab`, …, `lem_nuc_red_a`/`b`, `lem_tinquad_k`, `cor_matrix_gramshell_ub`/`lim` (with `SyncPos`) |
| Cavity argument (`lem:huber`, `lem:cavconc`, `lem:cavoverlap`, `lem:cavinc`, `lem:cavfun`, `lem:cavcons`) | [`Cascade/Cavity.lean`](FrozenCGMT/Cascade/Cavity.lean) | `lem_huber`, `lem_cavconc`, `lem_cavoverlap` (with `SyncPos`), `lem_cavinc`, `lem_cavfun`, `lem_cavcons` |
| Hypercube limit and AMP bound (`thm:cubelimit`, `lem:ampse`, `prop:ampcube`) | [`Cascade/CubeLim.lean`](FrozenCGMT/Cascade/CubeLim.lean) | `thm_cubelimit` (with `SyncPos`, `CubeConvFact`), `lem_ampse`, `prop_ampcube` (with `AmpSEFact`) |


---

## Repository Structure

```text
lean/
├── README.md                  # This overview
├── docs/
│   ├── paper1.md              # Full theorem-by-theorem reference for Paper I
│   ├── paper2.md              # Full outline and reference for Paper II
│   ├── paper3.md              # Claim map, formulation notes and proof notes for Paper III
│   ├── paper4.md              # Claim map, formulation notes and proof routes for Paper IV
│   └── paper5.md              # Claim map and formulation notes for Paper V (in progress)
├── python/                    # Python scripts and outputs used for numerical simulations in the papers
├── lakefile.toml              # Lake build configuration
├── lean-toolchain             # Lean 4 version (v4.37.0-rc1)
├── FrozenCGMT.lean            # Root module importing every file in FrozenCGMT/
├── scratch/
│   └── Axioms.lean            # Axiom & sorry audit (#print axioms for all theorems)
└── FrozenCGMT/
    ├── *.lean                 # Core building blocks (BlockDefinite, Sylvester, Gronwall, Stein, ...)
    ├── Gaussian/              # IBP, Poincaré, Kahane/Gordon/CGMT, operator-norm tails, Gordon form
    ├── Topology/              # Brouwer fixed-point theorem & homotopy continuation
    ├── W2/                    # Wasserstein-2 metric, gluing, completeness, chaos, rates
    ├── Frozen/                # Paper I: abstract frozen-path model, IBP identities, fixed-point existence
    ├── Estimates/             # Paper I: block-definite crossing & first-order estimates
    ├── Annealed/              # Paper I: annealed expectations, Poincaré over row inputs, observables
    ├── General/               # Paper I: cubic value bounds, C¹ regularity, annealed gaps
    ├── Mask/ & MSR/           # Paper I: causal/masked models, non-convex GD, SGD, long-time limit
    ├── LongTime/              # Paper I: abstract gradient-descent contraction & Moore–Osgood
    ├── Legendre/ & BEN/       # Paper I: shifted Legendre polynomials, BEN principle, Galerkin, CT limit
    ├── Convex/                # Paper I: gradient-flow stability, regularised conjugates, merely convex limits
    ├── Ridge/                 # Paper I: quadratic SVD reduction, Stieltjes transforms, Marchenko–Pastur
    ├── Static/                # Paper II: nested Gibbs measures, crossings, synchronization, matrix Gordon, off-shell
    ├── Limit/                 # Paper III: first/second moments, spectrum, edge, hypercube, perceptron, transport, cascades
    ├── Attention/             # Paper IV: attention model, token-field reduction, Gordon potential, upper bounds, GAMP, limit, k columns
    └── Cascade/               # Paper V, IN PROGRESS (63 of 72 statements still sorry): shared cascades, matrix comparison, high temperature, product sets, cavity, hypercube
```
