# Lean 4 Formalisation of Gaussian Comparison Papers

The [Papers repository](https://github.com/DBosch0/Papers) contains the PDFs, numerical scripts, figure data and results for Papers I–V.

[Final statement audit of Papers I–V](docs/final-audit.md) tracks 187 statements. The [resolution record](docs/final-audit.md#resolution-record) explains the changes for all 25 findings.

Lean 4 (`leanprover/lean4:v4.37.0-rc1`) + Mathlib formalisation of a series of papers on Gaussian comparison for high-dimensional matrix variables. The links below give the claim maps and the scope of each formalization.

1. **Paper I — *A Frozen Gaussian Comparison for High-Dimensional Training Dynamics*** ([detailed claim map & notes](docs/paper1.md)) · [PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf) · [Scripts and results](https://github.com/DBosch0/Papers/tree/main/paper1)
2. **Paper II — *A Matrix Gordon Inequality for Non-Convex Min–Max Problems via Nested Gibbs Measures*** ([detailed claim map & notes](docs/paper2.md)) · [PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf) · [Scripts and results](https://github.com/DBosch0/Papers/tree/main/paper2)
3. **Paper III — *The Limit of Non-Convex Gaussian Min–Max Problems: First Moments, the Spectrum, and Condensation*** ([detailed claim map & notes](docs/paper3.md)) · [PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf) · [Scripts and results](https://github.com/DBosch0/Papers/tree/main/paper3)
4. **Paper IV — *Positional and Semantic Learning in Dot-Product Attention: Gaussian Comparison Bounds for the Empirical Risk*** ([detailed claim map & notes](docs/paper4.md)) · [PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf) · [Scripts and results](https://github.com/DBosch0/Papers/tree/main/paper4)
5. **Paper V — *Upper Bounds for Non-Convex Gaussian Min–Max Problems: Shared Cascades, Cavity, and the Hypercube*** ([claim map & formulation notes](docs/paper5.md)) · [PDF](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf) · [Scripts and results](https://github.com/DBosch0/Papers/tree/main/paper5)

**Verification status.** Paper II proves the matrix comparison by Panchenko synchronization (`Static.syncFact`). The separate quantitative argument and the Lean proof off the shells use the shared cascade, as do Papers III–IV. Paper V combines it with positivity in `Cascade.syncPos`. Both proofs are available through the root import. The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses of a theorem must be checked separately.

### What is formalised in the statement audit

The [Paper I proof review](docs/paper1-scope.md) covers all 46 labels. New proofs treat uniform conditional SGD means, weighted Poincaré estimates and replacement bounds, rounded aspect ratios in the frozen comparison, the general regulariser with H¹ forcing and its source-free continuous-time limit, observable means under moment assumptions, the Fenchel principle with paired sources, joint quadratic tests and mean absolute errors for changing mask frequencies.

The [hypothesis audit](docs/assumption-audit.md) links the new results for all five papers. Paper I includes the quadratic endpoint for joint chaos and fixed tags without feature exchangeability. Paper II removes full rank from shell crossing and uses second moments for the skew bound. Paper III proves attainment, the exact scalar boundary test and weaker spectral and adaptive criteria. Paper IV separates value, projected localisation and phase identification. Paper V quantifies Jensen errors and weakens the type, temperature and regularity conditions.

The [25 resolutions](docs/final-audit.md#resolution-record) include differentiable row tests, spacing integrability, joint Gaussian rows, the attained lift, feasible inner derivatives, random-landscape endpoint and sign formulas, the [measurable self-consistent path](FrozenCGMT/Limit/AdaptivePath.lean) and the adaptive bound with equal levels and fixed nets, and the attention reduction under size assumptions alone.

### What is not formalised in Papers I–IV

- **I.** The [proof review](docs/paper1-scope.md) details the rounded comparison and weighted test bounds for fixed patterns. Older sequence results with the exact identity n = αp still require that identity. Orbit contraction gives no strict minimum or uniqueness. Fixed tags require joint pattern convergence. Numerical experiments, the continuous-time DMFT equations and parts of the remarks remain outside the formalisation.
- **II.** The finite interpolation and crossing proofs now average over arbitrary independent integrable landscapes. The crossing theorem allows singular covariance on ordinary positive definite shells. Additional labels with identical coupled coordinates may tie permanently. The conditional basin theorem derives the endpoint bounds from the stated moment and spacing estimates. Establishing those estimates for a given landscape is a separate problem. The three-well calculation proves the total gap. The separate scaling of the skew term and the limiting ratio of skew to symmetric contributions remain open. Heuristic discussions and numerical experiments are excluded.
- **III.** The lifted inequality and transport results condition on the independent landscape. The exact test concerns the closed strip for this fixed landscape. An unconditional characteristic using a ratio of unconditional averages is outside those statements. The formal proofs cover the original replica endpoint, the auxiliary endpoint at scale √(n/p), general finite cascade grids, independent integrable landscapes and the random planted-code bound. The Gaussian proof establishes both edge estimates directly. The finite adaptive path exists for every shell code. Uniqueness, a limiting path and the sign of the integrated covariance are not established. For the perceptron we assume convergence of the bounded free energies and, separately, zero saddle entropy at the stated capacity. Equality of the limiting min–max value with the one-level prediction above capacity remains open. The alternative edge-conditioning derivation, stronger literature spacing and rigidity estimates, conjectures and numerics remain outside scope. See the [statement review](docs/paper3-scope.md) and [claim map](docs/paper3.md#scope-of-the-formal-proofs).
- **IV.** The value limit uses `HypConv` or finite-schedule sharpness. Single-point localisation uses only `ProjectedUnique`. Branch equality enters the phase conclusion. The jump criterion is proved for positive a_max. Failure at a minimizer requires the threshold for every pair meeting the value bound there. Evaluations of the criterion, branch optima and transition values are numerical.

**Paper V.** The theorem proofs include the measurable thermal-overlap bound with a root-dependent observable and the single-observation cavity argument. The [claim map](docs/paper5.md) lists the cited inputs and the estimates used in each proof.


---

## Building and Verifying

Requires [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager). From this directory (`lean/`):

```sh
lake exe cache get   # once: fetch prebuilt Mathlib oleans
lake build           # build all modules in FrozenCGMT
```

To audit all five papers, check the exit code of Lean and inspect every axiom list, including any that span multiple lines.

```sh
lake lean scratch/Axioms.lean > /tmp/frozen-axioms.log && python3 - /tmp/frozen-axioms.log <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
reports=re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s,re.M)
expected=sum(l.startswith('#print axioms ') for l in Path('scratch/Axioms.lean').read_text().splitlines())
assert len(reports)==expected,(len(reports),expected)
for name,deps in reports:
    bad={v.strip() for v in deps.split(',') if v.strip()}-{'propext','Classical.choice','Quot.sound'}
    assert not bad,(name,bad)
print(f"{len(reports)} reports for {len({name for name,_ in reports})} distinct declarations, standard axioms only")
PY
```

The check compares the report count with the registered declarations and rejects any dependency outside the three standard axioms.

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
| Rounded aspect ratios | [RoundedMain](FrozenCGMT/General/RoundedMain.lean), [RoundedResidual](FrozenCGMT/General/RoundedResidual.lean) | `LimitSol.comparison`, `LimitSol.value`, `LimitSol.roundingResidual` |
| Fixed-pattern SGD estimates | [MaskUniformObs](FrozenCGMT/MSR/MaskUniformObs.lean), [MaskWeightedSGD](FrozenCGMT/MSR/MaskWeightedSGD.lean) | `meanUniform`, `replacementUniform`, `weightedUniform` |
| General regulariser with row-dependent losses | [RowTrace](FrozenCGMT/BEN/RowTrace.lean), [RowCt](FrozenCGMT/BEN/RowCt.lean) | `galerkin_rows_H1`, `GalFamGen.ct` |
| Uniform constants for the two SGD row-test rates | [MaskBounds](FrozenCGMT/MSR/MaskBounds.lean) | `testMoments`, `uniformRates` |
| Joint SGD laws for changing frequencies | [MaskMoving](FrozenCGMT/MSR/MaskMoving.lean), [MaskTests](FrozenCGMT/MSR/MaskTests.lean) | `movingJointL`, `movingJointR`, `movingMeanL`, `movingMeanR`, `movingProbL`, `movingProbR` |
| Non-convex GD & SGD (`thm:nonconvex`, `thm:sgd`) | [`MSR/NonConvex.lean`](FrozenCGMT/MSR/NonConvex.lean), [`MSR/SGD.lean`](FrozenCGMT/MSR/SGD.lean), [`MSR/SGDLimit.lean`](FrozenCGMT/MSR/SGDLimit.lean), [`MSR/ObsVarBlockLam.lean`](FrozenCGMT/MSR/ObsVarBlockLam.lean) | `thm_nonconvex`, `thm_sgd`, `sgd_limit`, `obs_var_tail_ann_sgd_lam` |
| Long-time limit & Gordon edge (`thm:longtime`, `lem:gedge`, `prop:Scrit`) | [`MSR/LongTimeGD.lean`](FrozenCGMT/MSR/LongTimeGD.lean), [`Gaussian/GedgeLimit.lean`](FrozenCGMT/Gaussian/GedgeLimit.lean), [`Gaussian/Scrit.lean`](FrozenCGMT/Gaussian/Scrit.lean), [SharpEdge](FrozenCGMT/Limit/SharpEdge.lean) | `longtime_W2_full`, `gedge_AO`, `Limit.gedge_sharp`, `scrit_AO` |
| Convex dynamics: BEN, Galerkin, merely convex (`prop:ben-principle`, `lem:galerkin`, `thm:ben-ct`, `thm:reg`, `thm:convex`) | [`BEN/PrincipleDomain.lean`](FrozenCGMT/BEN/PrincipleDomain.lean), [`BEN/GalerkinH1.lean`](FrozenCGMT/BEN/GalerkinH1.lean), [`BEN/CtInstances.lean`](FrozenCGMT/BEN/CtInstances.lean), [`Convex/ClassA.lean`](FrozenCGMT/Convex/ClassA.lean), [`Convex/ClassB.lean`](FrozenCGMT/Convex/ClassB.lean), [`Convex/ClassBBlock.lean`](FrozenCGMT/Convex/ClassBBlock.lean) | `gs_principle_L2`, `galerkin_rate_H1`, `ben_ct`, `reg_ct`, `convex_a`, `convex_b`, `convex_b_block`, `convexGen_b_block` |
| Ridge cross-check & Marchenko–Pastur (`thm:ridge`, `prop:svd`, `prop:mp`) | [`Ridge/Action.lean`](FrozenCGMT/Ridge/Action.lean), [`Ridge/MPAS.lean`](FrozenCGMT/Ridge/MPAS.lean), [`Ridge/MPIdentLow.lean`](FrozenCGMT/Ridge/MPIdentLow.lean) | `ridge_concl`, `marchenko_pastur_ae`, `ridge_mp_all` |
| Classical Gordon auxiliary problem (`lem:psiold`, `lem:reduction`, `prop:gordon`) | [`Gaussian/GordonAux.lean`](FrozenCGMT/Gaussian/GordonAux.lean), [`Gaussian/GordonValue.lean`](FrozenCGMT/Gaussian/GordonValue.lean) | `gordon_reduction`, `prop_gordon` |

### Paper II — Matrix Gordon Inequality via Nested Gibbs Measures

See [docs/paper2.md](docs/paper2.md) for the complete claim-by-claim outline, coverage tables, and formulation notes.

| Paper II Claim | Lean Module | Key Theorems |
|---|---|---|
| Covariances & matrix Cauchy–Schwarz (`lem:cov`, `lem:mcs`) | [`Static/Cov.lean`](FrozenCGMT/Static/Cov.lean), [`Static/Shell.lean`](FrozenCGMT/Static/Shell.lean) | `lem_cov`, `mcs_sym`, `mcs_skew`, `abs_piSkew_le` |
| Independent landscapes and averaged bounds | [RandomLandscape](FrozenCGMT/Static/RandomLandscape.lean), [RandomBounds](FrozenCGMT/Static/RandomBounds.lean) | `random_interp`, `random_rsb`, `random_shell_bounds`, `random_scalar`, `random_offshell`, `random_intra` |
| Spacing density and random crossings | [SpacingDensity](FrozenCGMT/Static/SpacingDensity.lean), [RandomCrossing](FrozenCGMT/Static/RandomCrossing.lean), [SpacingCriterion](FrozenCGMT/Static/SpacingCriterion.lean) | `spacing_density_pos`, `random_conditional_tie`, `random_crossing`, `random_spacing`, `random_crossing_jitter`, `spacing_density_integrable`, `random_spacing_density_limit`, `spacing_criterion`, `spacing_vanishing` |
| Countable GG perturbation and Gram limits | [CountableGG](FrozenCGMT/Static/CountableGG.lean), [SyncLimit](FrozenCGMT/Static/SyncLimit.lean) | `otherField_sum`, `countable_gg`, `countable_gg_rate`, `sync_limit` |
| Two-level nested identity & scalar Gordon (`prop:rsb`, `thm:rsb`, `cor:rsb-gap`) | [`Static/Interp.lean`](FrozenCGMT/Static/Interp.lean), [`Static/RsbGauss.lean`](FrozenCGMT/Static/RsbGauss.lean), [`Static/RsbCases.lean`](FrozenCGMT/Static/RsbCases.lean) | `prop_rsb_shell`, `rsb_identity`, `thm_rsb`, `thm_rsb_k1`, `cor_rsb_gap` |
| Exact skew decomposition & intra-basin bound (`lem:skewdec`, `cor:intra`) | [`Static/SkewDec.lean`](FrozenCGMT/Static/SkewDec.lean), [`Static/RsbCases.lean`](FrozenCGMT/Static/RsbCases.lean) | `skewdec`, `skewdec_bound`, `cor_intra`, `cor_intra_int` |
| Signed interpolation and one-sided derivatives | [ReplicaIdentity](FrozenCGMT/Static/ReplicaIdentity.lean), [RandomBounds](FrozenCGMT/Static/RandomBounds.lean) | `random_interp_signed`, `random_interp_closed`, `random_replica_identity`, `random_shell_deriv`, `random_offshell_deriv` |
| Thermal bound and symmetric cross-Grams on compact sets | [RandomBounds](FrozenCGMT/Static/RandomBounds.lean), [CompactSymmetry](FrozenCGMT/Static/CompactSymmetry.lean) | `thermal_gap`, `symmetric_comparison` |
| Conditional basin bound (`thm:basins`) | [BasinRegimes](FrozenCGMT/Static/BasinRegimes.lean), [BasinShell](FrozenCGMT/Static/BasinShell.lean), [BasinPartition](FrozenCGMT/Static/BasinPartition.lean) | `Basins.partition_gap`, `Basins.partition_bound`, `Basins.laplace_spacing`, `Basins.basin_regimes`, `Basins.shell_basin_gap` |
| Three rotation wells (`thm:wells`) | [ThreeWells](FrozenCGMT/Static/ThreeWells.lean) | `ThreeWells.orbit_gap`, `ThreeWells.grid_orbit_gap`, `ThreeWells.coefficient_eq`, `ThreeWells.coefficient_pos`, `ThreeWells.three_well_gap`, `ThreeWells.grid_gap` |
| Level-crossing & jittered identities, spacing (`prop:crossing`, `rem:crossing-size`, `cor:spacing`) | [`Static/Crossing.lean`](FrozenCGMT/Static/Crossing.lean) | `prop_crossing`, `prop_crossing_jitter`, `cor_spacing` |
| Panchenko synchronization (`fact:sync`) | `ScalarGG`, [Duplication](FrozenCGMT/Static/Duplication.lean), [Ultra](FrozenCGMT/Static/Ultra.lean), [SyncOrder](FrozenCGMT/Static/SyncOrder.lean), [Synchronization](FrozenCGMT/Static/Synchronization.lean) | `Dup.duplicate`, `Dup.ultra_support`, `Sync.ordered`, `Static.syncFact` |
| GG identities & Panchenko symmetry (`lem:gg`, `lem:near`, `lem:tourn`, `thm:panchenko`) | [`Static/GGPert.lean`](FrozenCGMT/Static/GGPert.lean), [`Static/Near.lean`](FrozenCGMT/Static/Near.lean), [`Static/Tournament.lean`](FrozenCGMT/Static/Tournament.lean), [`Static/Panchenko.lean`](FrozenCGMT/Static/Panchenko.lean) | `lem_gg`, `lem_near`, `exists_transitive`, `thm_panchenko` |
| Asymptotic matrix Gordon on shells (`thm:mgordon`) | [`Static/MGordon.lean`](FrozenCGMT/Static/MGordon.lean), [`Static/MGordonQuant.lean`](FrozenCGMT/Static/MGordonQuant.lean), `Cascade/NoSyncCor` | `cor_gordon_nosync` with rate. `thm_mgordon` applies synchronization internally |
| Finite-`n` counterexample for `k ≥ 2` (`prop:counter`) | [`Static/Orbit.lean`](FrozenCGMT/Static/Orbit.lean), [`Static/Counter.lean`](FrozenCGMT/Static/Counter.lean) | `orbit_reduction`, `prop_counter`, `prop_counter_gap`, `prop_counter_k` |
| Off-shell asymptotic Gordon & identity (`thm:offshell`, `lem:offshell`) | [`Static/OffShell.lean`](FrozenCGMT/Static/OffShell.lean), [`Static/MaureyPisier.lean`](FrozenCGMT/Static/MaureyPisier.lean), [Separated](FrozenCGMT/Static/Separated.lean), [OffShellSup](FrozenCGMT/Static/OffShellSup.lean) | `offshell_sup`, `mgordon_net_bound`, `offshell_identity`, `thm_offshell_aniso`, `thm_offshell` |

### Paper III — The Limit of Non-Convex Gaussian Min–Max Problems

See [docs/paper3.md](docs/paper3.md) for the claim-by-claim map (Lean name, dependencies, file).

| Paper III Section | Lean Module | Key Theorems |
|---|---|---|
| Setting, Marchenko–Pastur rates (`lem:process`, `lem:mp`, `lem:mpinv`, `lem:rootrep`, `thm:twophase`) | [`Limit/Setting.lean`](FrozenCGMT/Limit/Setting.lean), [`Limit/MP.lean`](FrozenCGMT/Limit/MP.lean) | `lem_process`, `lem_mp`, `lem_mpinv`, `lem_rootrep`, `thm_twophase` (**proved**) |
| First moments and random codes (`prop:code`, `prop:fm`, `prop:rotinv`, `lem:radial`, `prop:remclass`) | [`Limit/Codes.lean`](FrozenCGMT/Limit/Codes.lean), [`Limit/PureCode.lean`](FrozenCGMT/Limit/PureCode.lean), [`Limit/Radial.lean`](FrozenCGMT/Limit/Radial.lean), [`Limit/RemClass.lean`](FrozenCGMT/Limit/RemClass.lean) | `prop_fm_finite`, `prop_fm`, `prop_rotinv_finite`, `prop_rotinv`, `prop_code`, `lem_radial`, `prop_remclass` (**all proved**) |
| Finite-size normalisation in the spectrum and replicas | [RatioRadial](FrozenCGMT/Limit/RatioRadial.lean), [RatioPair](FrozenCGMT/Limit/RatioPair.lean), [RatioRoot](FrozenCGMT/Limit/RatioRoot.lean), [RatioAux](FrozenCGMT/Limit/RatioAux.lean) | `qradial_ratio`, `ranktwo_ratio`, `ranktwo_ratio_extended`, `rootcond_ratio`, `Replica.auxiliary_pair_ratio` |
| Free energy on the closed domain | [ClosedDeriv](FrozenCGMT/Limit/ClosedDeriv.lean) | `prop_deriv_closed`, `prop_deriv_C1` |
| Revised characteristic, code sizes and pure angular rate | [Level](FrozenCGMT/Limit/Level.lean), [Paper3Scope](FrozenCGMT/Limit/Paper3Scope.lean) | `characteristic_ac_iff`, `char_boundary`, `prop_fixedcode_b_sizes`, `pure_spectral_rate` |
| Second moments (`thm:secmom`, `cor:secmom`, `cor:restricted`, `prop:fixedcode`) | [`Limit/SecMom.lean`](FrozenCGMT/Limit/SecMom.lean) | `thm_secmom`, `cor_secmom`, `cor_secmompos`, `cor_restricted_finite`, `cor_restricted`, `prop_fixedcode_a`, `prop_fixedcode_b` (**proved**) |
| Conditioning on the spectrum (`lem:qradial` … `thm:spread`) | [`Limit/Spectral.lean`](FrozenCGMT/Limit/Spectral.lean), [`Limit/SpecLaw.lean`](FrozenCGMT/Limit/SpecLaw.lean), [`Limit/QRadial.lean`](FrozenCGMT/Limit/QRadial.lean), [`Limit/RemClassQ.lean`](FrozenCGMT/Limit/RemClassQ.lean), [`Limit/AllCodes.lean`](FrozenCGMT/Limit/AllCodes.lean), [`Limit/Spread.lean`](FrozenCGMT/Limit/Spread.lean), [`Limit/Haar.lean`](FrozenCGMT/Limit/Haar.lean), [`Limit/SpectralIII.lean`](FrozenCGMT/Limit/SpectralIII.lean), [`Limit/HaarConc.lean`](FrozenCGMT/Limit/HaarConc.lean), [`Limit/SpectralI.lean`](FrozenCGMT/Limit/SpectralI.lean), [`Limit/RankTwo.lean`](FrozenCGMT/Limit/RankTwo.lean), [`SpectralChoice`](FrozenCGMT/Limit/SpectralChoice.lean), [`SpectralModel`](FrozenCGMT/Limit/SpectralModel.lean), [`RankExtended`](FrozenCGMT/Limit/RankExtended.lean) | `lem_qradial`, `prop_remclassq`, `prop_allcodes_a/cube/b`, `lem_pairangle`, `thm_spread`, `thm_spread_random`, `thm_spectral_i` (bound with `n + p`), `thm_spectral_ii`, `thm_spectral_iii`, `spectral_product`, `spectral_polar`, `gaussian_svd`, `ranktwo_extended`, `lem_ranktwo` (**proved**; Haar existence `exists_isHaarO/SO`, coset concentration `cosetHaar_mgf`; `lem_ranktwo` by a joint tilt of a Gram–Schmidt Gaussian pair); `cor_spectral`, … |
| Edge and planted bounds (`thm:edgeub`, `prop:plantedub`) | [`Planted`](FrozenCGMT/Limit/Planted.lean), [`ResidualLaw`](FrozenCGMT/Limit/ResidualLaw.lean), [`ResidualCount`](FrozenCGMT/Limit/ResidualCount.lean), [`ResidualTp`](FrozenCGMT/Limit/ResidualTp.lean), [`PlantedRandom`](FrozenCGMT/Limit/PlantedRandom.lean) | `thm_edgeub`, `prop_plantedub`, `Planted.mask_law`, `Planted.count_rate`, `Planted.residual_tp`, `Planted.random_upper` |
| Hypercube (`thm:cubelm`, `lem:lifted1`, `prop:cubelift`, `prop:cube1rsb`, `prop:cubesm`) | [`Limit/Cube.lean`](FrozenCGMT/Limit/Cube.lean), [`Limit/CubeLM.lean`](FrozenCGMT/Limit/CubeLM.lean) | `lem_lifted1`, `prop_cubelift`, `prop_cube1rsb`, `thm_cubelm`, `prop_cubesm` ([`Limit/CubeSM.lean`](FrozenCGMT/Limit/CubeSM.lean)) |
| [Perceptron truncation and zero-margin saddle](docs/paper3.md#zero-margin-perceptron) | [PercPressure](FrozenCGMT/Limit/PercPressure.lean), [PercExist](FrozenCGMT/Limit/PercExist.lean), [PercSaddle](FrozenCGMT/Limit/PercSaddle.lean) | `bounded_to_value`, `existsUnique_saddle`, `Saddle.minimum`, `Saddle.threshold` |
| Ising perceptron (`prop:frozenkm`, `lem:frozenred`, `cor:frozencap`, `prop:percval`) | [`Limit/Perceptron.lean`](FrozenCGMT/Limit/Perceptron.lean) | `prop_frozenkm`, `lem_frozenred`, `cor_frozencap`, `prop_percval` (**proved**) |
| Transport identity and inner positivity (`lem:interp` … `prop:cone`) | [`Limit/Transport.lean`](FrozenCGMT/Limit/Transport.lean), `Cascade/SymPathNS`, `Cascade/NoSyncCor` | `prop_deriv`, `thm_path`, `thm_char`, `prop_fourpoint`, `thm_sympath_nosync`, `cor_kbounds_nosync_selected`, `cor_kbounds_nosync_hull` |
| Hierarchical identity with `X` shared (`thm:hierid` … `prop:rootcond`) | [`Limit/Hier.lean`](FrozenCGMT/Limit/Hier.lean), [`Limit/HierRec.lean`](FrozenCGMT/Limit/HierRec.lean), [`Limit/HierAlg.lean`](FrozenCGMT/Limit/HierAlg.lean), [`Limit/HierId.lean`](FrozenCGMT/Limit/HierId.lean), [`Limit/HierSupInf.lean`](FrozenCGMT/Limit/HierSupInf.lean), [`Limit/HierLim.lean`](FrozenCGMT/Limit/HierLim.lean), [`Limit/HierGen.lean`](FrozenCGMT/Limit/HierGen.lean), [`Limit/HierAd.lean`](FrozenCGMT/Limit/HierAd.lean), [`HierTree`](FrozenCGMT/Limit/HierTree.lean), [`HierLandscape`](FrozenCGMT/Limit/HierLandscape.lean), [`HierZero`](FrozenCGMT/Limit/HierZero.lean) | `thm_hierid_random`, `prop_hierad_random`, `lem_hiercode_closed`, `thm_hiersupinf_closed`, `thm_hierid`, `cor_hierub`, `prop_hierend`, `cor_hierend`, `thm_hiersupinf`, `thm_hiersupinf_lim`, `lem_frozen_a`, `lem_frozen_b`, `prop_hierad`, `prop_rootcond_a`, [`prop_rootcond_b_gaussian`](FrozenCGMT/Limit/EdgeEndpoints.lean) (**proved**); `lem_hiercode` ([`Limit/HierCodeFin.lean`](FrozenCGMT/Limit/HierCodeFin.lean)), `prop_hiercoupled` ([`Limit/HierCoup.lean`](FrozenCGMT/Limit/HierCoup.lean)), `cor_hiersign` ([`Limit/HierSign.lean`](FrozenCGMT/Limit/HierSign.lean)), `cor_hierad`, `Adaptive.exists_path`, `cor_hierad_exists` ([`Limit/HierAdUp.lean`](FrozenCGMT/Limit/HierAdUp.lean)) |
| Two selected replicas (`prop:jointrep`, `prop:auxrep`) | [Replica](FrozenCGMT/Limit/Replica.lean), [JointReplica](FrozenCGMT/Limit/JointReplica.lean), [ReplicaSelection](FrozenCGMT/Limit/ReplicaSelection.lean), [ReplicaLimit](FrozenCGMT/Limit/ReplicaLimit.lean) | `Replica.prop_jointrep`, `collision_vanish`, `signed_tests`, `endpoint_limit`, `auxiliary_limit` under the [conditional law and selection hypotheses](docs/paper3.md#joint-replicas) |
| Original collision probability | [ReplicaEnsemble](FrozenCGMT/Limit/ReplicaEnsemble.lean), [ReplicaRadius](FrozenCGMT/Limit/ReplicaRadius.lean), [ReplicaRecord](FrozenCGMT/Limit/ReplicaRecord.lean), [ReplicaSite](FrozenCGMT/Limit/ReplicaSite.lean), [ReplicaConditional](FrozenCGMT/Limit/ReplicaConditional.lean), [ReplicaAverage](FrozenCGMT/Limit/ReplicaAverage.lean) | `Replica.orig_limit` averages the fixed-matrix limit for the i.i.d. spherical code over `Xlaw` under the [good-set hypotheses](docs/paper3.md#joint-replicas). |
| Auxiliary cascade | [ReplicaMarks](FrozenCGMT/Limit/ReplicaMarks.lean), [ReplicaOuter](FrozenCGMT/Limit/ReplicaOuter.lean), [ReplicaOuterLimit](FrozenCGMT/Limit/ReplicaOuterLimit.lean) | `Replica.distinct_marks`, `Outer.cascade_pair`, `Outer.selected_index`, `Outer.outer_limit` prove the tilted pair identity and conditional Gaussian index bounds. |
| Original off-diagonal law and energy localisation | [ReplicaSigned](FrozenCGMT/Limit/ReplicaSigned.lean), [ReplicaEnergy](FrozenCGMT/Limit/ReplicaEnergy.lean), [ReplicaBand](FrozenCGMT/Limit/ReplicaBand.lean), [ReplicaSpectral](FrozenCGMT/Limit/ReplicaSpectral.lean), [ReplicaEdge](FrozenCGMT/Limit/ReplicaEdge.lean) | `Replica.selected_energy`, `shrinking_window` and `original_edge_limits` prove energy localisation and both original limits under spectral hypotheses. |
| Auxiliary Gaussian marks and concentration | [ReplicaPhysical](FrozenCGMT/Limit/ReplicaPhysical.lean), [ReplicaCaps](FrozenCGMT/Limit/ReplicaCaps.lean), [ReplicaFree](FrozenCGMT/Limit/ReplicaFree.lean), [ReplicaGood](FrozenCGMT/Limit/ReplicaGood.lean), [ReplicaOptimal](FrozenCGMT/Limit/ReplicaOptimal.lean), [ReplicaConditioned](FrozenCGMT/Limit/ReplicaConditioned.lean) | `Replica.gaussian_conditioned`, `sampled_right` and `auxiliary_optimal` give the conditional law and both concentration estimates. See the [proof index](docs/paper3.md#joint-replicas) for all intermediate modules. |
| Gaussian edge, unconditional results (10.15) | [EdgeSimple](FrozenCGMT/Limit/EdgeSimple.lean), [EdgeDensity](FrozenCGMT/Limit/EdgeDensity.lean), [EdgeResolvent](FrozenCGMT/Limit/EdgeResolvent.lean) | `simple_dW_ae` proves simple spectrum almost surely for n ≥ p > 0. `edgeStieltjes_lower` gives the lower tail of (E2) directly from the global spectral law and bottom convergence. |
| Direct Gaussian count (10.15) | [EdgeLoop](FrozenCGMT/Limit/EdgeLoop.lean), [EdgeBarrier](FrozenCGMT/Limit/EdgeBarrier.lean), [EdgeGrid](FrozenCGMT/Limit/EdgeGrid.lean), [EdgeFixed](FrozenCGMT/Limit/EdgeFixed.lean), [EdgeUniform](FrozenCGMT/Limit/EdgeUniform.lean) | `Edge.gaussian_sparse` proves the uniform K p t^(6/5) bound on the number of other eigenvalues within t of the minimum. `Edge.gaussian_inputs` proves `EdgeGap` and `EdgeStieltjes` from α > 1 and `Sizes`. |
| Gaussian edge reductions (10.15) | [EdgeCrowding](FrozenCGMT/Limit/EdgeCrowding.lean), [EdgeInputs](FrozenCGMT/Limit/EdgeInputs.lean), [EdgeRanks](FrozenCGMT/Limit/EdgeRanks.lean), [EdgeSpacing](FrozenCGMT/Limit/EdgeSpacing.lean), [EdgeClassical](FrozenCGMT/Limit/EdgeClassical.lean), [EdgeRigidity](FrozenCGMT/Limit/EdgeRigidity.lean) | `SparseEdge.inputs` gives both conclusions from a single local count. `PositiveSpacingLimit.gap` and `edge_inputs` connect the cited estimates to (E1) and (E2). See the [proof details](docs/paper3.md#edge-estimates). |
| Original random ensemble (10.15) | [ReplicaTypical](FrozenCGMT/Limit/ReplicaTypical.lean), [ReplicaSets](FrozenCGMT/Limit/ReplicaSets.lean), [ReplicaPaths](FrozenCGMT/Limit/ReplicaPaths.lean), [ReplicaOriginal](FrozenCGMT/Limit/ReplicaOriginal.lean), [ReplicaEndpoint](FrozenCGMT/Limit/ReplicaEndpoint.lean) | [EdgeEndpoints](FrozenCGMT/Limit/EdgeEndpoints.lean) gives `Replica.original_pair_gaussian` and `iterated_endpoint_gaussian` for the collision, conditional test and iterated remainder limits without spectral hypotheses. |
| Conditional weak convergence (10.15) | [ReplicaLaw](FrozenCGMT/Limit/ReplicaLaw.lean), [ReplicaWeak](FrozenCGMT/Limit/ReplicaWeak.lean) | `Replica.original_weak_gaussian` proves weak convergence in `ProbabilityMeasure (ℝ × ℝ)` along all sequences satisfying `Sizes`. The collision and iterated limits have the same dimension generality. |
| Auxiliary random ensemble (10.16) | [ReplicaRoots](FrozenCGMT/Limit/ReplicaRoots.lean), [ReplicaLeftRoot](FrozenCGMT/Limit/ReplicaLeftRoot.lean), [ReplicaRightRoot](FrozenCGMT/Limit/ReplicaRightRoot.lean), [ReplicaRotate](FrozenCGMT/Limit/ReplicaRotate.lean), [ReplicaOuterRotate](FrozenCGMT/Limit/ReplicaOuterRotate.lean), [ReplicaRawLeaves](FrozenCGMT/Limit/ReplicaRawLeaves.lean), [ReplicaBlock](FrozenCGMT/Limit/ReplicaBlock.lean), [ReplicaAuxiliary](FrozenCGMT/Limit/ReplicaAuxiliary.lean) | `Replica.raw_conditioned`, `block_formula`, `joint_formula` and `auxiliary_pair` give the distinct-block law and convergence of both overlaps with vanishing repeated-index probability after averaging over the roots and code. |
| Hard leaf minimisers (10.16) | [ReplicaWinner](FrozenCGMT/Limit/ReplicaWinner.lean), [ReplicaHardIndex](FrozenCGMT/Limit/ReplicaHardIndex.lean), [ReplicaHardRoot](FrozenCGMT/Limit/ReplicaHardRoot.lean), [ReplicaHardLeaves](FrozenCGMT/Limit/ReplicaHardLeaves.lean), [ReplicaHardBlock](FrozenCGMT/Limit/ReplicaHardBlock.lean), [ReplicaHardLimit](FrozenCGMT/Limit/ReplicaHardLimit.lean) | `Replica.hard_conditioned`, `hard_block_formula`, `hard_joint_formula` and `hard_auxiliary_pair` prove the distinct-block limit with the least winning index, including vanishing collisions. |

### Paper IV — Positional and Semantic Learning in Dot-Product Attention

See [docs/paper4.md](docs/paper4.md) for the claim-by-claim map and the proof routes.

| Paper IV Claim | Lean Module | Key Theorems |
|---|---|---|
| Model and reduction to token fields (`def:model`, `lem:gram`) | [`Attention/Model.lean`](FrozenCGMT/Attention/Model.lean) | `lem_gram` (**proved**) |
| Gordon potential and lower bound (`def:potential`, `thm:lb`) | [`Attention/Potential.lean`](FrozenCGMT/Attention/Potential.lean), [`Attention/LowerBound.lean`](FrozenCGMT/Attention/LowerBound.lean), [`Attention/Uncond.lean`](FrozenCGMT/Attention/Uncond.lean) | `thm_lb` |
| State evolution, selection and exact shells | [SEUnique](FrozenCGMT/Attention/SEUnique.lean), [ProxSelect](FrozenCGMT/Attention/ProxSelect.lean), [ExactShell](FrozenCGMT/Attention/ExactShell.lean) | `isSE_unique`, `isSEk_unique`, `proxSel_exists`, `exact_shell_u` |
| Upper bounds and phase statements (`prop:explicit`, `lem:rotinv`, `prop:linub`, `cor:uncond`, `cor:localise`) | [`Attention/Upper.lean`](FrozenCGMT/Attention/Upper.lean), [`Attention/RotInv.lean`](FrozenCGMT/Attention/RotInv.lean), [`Attention/LinUB.lean`](FrozenCGMT/Attention/LinUB.lean), [`Attention/Uncond.lean`](FrozenCGMT/Attention/Uncond.lean) | `prop_explicit`, `lem_rotinv`, `prop_linub`, `cor_uncond`, `cor_uncond_abc`, `cor_uncond_full`, `cor_localise_pos`, `cor_localise_sem` |
| GAMP upper bound by exploration (`def:softprox`, `lem:explore`, `prop:ach`, `lem:segram`, `prop:ampub`) | [`Attention/Amp.lean`](FrozenCGMT/Attention/Amp.lean), [`Attention/Explore.lean`](FrozenCGMT/Attention/Explore.lean), [`Attention/SEGram.lean`](FrozenCGMT/Attention/SEGram.lean), [`Attention/AchGen.lean`](FrozenCGMT/Attention/AchGen.lean), [`Attention/AmpUB.lean`](FrozenCGMT/Attention/AmpUB.lean) | `softProx_adm`, `prop_ampub`, `prop_ampub_bdd` |
| Fixed points and achievability (`lem:se-fixed`, `prop:amp`) | [`Attention/SEFixed.lean`](FrozenCGMT/Attention/SEFixed.lean) | `lem_se_fixed`, `prop_amp` |
| Jumps and failure of two-time convergence (`lem:jump`, `prop:noconv`, `cor:noconv`) | [`Attention/Jump.lean`](FrozenCGMT/Attention/Jump.lean) | `lem_jump_a`–`d`, `prop_noconv_a`–`b`, `cor_noconv` |
| Limit under hypotheses (`hyp:branch`, `hyp:conv`, `thm:limit`) | [`Attention/Limit.lean`](FrozenCGMT/Attention/Limit.lean), [`Attention/LimitThm.lean`](FrozenCGMT/Attention/LimitThm.lean) | `HypBranch`, `HypConv` (definitions), `thm_limit_a`, `thm_limit` |
| Off-shell matrix Gordon with outer variables not meeting `X` (`lem:offshell-u`) | [`Attention/EmbedU.lean`](FrozenCGMT/Attention/EmbedU.lean), [`Attention/OffShellU.lean`](FrozenCGMT/Attention/OffShellU.lean) | `lem_offshell_u` |
| `k` columns (`def:general`, `def:potentialk`, `thm:lbk`, `lem:rotinvk`, `prop:linubk`, `prop:ampubk`) | [`Attention/General.lean`](FrozenCGMT/Attention/General.lean), [`Attention/KLocalThm.lean`](FrozenCGMT/Attention/KLocalThm.lean), [`Attention/LowerBoundK.lean`](FrozenCGMT/Attention/LowerBoundK.lean), [`Attention/RotInv.lean`](FrozenCGMT/Attention/RotInv.lean), [`Attention/LinUB.lean`](FrozenCGMT/Attention/LinUB.lean), [`Attention/AmpK.lean`](FrozenCGMT/Attention/AmpK.lean), [`Attention/SoftK.lean`](FrozenCGMT/Attention/SoftK.lean) | `thm_lbk`, `lem_rotinvk`, `prop_linubk`, `prop_ampubk`, `softProxK_adm` |

### Paper V — Upper Bounds for Non-Convex Gaussian Min–Max Problems

See the [review of the revised assumptions](docs/paper5-scope.md) and [docs/paper5.md](docs/paper5.md) for the statement audit, claim map and proofs of synchronization, convexity and state evolution.

| Paper V Claim | Lean Module | Statements |
|---|---|---|
| Quantifiers, constants, rescaling and bounded replica tests | [PaperClaims](FrozenCGMT/Cascade/PaperClaims.lean), [ReplicaExtension](FrozenCGMT/Cascade/ReplicaExtension.lean), `NoSyncCor`, `LogConc`, `ConcMain`, `LogZ` | `lem_finsync_prefix`, `typeAllB_explicit`, `lem_typemod_uniform`, `cor_matrix_compact_two_scaled`, `lem_functionals_b_extension`, `cor_kbounds_nosync_selected`, `lem_logconc_a_lipschitz`, `thm_conc_k_explicit`, `lem_logZ_explicit` |
| Ruelle cascades, `fact:sync` (`eq:ruelle`, `lem:cascade`, `lem:logZ`) | [`Cascade/Ruelle.lean`](FrozenCGMT/Cascade/Ruelle.lean), [`Cascade/Poisson.lean`](FrozenCGMT/Cascade/Poisson.lean), [`Cascade/TreeLaw.lean`](FrozenCGMT/Cascade/TreeLaw.lean), [`Cascade/RuelleProof.lean`](FrozenCGMT/Cascade/RuelleProof.lean), [`Cascade/LogZ.lean`](FrozenCGMT/Cascade/LogZ.lean), [`Cascade/CascadeDer.lean`](FrozenCGMT/Cascade/CascadeDer.lean), [`Cascade/CascadeTower.lean`](FrozenCGMT/Cascade/CascadeTower.lean), [`Cascade/CascadeLaw.lean`](FrozenCGMT/Cascade/CascadeLaw.lean) | `ruelle_log`, `lem_logZ`, `oneB_eq_repE`, `lem_cascade_i`, `lem_cascade_ii` (all **proved**); [Positivity](FrozenCGMT/Cascade/Positivity.lean), `posFact`, `syncPos_iff_syncFact`, `syncPos` |
| Soft minimum, cascade functional, states (`lem:exchange`, `eq:split`, `lem:cascade`) | [`Cascade/Setting.lean`](FrozenCGMT/Cascade/Setting.lean) | `lem_exchange`, `lem_exchange_lim`, `eq_split`, `lem_cascade_iii`, `lem_cascade_iv` (**proved**, with the tools of [`RecLip.lean`](FrozenCGMT/Cascade/RecLip.lean), [`RecAvg.lean`](FrozenCGMT/Cascade/RecAvg.lean), [`RecCont.lean`](FrozenCGMT/Cascade/RecCont.lean)) |
| Interpolation, vanishing skew overlaps (`lem:sumrule`, `lem:onesided`, `lem:skew_vanish`) | [`Cascade/Interp.lean`](FrozenCGMT/Cascade/Interp.lean) | `lem_sumrule_a`, `lem_sumrule_b`, `lem_onesided` (**proved**, with the tools of [`RecDer.lean`](FrozenCGMT/Cascade/RecDer.lean), [`RecIbp.lean`](FrozenCGMT/Cascade/RecIbp.lean), [`GaussDer.lean`](FrozenCGMT/Cascade/GaussDer.lean), [`StateDer.lean`](FrozenCGMT/Cascade/StateDer.lean), [`PathInt.lean`](FrozenCGMT/Cascade/PathInt.lean)); [`lem_skew_vanish_general`](FrozenCGMT/Cascade/SkewGeneral.lean) for measurable data, `lem_skew_vanish` (**proved**, in [`Cascade/SkewVanish.lean`](FrozenCGMT/Cascade/SkewVanish.lean), with [`Cascade/Skew.lean`](FrozenCGMT/Cascade/Skew.lean)), `lem_skew_vanish_theta` (**proved**, in [`Cascade/SkewTheta.lean`](FrozenCGMT/Cascade/SkewTheta.lean)) |
| Matrix comparison without synchronization (`lem:compact_shells`, `thm:sympath_nosync`, `cor:gordon_nosync`, `cor:kbounds_nosync`) | [`Cascade/NoSync.lean`](FrozenCGMT/Cascade/NoSync.lean) | `lem_compact_shells_a`, `lem_compact_shells_b` (both **proved**, in `Cascade/Shells.lean`), `thm_sympath_nosync` (**proved**, in [`Cascade/SymPathNS.lean`](FrozenCGMT/Cascade/SymPathNS.lean)), `cor_gordon_nosync`, `cor_kbounds_nosync`, `cor_kbounds_nosync_hull` (**proved**, in [`Cascade/NoSyncCor.lean`](FrozenCGMT/Cascade/NoSyncCor.lean)) |
| High temperature and Hamilton–Jacobi slices | `ConcMain`, `StiefelConv`, `HighTA`, `HighTCube`, `HJSliceAMain`, `HJSliceB` | `thm_upper_brouwer_a`–`_c`, `upper_approx`, `thm_conc_k`, `lem_logconc`, `prop_stiefel_cvx_a`, `_b`, `thm_highT_a`, `_b`, `lem_typemod`, `thm_matrix_hj_slice_a`, `_b` |
| Lower bound at every temperature (`lem:finsync`, `lem:ggibp`, `lem:contactgg`, `thm:lowerall_k`) | `FinSync`, `GGIbpMain`, `ContactC`, `LowerAll` | `lem_finsync`, `lem_ggibp`, `lem_contactgg`, `thm_lowerall_k`, `thm_lowerall_k_unif` |
| One-body functionals at fixed type (`lem:functionals`, `lem:gtype`, `lem:usc`) | [`Cascade/Types.lean`](FrozenCGMT/Cascade/Types.lean) | `lem_functionals_a_psi`, `lem_functionals_a_in` (**proved**, in [`Cascade/TinQuadLip.lean`](FrozenCGMT/Cascade/TinQuadLip.lean), with [`Cascade/TinExt.lean`](FrozenCGMT/Cascade/TinExt.lean), [`Cascade/TinLip.lean`](FrozenCGMT/Cascade/TinLip.lean)), `lem_functionals_b`/`c`, `lem_gtype_a`–`c`, `lem_usc` (**proved**, in [`Cascade/Usc.lean`](FrozenCGMT/Cascade/Usc.lean), with Helly's selection theorem in [`Cascade/Helly.lean`](FrozenCGMT/Cascade/Helly.lean)) |
| Fixed-type convexity for at most two points | [FixedSingleton](FrozenCGMT/Cascade/FixedSingleton.lean), [FixedLaw](FrozenCGMT/Cascade/FixedLaw.lean) | `FixedLaw.single_value`, `small_alphabet`. For any finite alphabet, `change_law` gives the entropy shift and `of_variation` reduces convexity to strict grids. |
| Steps towards general fixed-type convexity | [SoftmaxCurvature](FrozenCGMT/Cascade/SoftmaxCurvature.lean), [FixedLawGaussian](FrozenCGMT/Cascade/FixedLawGaussian.lean), [WeightedGap](FrozenCGMT/Cascade/WeightedGap.lean), [LeafCorrection](FrozenCGMT/Cascade/LeafCorrection.lean), [FixedLawLimit](FrozenCGMT/Cascade/FixedLawLimit.lean), [FixedLawFields](FrozenCGMT/Cascade/FixedLawFields.lean) | `FixedLaw.curvature_bound`, `acceleration`, `weighted_gap`, `expected_leaf`, `secondTest_of_operator`, `of_pointwise`. The [operator and approximation hypotheses](docs/paper5-scope.md#fixed-type-convexity) remain to be verified. |
| Product sets, two-point sets and Gram shells | `TypeAllA`, [TypeAllB](FrozenCGMT/Cascade/TypeAllB.lean), `ProductCor`, `TwoPoint`, `TwoPointConvex`, `NucRed`, `TinQuadK` | `thm_matrix_typeall_a`–`_c`, `cor_statbound`, `lem_twopoint_k`, `cor_matrix_compact_*`, `lem_nuc_red_a`, `_b`, `lem_tinquad_k`, `cor_matrix_gramshell_*` |
| Cavity argument and approximation of losses | `HuberIn`, `CavRowC`, `CavF`, `CavJ`, `CavG`, `CavLimit`, `CavUpper`, `CavLip`, `CavTrunc`, `TypeAllB` | `lem_huber`, `Cav.row_conc`, `Cav.eCI_of_epsO`, `Cav.main_inc`, `Cav.cav_limit_c`, `Cav.stationary_limit`, `Cav.smooth_upper`, `Cav.typeAllB_lip`, `Cav.typeAllB_quad` |
| Hypercube limit and AMP bound (`thm:cubelimit`, `lem:ampse`, `prop:ampcube`) | [CubeLimThm](FrozenCGMT/Cascade/CubeLimThm.lean), `AmpGaussian`, `AmpOpNorm`, `AmpSE`, `AmpCube` | `thm_cubelimit`, `lem_ampse`, `prop_ampcube` |
| Fixed-type Ising convexity at every interior mean and hypercube convexity | `CubeLimThm`, [IsingConvex](FrozenCGMT/Cascade/IsingConvex.lean), [IsingMinimum](FrozenCGMT/Cascade/IsingMinimum.lean), [IsingAligned](FrozenCGMT/Cascade/IsingAligned.lean), `IsingTail`, `IsingDensity` | `Ising.Spread.matched`, `Ising.callOrder`, `Ising.offDiagonal`, `bmConvFact`, `cubeConvFact` |
| Fixed-type Ising convexity on constant paths | [IsingBase](FrozenCGMT/Cascade/IsingBase.lean) | `Ising.crossing`, `Ising.opt_mean`, `Ising.shift_zero`, `Ising.constant_convex` |
| Continuity and both orientations of the level comparison from the earlier-level case | [IsingRectangle](FrozenCGMT/Cascade/IsingRectangle.lean), [IsingLimit](FrozenCGMT/Cascade/IsingLimit.lean) | `Ising.level_limit`, `Ising.Earlier.offDiagonal`, `bmConvFact_of_earlier` |
| Off-diagonal comparison whenever either index is zero, at every depth | [IsingRoot](FrozenCGMT/Cascade/IsingRoot.lean), [IsingDual](FrozenCGMT/Cascade/IsingDual.lean) | `Ising.field_spread`, `Ising.root_earlier`, `Ising.root_controls`, `bmConvFact_of_interior` |
| Reduction of the interior comparison to a scalar positive-part inequality | [IsingCalls](FrozenCGMT/Cascade/IsingCalls.lean), [IsingStep](FrozenCGMT/Cascade/IsingStep.lean), `IsingInverse`, `IsingSuffix` | `Ising.Curve.deriv_L`, `Ising.StepOrder.earlier`, `Ising.Above.compare`, `bmConvFact_of_callOrder` |
| Uniform shifts at every level of a finite Ising cascade | [IsingShift](FrozenCGMT/Cascade/IsingShift.lean), `IsingCurve`, `IsingTree`, `IsingGaussian`, `IsingKernel`, `IsingShape` | `Ising.shift`, `bmConvFact_of_offDiagonal` |
| Fixed-type Ising convexity reductions | [IsingVariation](FrozenCGMT/Cascade/IsingVariation.lean), [IsingLevels](FrozenCGMT/Cascade/IsingLevels.lean), [IsingClip](FrozenCGMT/Cascade/IsingClip.lean), [IsingComparison](FrozenCGMT/Cascade/IsingComparison.lean) | `bmConvFact_of_shift_offDiagonal`, `bmConvFact_of_localVariation` |
| AMP state evolution with arbitrary dependence across sizes | [StateEvolution](FrozenCGMT/AMP/StateEvolution.lean), `Coupling`, `Samples`, `Iteration`, `Normalized`, `Stability`, `RowLimit` | `Cascade.ampSEFact : AmpSEFact` |
| Two-sided Gaussian exploration, triangular projections and Gaussian integration by parts for AMP | [ExploreBoth](FrozenCGMT/AMP/ExploreBoth.lean), [BothFields](FrozenCGMT/AMP/BothFields.lean), [Stein](FrozenCGMT/AMP/Stein.lean) | `AMP.exploreBoth`, `AMP.factor_exists`, `AMP.both_fields`, `AMP.stein` |
| Gaussian histories, empirical covariances and both Onsager coefficients | [History](FrozenCGMT/AMP/History.lean), [RowGram](FrozenCGMT/AMP/RowGram.lean) | `AMP.prefix_stein`, `AMP.Sample.messages`, `AMP.Sample.crossY`, `AMP.Sample.crossU` |
| Complete convergence of row averages and transfer to almost sure empirical convergence | [Complete](FrozenCGMT/AMP/Complete.lean), [Empirical](FrozenCGMT/AMP/Empirical.lean) | `AMP.rows`, `AMP.transfer_rows` |

### What is not formalised for Paper V

The proofs apply synchronization, positivity, Ising convexity and state evolution internally. For example, `Cascade.thm_cubelimit` takes only the hypothesis `0 < α`. The new bounds retain the stated witness and overlap conditions. For general finite alphabets the manuscript applies Theorem 1.1 of [Boursier, Chen, Ho, Issa and Mourrat](https://arxiv.org/pdf/2610.18744v2). For three or more points Lean still requires `HypCtype`. The [missing steps](docs/paper5-scope.md#fixed-type-convexity) include the weighted inequality for the cascade and the finite approximation of its pressure. The support reduction concerns positive temperature. The theorem audit excludes the five remarks listed in the claim map, numerical experiments and open problems. Numerical AMP and cascade estimates do not certify an interval for the limit. The extension for raw tree-index tests is per grid. Such tests need not be invariant under refinement.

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
│   └── paper5.md              # Claim map and formulation notes for Paper V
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
    └── Cascade/               # Paper V,  shared cascades, matrix comparison, high temperature, product sets, cavity, hypercube
```
