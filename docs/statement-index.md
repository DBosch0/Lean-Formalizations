# Manuscript and Lean declaration index

[Papers I–V, scripts and results](https://github.com/DBosch0/Papers)

See the [final audit](final-audit.md) for the original 187 statements. The [revised Paper III claim map](paper3.md#claim-by-claim) adds five lettered summaries, the general random-code proposition and the weighted cross-overlap definition to this index. This label index also includes a Paper II remark. Each manuscript label links to the relevant PDF page. The link title records the TeX line for local checks. Each row also links to a checked Lean declaration. For multipart results the link may cover just one component. The paper maps give the other components. An entry here does not certify equivalence.

## Paper I

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:structure`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=10 "TeX line 270") | [`gram_blocks`](../GaussianComparison/Structure.lean#L53) | [Details](paper1.md#L61) |
| [`lem:stein`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=14 "TeX line 505") | [`sylvester_existsUnique`](../GaussianComparison/Sylvester.lean#L79) | [Details](paper1.md#L95) |
| [`lem:signs`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=15 "TeX line 546") | [`inv_minBlock_pos`](../GaussianComparison/BlockDefinite.lean#L105) | [Details](paper1.md#L55) |
| [`prop:fp-exist`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=15 "TeX line 583") | [`fp_exist_rows`](../GaussianComparison/Frozen/FPExist.lean#L1447) | [Details](paper1.md#L102) |
| [`lem:B`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=17 "TeX line 646") | [`block_norm_ge`](../GaussianComparison/BlockDefinite.lean#L68) | [Details](paper1.md#L51) |
| [`thm:blockdef`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=17 "TeX line 686") | [`saddle_existsUnique`](../GaussianComparison/SaddleSmooth.lean#L45) | [Details](paper1.md#L54) |
| [`thm:main`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=18 "TeX line 721") | [`mean_ent_ann`](../GaussianComparison/General/AnnealedGaps.lean#L84) | [Details](paper1.md#L142) |
| [`cor:rowlaw`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=18 "TeX line 736") | [`joint_rowlaw_L`](../GaussianComparison/Frozen/RowJoint.lean#L397) | [Details](paper1.md#L151) |
| [`cor:fp-unique`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=19 "TeX line 769") | [`fp_unique`](../GaussianComparison/FixedPoint.lean#L23) | [Details](paper1.md#L98) |
| [`thm:obs`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=19 "TeX line 801") | [`obs_paper_moments`](../GaussianComparison/Annealed/InstancesGen.lean#L123) | [Details](paper1.md#L167) |
| [`cor:obs-smooth`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=20 "TeX line 818") | [`obs_smooth_paper_block`](../GaussianComparison/Annealed/BlockES.lean#L1779) | [Details](paper1.md#L167) |
| [`thm:obs-w2`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=21 "TeX line 862") | [`seq_joint_w2`](../GaussianComparison/W2/JointW2.lean#L223) | [Details](paper1.md#L183) |
| [`cor:chaos`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=21 "TeX line 889") | [`seq_chaosJLR_quadratic`](../GaussianComparison/W2/JointQuadratic.lean#L101) | [Details](paper1.md#L193) |
| [`lem:deriv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=23 "TeX line 991") | [`saddle_contDiff`](../GaussianComparison/SaddleSmooth.lean#L68) | [Details](paper1.md#L54) |
| [`prop:V`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=24 "TeX line 1020") | [`prop_V`](../GaussianComparison/Frozen/V.lean#L231) | [Details](paper1.md#L111) |
| [`prop:O1`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=24 "TeX line 1035") | [`prop_O1`](../GaussianComparison/Frozen/O1.lean#L389) | [Details](paper1.md#L116) |
| [`prop:O2`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=24 "TeX line 1049") | [`prop_O2`](../GaussianComparison/Frozen/O2.lean#L689) | [Details](paper1.md#L119) |
| [`lem:causal`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=29 "TeX line 1266") | [`causal_inverse_bound`](../GaussianComparison/Causal.lean#L57) | [Details](paper1.md#L207) |
| [`lem:causal-fp`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=29 "TeX line 1289") | [`fp_unique`](../GaussianComparison/MSR/FixedPoint.lean#L472) | [Details](paper1.md#L212) |
| [`thm:nonconvex`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=29 "TeX line 1314") | [`nonconvex_corr_full`](../GaussianComparison/MSR/OrderCorrM.lean#L87) | [Details](paper1.md#L250) |
| [`lem:mask`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=31 "TeX line 1374") | [`maskedForm_cov`](../GaussianComparison/MaskCov.lean#L67) | [Details](paper1.md#L60) |
| [`thm:sgd`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=32 "TeX line 1415") | [`masks_tagged`](../GaussianComparison/MSR/TaggedMasks.lean#L178) | [Details](paper1.md#L224) |
| [`thm:longtime`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=34 "TeX line 1505") | [`longtime_gd`](../GaussianComparison/MSR/LongTimeGD.lean#L583) | [Details](paper1.md#L271) |
| [`lem:gedge`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=35 "TeX line 1541") | [`gedge_full`](../GaussianComparison/Gaussian/GedgeH3.lean#L574) | [Details](paper1.md#L268) |
| [`prop:Scrit`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=35 "TeX line 1566") | [`longtime_gd_scrit`](../GaussianComparison/MSR/LongTimeGD.lean#L652) | [Details](paper1.md#L269) |
| [`prop:ben-bd`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=37 "TeX line 1659") | [`ben_src_popHyp`](../GaussianComparison/BEN/Shift.lean#L292) | [Details](paper1.md#L291) |
| [`thm:ben-K`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=38 "TeX line 1675") | [`ben_K_concl`](../GaussianComparison/BEN/Full.lean#L134) | [Details](paper1.md#L290) |
| [`lem:galerkin`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=38 "TeX line 1688") | [`galerkin_rate_H1_norm_exists`](../GaussianComparison/BEN/PicardGlobal.lean#L454) | [Details](paper1.md#L296) |
| [`thm:ben-ct`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=38 "TeX line 1699") | [`ben_ct`](../GaussianComparison/BEN/CtInstances.lean#L182) | [Details](paper1.md#L305) |
| [`prop:ben-principle`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=40 "TeX line 1788") | [`ben_fenchel_flow`](../GaussianComparison/BEN/FenchelFlow.lean#L98) | [Details](paper1.md#L286) |
| [`prop:reg-bd`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=40 "TeX line 1805") | [`popHypReg`](../GaussianComparison/BEN/Reg.lean#L268) | [Details](paper1.md#L317) |
| [`thm:reg`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=41 "TeX line 1817") | [`reg_ct`](../GaussianComparison/BEN/CtInstances.lean#L194) | [Details](paper1.md#L305) |
| [`lem:gfstab`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=41 "TeX line 1844") | [`gfstab_general`](../GaussianComparison/Convex/MonoFlow.lean#L480) | [Details](paper1.md#L309) |
| [`thm:convex`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=41 "TeX line 1855") | [`convexGenY_a`](../GaussianComparison/Convex/GenLossCtY.lean#L30) | [Details](paper1.md#L319) |
| [`lem:apriori`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=57 "TeX line 2448") | [`apriori_ann_q`](../GaussianComparison/General/AprioriAnnQ.lean#L38) | [Details](paper1.md#L129) |
| [`lem:var`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=57 "TeX line 2461") | [`var_V_ann`](../GaussianComparison/General/AnnealedGaps.lean#L693) | [Details](paper1.md#L139) |
| [`lem:regs`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=58 "TeX line 2503") | [`O1_integral_eq`](../GaussianComparison/General/RegsC1.lean#L196) | [Details](paper1.md#L118) |
| [`lem:crossing`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=59 "TeX line 2561") | [`lem_crossing`](../GaussianComparison/Estimates/Expectation.lean#L579) | [Details](paper1.md#L133) |
| [`lem:firstorder`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=60 "TeX line 2633") | [`lem_firstorder`](../GaussianComparison/Estimates/Expectation.lean#L633) | [Details](paper1.md#L136) |
| [`lem:psiold`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=74 "TeX line 3353") | [`hasFDerivAt_psiOld`](../GaussianComparison/Gaussian/GordonAux.lean#L753) | [Details](paper1.md#L340) |
| [`lem:reduction`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=74 "TeX line 3374") | [`gordon_reduction`](../GaussianComparison/Gaussian/GordonAux.lean#L1223) | [Details](paper1.md#L340) |
| [`prop:gordon`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=75 "TeX line 3386") | [`prop_gordon`](../GaussianComparison/Gaussian/GordonValue.lean#L1838) | [Details](paper1.md#L342) |
| [`prop:ridge-bd`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=78 "TeX line 3523") | [`ridge_hess_inv`](../GaussianComparison/Ridge/Action.lean#L287) | [Details](paper1.md#L328) |
| [`prop:svd`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=78 "TeX line 3539") | [`exists_svd`](../GaussianComparison/Ridge/SVD.lean#L41) | [Details](paper1.md#L329) |
| [`prop:mp`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=78 "TeX line 3549") | [`ridge_mp_all`](../GaussianComparison/Ridge/MPIdentLow.lean#L577) | [Details](paper1.md#L332) |
| [`thm:ridge`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper1/paper1_dynamics.pdf#page=79 "TeX line 3576") | [`ridge_concl`](../GaussianComparison/Ridge/Action.lean#L294) | [Details](paper1.md#L328) |

## Paper II

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:cov`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=7 "TeX line 290") | [`lem_cov`](../GaussianComparison/Static/Cov.lean#L115) | [Details](paper2.md#L95) |
| [`prop:rsb`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=10 "TeX line 431") | [`random_replica_identity`](../GaussianComparison/Static/ReplicaIdentity.lean#L19) | [Details](paper2.md#L98) |
| [`lem:mcs`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=11 "TeX line 502") | [`mcs_sym`](../GaussianComparison/Static/Shell.lean#L188) | [Details](paper2.md#L99) |
| [`thm:rsb`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=12 "TeX line 543") | [`random_rsb`](../GaussianComparison/Static/RandomLandscape.lean#L76) | [Details](paper2.md#L100) |
| [`cor:rsb-gap`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=13 "TeX line 599") | [`random_shell_bounds`](../GaussianComparison/Static/RandomBounds.lean#L258) | [Details](paper2.md#L103) |
| [`rem:rsb-mult`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=13 "TeX line 614") | [`symmetric_comparison`](../GaussianComparison/Static/CompactSymmetry.lean#L11) | [Details](paper2.md#L104) |
| [`lem:skewdec`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=15 "TeX line 690") | [`skewdec_law`](../GaussianComparison/Static/SkewLaw.lean#L84) | [Details](paper2.md#L108) |
| [`cor:intra`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=16 "TeX line 717") | [`basin_average`](../GaussianComparison/Static/BasinAverage.lean#L8) | [Details](paper2.md#L109) |
| [`prop:crossing`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=17 "TeX line 758") | [`shell_crossing`](../GaussianComparison/Static/ShellCrossing.lean#L101) | [Details](paper2.md#L110) |
| [`cor:spacing`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=18 "TeX line 808") | [`shell_crossing`](../GaussianComparison/Static/ShellCrossing.lean#L101) | [Details](paper2.md#L112) |
| [`thm:basins`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=18 "TeX line 828") | [`partition_gap`](../GaussianComparison/Static/BasinPartition.lean#L230) | [Details](paper2.md#L113) |
| [`thm:wells`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=20 "TeX line 894") | [`orbit_gap`](../GaussianComparison/Static/ThreeWells.lean#L435) | [Details](paper2.md#L114) |
| [`thm:wells`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=20 "TeX line 894") | [`grid_orbit_gap`](../GaussianComparison/Static/ThreeWells.lean#L457) | [Details](paper2.md#L114) |
| [`thm:panchenko`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=21 "TeX line 986") | [`panchenko_psd`](../GaussianComparison/Static/SingularGG.lean#L62) | [Details](paper2.md#L115) |
| [`thm:mgordon`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=22 "TeX line 1014") | [`thm_mgordon`](../GaussianComparison/Static/MGordonQuant.lean#L1977) | [Details](paper2.md#L116) |
| [`prop:counter`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=26 "TeX line 1210") | [`prop_counter`](../GaussianComparison/Static/Counter.lean#L1400) | [Details](paper2.md#L117) |
| [`thm:offshell`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=27 "TeX line 1248") | [`offshell_sup`](../GaussianComparison/Static/OffShellSup.lean#L10) | [Details](paper2.md#L118) |
| [`lem:offshell`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=27 "TeX line 1263") | [`random_offshell_deriv`](../GaussianComparison/Static/ReplicaIdentity.lean#L77) | [Details](paper2.md#L119) |
| [`lem:gg`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=44 "TeX line 1954") | [`countable_gg`](../GaussianComparison/Static/CountableGG.lean#L116) | [Details](paper2.md#L120) |
| [`lem:near`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=45 "TeX line 2022") | [`lem_near`](../GaussianComparison/Static/Near.lean#L191) | [Details](paper2.md#L121) |
| [`fact:sync`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=46 "TeX line 2049") | [`sync_nonnegative`](../GaussianComparison/Static/SingularGG.lean#L21) | [Details](paper2.md#L122) |
| [`lem:tourn`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=46 "TeX line 2066") | [`exists_transitive`](../GaussianComparison/Static/Tournament.lean#L17) | [Details](paper2.md#L123) |
| [`prop:sym`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper2/paper2_static.pdf#page=47 "TeX line 2078") | [`prop_sym`](../GaussianComparison/Static/Panchenko.lean#L496) | [Details](paper2.md#L124) |

## Paper III

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:process`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=8 "TeX line 254") | [`process_rows_gaussian`](../GaussianComparison/Limit/ProcessLaw.lean#L15) | [Details](paper3.md#L116) |
| [`thm:mainA`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=9 "TeX line 326") | [`thm_secmom`](../GaussianComparison/Limit/SecMom.lean#L266) | [Details](paper3.md#L753) |
| [`thm:mainB`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=10 "TeX line 343") | [`cor_spectral`](../GaussianComparison/Limit/CorSpectral.lean#L638) | [Details](paper3.md#L754) |
| [`thm:mainC`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=10 "TeX line 355") | [`thm_twophase`](../GaussianComparison/Limit/MP.lean#L2095) | [Details](paper3.md#L755) |
| [`thm:mainD`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=10 "TeX line 367") | [`prop_cubelift`](../GaussianComparison/Limit/Cube.lean#L2184) | [Details](paper3.md#L756) |
| [`thm:mainE`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=11 "TeX line 380") | [`thm_hiersupinf_closed`](../GaussianComparison/Limit/HierZero.lean#L125) | [Details](paper3.md#L757) |
| [`lem:mp`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=13 "TeX line 450") | [`lem_mp`](../GaussianComparison/Limit/MP.lean#L1181) | [Details](paper3.md#L118) |
| [`prop:code`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=14 "TeX line 470") | [`prop_code`](../GaussianComparison/Limit/PureCode.lean#L1475) | [Details](paper3.md#L123) |
| [`lem:radial`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=16 "TeX line 609") | [`lem_radial`](../GaussianComparison/Limit/Radial.lean#L1572) | [Details](paper3.md#L126) |
| [`prop:remclass`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=17 "TeX line 621") | [`prop_remclass`](../GaussianComparison/Limit/RemClass.lean#L1570) | [Details](paper3.md#L127) |
| [`thm:secmom`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=18 "TeX line 694") | [`thm_secmom`](../GaussianComparison/Limit/SecMom.lean#L266) | [Details](paper3.md#L129) |
| [`cor:secmom`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=19 "TeX line 724") | [`cor_secmom`](../GaussianComparison/Limit/SecMom.lean#L399) | [Details](paper3.md#L130) |
| [`cor:restricted`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=20 "TeX line 745") | [`cor_restricted`](../GaussianComparison/Limit/SecMom.lean#L678) | [Details](paper3.md#L132) |
| [`prop:fixedcode`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=20 "TeX line 776") | [`prop_fixedcode_a`](../GaussianComparison/Limit/SecMom.lean#L1839) | [Details](paper3.md#L133) |
| [`lem:qradial`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=22 "TeX line 850") | [`qradial_ratio`](../GaussianComparison/Limit/RatioRadial.lean#L72) | [Details](paper3.md#L135) |
| [`thm:spectral`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=23 "TeX line 877") | [`spectral_product`](../GaussianComparison/Limit/SpectralIII.lean#L571) | [Details](paper3.md#L138) |
| [`cor:spectral`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=23 "TeX line 897") | [`cor_spectral`](../GaussianComparison/Limit/CorSpectral.lean#L638) | [Details](paper3.md#L139) |
| [`prop:allcodes`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=24 "TeX line 914") | [`prop_allcodes_a`](../GaussianComparison/Limit/AllCodes.lean#L391) | [Details](paper3.md#L140) |
| [`lem:pairangle`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=25 "TeX line 945") | [`lem_pairangle`](../GaussianComparison/Limit/PairAngle.lean#L369) | [Details](paper3.md#L141) |
| [`thm:spread`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=25 "TeX line 963") | [`thm_spread`](../GaussianComparison/Limit/Spread.lean#L957) | [Details](paper3.md#L143) |
| [`prop:remclassq`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=26 "TeX line 986") | [`prop_remclassq`](../GaussianComparison/Limit/RemClassQ.lean#L1249) | [Details](paper3.md#L136) |
| [`lem:ranktwo`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=26 "TeX line 1003") | [`ranktwo_ratio`](../GaussianComparison/Limit/RatioPair.lean#L8), [`ranktwo_ratio_extended`](../GaussianComparison/Limit/RatioPair.lean#L141) | [Details](paper3.md#L142) |
| [`lem:mpinv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=28 "TeX line 1061") | [`lem_mpinv`](../GaussianComparison/Limit/MP.lean#L785) | [Details](paper3.md#L119) |
| [`lem:rootrep`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=28 "TeX line 1077") | [`lem_rootrep`](../GaussianComparison/Limit/MP.lean#L1818) | [Details](paper3.md#L120) |
| [`thm:twophase`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=29 "TeX line 1092") | [`thm_twophase`](../GaussianComparison/Limit/MP.lean#L2095) | [Details](paper3.md#L121) |
| [`thm:edgeub`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=29 "TeX line 1121") | [`thm_edgeub`](../GaussianComparison/Limit/Planted.lean#L398) | [Details](paper3.md#L145) |
| [`prop:plantedub`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=30 "TeX line 1135") | [`random_upper`](../GaussianComparison/Limit/PlantedRandom.lean#L149) | [Details](paper3.md#L146) |
| [`thm:cubelm`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=31 "TeX line 1174") | [`thm_cubelm`](../GaussianComparison/Limit/CubeLM.lean#L1548) | [Details](paper3.md#L148) |
| [`lem:lifted1`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=31 "TeX line 1189") | [`lem_lifted1`](../GaussianComparison/Limit/Cube.lean#L1177) | [Details](paper3.md#L149) |
| [`prop:cubelift`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=32 "TeX line 1212") | [`prop_cubelift`](../GaussianComparison/Limit/Cube.lean#L2184) | [Details](paper3.md#L150) |
| [`prop:cube1rsb`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=33 "TeX line 1259") | [`cube1rsb_optimum`](../GaussianComparison/Limit/Cube.lean#L2701) | [Details](paper3.md#L151) |
| [`prop:cubesm`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=35 "TeX line 1307") | [`prop_cubesm`](../GaussianComparison/Limit/CubeSM.lean#L366) | [Details](paper3.md#L152) |
| [`lem:interp`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=36 "TeX line 1385") | [`lem_interp`](../GaussianComparison/Limit/Transport.lean#L612) | [Details](paper3.md#L159) |
| [`prop:deriv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=37 "TeX line 1416") | [`prop_deriv_closed`](../GaussianComparison/Limit/ClosedDeriv.lean#L23), [`prop_deriv_C1`](../GaussianComparison/Limit/ClosedDeriv.lean#L259) | [Details](paper3.md#L160) |
| [`cor:monotone`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=37 "TeX line 1428") | [`cor_monotone`](../GaussianComparison/Limit/Transport.lean#L1631) | [Details](paper3.md#L161) |
| [`thm:path`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=37 "TeX line 1445") | [`thm_path`](../GaussianComparison/Limit/Transport.lean#L2468) | [Details](paper3.md#L162) |
| [`def:c`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=38 "TeX line 1461") | [`def_c_wellposed`](../GaussianComparison/Limit/Transport.lean#L2546) | [Details](paper3.md#L163) |
| [`cor:bounds`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=38 "TeX line 1482") | [`cor_bounds`](../GaussianComparison/Limit/Transport.lean#L2807) | [Details](paper3.md#L164) |
| [`thm:char`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=38 "TeX line 1502") | [`characteristic_ac_iff`](../GaussianComparison/Limit/Level.lean#L379) | [Details](paper3.md#L165) |
| [`prop:fourpoint`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=39 "TeX line 1529") | [`prop_fourpoint`](../GaussianComparison/Limit/Transport.lean#L4143) | [Details](paper3.md#L166) |
| [`prop:inner`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=40 "TeX line 1570") | [`prop_inner_feasible`](../GaussianComparison/Limit/Transport.lean#L3780) | [Details](paper3.md#L167) |
| [`thm:sympath`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=41 "TeX line 1625") | [`thm_sympath_nosync`](../GaussianComparison/Cascade/SymPathNS.lean#L1198) | [Details](paper3.md#L168) |
| [`cor:kbounds`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=42 "TeX line 1662") | [`cor_kbounds_nosync_selected`](../GaussianComparison/Cascade/NoSyncCor.lean#L418) | [Details](paper3.md#L169) |
| [`prop:cone`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=42 "TeX line 1680") | [`cor_kbounds_nosync_hull`](../GaussianComparison/Cascade/NoSyncCor.lean#L563) | [Details](paper3.md#L170) |
| [`prop:fm`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=43 "TeX line 1720") | [`prop_fm`](../GaussianComparison/Limit/Codes.lean#L459) | [Details](paper3.md#L124) |
| [`cor:secmompos`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=43 "TeX line 1736") | [`cor_secmompos`](../GaussianComparison/Limit/SecMom.lean#L630) | [Details](paper3.md#L131) |
| [`prop:rotinv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=43 "TeX line 1746") | [`prop_rotinv`](../GaussianComparison/Limit/Codes.lean#L2711) | [Details](paper3.md#L125) |
| [`thm:hierid`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=45 "TeX line 1805") | [`thm_hierid_random`](../GaussianComparison/Limit/HierLandscape.lean#L157) | [Details](paper3.md#L172) |
| [`cor:hierub`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=46 "TeX line 1831") | [`cor_hierub_random`](../GaussianComparison/Limit/HierLandscape.lean#L222) | [Details](paper3.md#L173) |
| [`lem:hiercode`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=46 "TeX line 1845") | [`lem_hiercode_closed`](../GaussianComparison/Limit/HierZero.lean#L35) | [Details](paper3.md#L174) |
| [`thm:hiersupinf`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=47 "TeX line 1878") | [`thm_hiersupinf_closed`](../GaussianComparison/Limit/HierZero.lean#L125) | [Details](paper3.md#L175) |
| [`prop:hiercoupled`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=48 "TeX line 1916") | [`prop_hiercoupled`](../GaussianComparison/Limit/HierCoup.lean#L688) | [Details](paper3.md#L176) |
| [`prop:frozenkm`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=50 "TeX line 1999") | [`prop_frozenkm`](../GaussianComparison/Limit/Perceptron.lean#L585) | [Details](paper3.md#L154) |
| [`lem:frozenred`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=51 "TeX line 2033") | [`lem_frozenred`](../GaussianComparison/Limit/Perceptron.lean#L2481) | [Details](paper3.md#L155) |
| [`cor:frozencap`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=52 "TeX line 2054") | [`cor_frozencap`](../GaussianComparison/Limit/Perceptron.lean#L3067) | [Details](paper3.md#L156) |
| [`prop:percval`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=52 "TeX line 2069") | [`prop_percval`](../GaussianComparison/Limit/Perceptron.lean#L5417) | [Details](paper3.md#L157) |
| [`cor:hiersign`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=53 "TeX line 2133") | [`cor_hiersign`](../GaussianComparison/Limit/HierSign.lean#L408) | [Details](paper3.md#L177) |
| [`prop:hierend`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=54 "TeX line 2147") | [`prop_hierend_random`](../GaussianComparison/Limit/HierLandscape.lean#L237) | [Details](paper3.md#L178) |
| [`cor:hierend`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=54 "TeX line 2157") | [`cor_hierend`](../GaussianComparison/Limit/Hier.lean#L983) | [Details](paper3.md#L179) |
| [`prop:rootcond`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=55 "TeX line 2184") | [`rootcond_ratio`](../GaussianComparison/Limit/RatioRoot.lean#L22) | [Details](paper3.md#L183) |
| [`prop:jointrep`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=55 "TeX line 2194") | [`original_weak_gaussian`](../GaussianComparison/Limit/EdgeEndpoints.lean#L23) | [Details](paper3.md#L184) |
| [`prop:auxrep`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=55 "TeX line 2215") | [`auxiliary_pair_ratio`](../GaussianComparison/Limit/RatioAux.lean#L269) | [Details](paper3.md#L185) |
| [`prop:remclassgen`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=63 "TeX line 2377") | [`prop_remclassq_gen`](../GaussianComparison/Limit/RemClassQ.lean#L1041) | [Details](paper3.md#L758) |
| [`prop:finiterank`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=64 "TeX line 2403") | [`prop_finiterank`](../GaussianComparison/Limit/FiniteRank.lean#L1353) | [Details](paper3.md#L137) |
| [`prop:hierad`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=95 "TeX line 3708") | [`prop_hierad_random`](../GaussianComparison/Limit/HierLandscape.lean#L188) | [Details](paper3.md#L180) |
| [`lem:frozen`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=96 "TeX line 3737") | [`lem_frozen_a`](../GaussianComparison/Limit/HierSupInf.lean#L1075) | [Details](paper3.md#L181) |
| [`cor:hierad`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper3/paper3.pdf#page=97 "TeX line 3779") | [`cor_hierad_exists`](../GaussianComparison/Limit/AdaptivePath.lean#L76) | [Details](paper3.md#L182) |

## Paper IV

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:gram`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=7 "TeX line 214") | [`lem_gram`](../GaussianComparison/Attention/Model.lean#L472) | [Details](paper4.md#L77) |
| [`thm:lb`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=8 "TeX line 279") | [`thm_lb`](../GaussianComparison/Attention/Uncond.lean#L235) | [Details](paper4.md#L79) |
| [`prop:explicit`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=9 "TeX line 323") | [`prop_explicit`](../GaussianComparison/Attention/Upper.lean#L497) | [Details](paper4.md#L80) |
| [`prop:linub`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=10 "TeX line 354") | [`prop_linub`](../GaussianComparison/Attention/LinUB.lean#L178) | [Details](paper4.md#L82) |
| [`lem:rotinv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=10 "TeX line 373") | [`lem_rotinv`](../GaussianComparison/Attention/RotInv.lean#L660) | [Details](paper4.md#L81) |
| [`prop:ampub`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=11 "TeX line 412") | [`prop_ampub_bdd`](../GaussianComparison/Attention/AmpUB.lean#L22) | [Details](paper4.md#L85) |
| [`cor:uncond`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=12 "TeX line 444") | [`cor_uncond_full`](../GaussianComparison/Attention/Uncond.lean#L321) | [Details](paper4.md#L97) |
| [`cor:localise`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=12 "TeX line 475") | [`cor_localise_pos`](../GaussianComparison/Attention/Uncond.lean#L420) | [Details](paper4.md#L98) |
| [`lem:se-fixed`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=16 "TeX line 625") | [`lem_se_fixed`](../GaussianComparison/Attention/SEFixed.lean#L284) | [Details](paper4.md#L88) |
| [`prop:amp`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=16 "TeX line 639") | [`prop_amp`](../GaussianComparison/Attention/SEFixed.lean#L449) | [Details](paper4.md#L89) |
| [`thm:limit`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=16 "TeX line 662") | [`thm_limit`](../GaussianComparison/Attention/LimitThm.lean#L204) | [Details](paper4.md#L95) |
| [`lem:jump`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=18 "TeX line 709") | [`lem_jump_a`](../GaussianComparison/Attention/Jump.lean#L234) | [Details](paper4.md#L92) |
| [`prop:noconv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=18 "TeX line 728") | [`prop_noconv_a`](../GaussianComparison/Attention/Jump.lean#L3172) | [Details](paper4.md#L93) |
| [`cor:noconv`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=19 "TeX line 753") | [`cor_noconv`](../GaussianComparison/Attention/Jump.lean#L3487) | [Details](paper4.md#L94) |
| [`thm:lbk`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=22 "TeX line 886") | [`thm_lbk`](../GaussianComparison/Attention/LowerBoundK.lean#L309) | [Details](paper4.md#L102) |
| [`prop:linubk`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=23 "TeX line 906") | [`prop_linubk`](../GaussianComparison/Attention/LinUB.lean#L63) | [Details](paper4.md#L104) |
| [`prop:ampubk`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=23 "TeX line 923") | [`prop_ampubk_bdd`](../GaussianComparison/Attention/AmpK.lean#L21) | [Details](paper4.md#L106) |
| [`lem:softprox`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=31 "TeX line 1152") | [`softProx_adm`](../GaussianComparison/Attention/Amp.lean#L249) | [Details](paper4.md#L86) |
| [`lem:explore`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=31 "TeX line 1167") | [`explore`](../GaussianComparison/Attention/Explore.lean#L289) | [Details](paper4.md#L87) |
| [`prop:ach`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=32 "TeX line 1190") | [`ach_riskK`](../GaussianComparison/Attention/AchGen.lean#L189) | [Details](paper4.md#L87) |
| [`lem:segram`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=33 "TeX line 1220") | [`se_core`](../GaussianComparison/Attention/SELaw.lean#L186) | [Details](paper4.md#L87) |
| [`lem:offshell-u`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=38 "TeX line 1447") | [`lem_offshell_u`](../GaussianComparison/Attention/OffShellU.lean#L272) | [Details](paper4.md#L101) |
| [`lem:rotinvk`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper4/paper4.pdf#page=41 "TeX line 1561") | [`lem_rotinvk`](../GaussianComparison/Attention/RotInv.lean#L530) | [Details](paper4.md#L103) |

## Paper V

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:exchange`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=8 "TeX line 282") | [`lem_exchange`](../GaussianComparison/Cascade/Setting.lean#L248) | [Details](paper5.md#L113) |
| [`lem:cascade`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=11 "TeX line 388") | [`lem_cascade_i`](../GaussianComparison/Cascade/CascadeLaw.lean#L1935) | [Details](paper5.md#L141) |
| [`lem:sumrule`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=11 "TeX line 410") | [`lem_sumrule_a`](../GaussianComparison/Cascade/Interp.lean#L62) | [Details](paper5.md#L144) |
| [`lem:onesided`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=12 "TeX line 440") | [`lem_onesided`](../GaussianComparison/Cascade/Interp.lean#L233) | [Details](paper5.md#L145) |
| [`lem:skew_vanish`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=12 "TeX line 477") | [`lem_skew_vanish_general`](../GaussianComparison/Cascade/SkewGeneral.lean#L62) | [Details](paper5.md#L146) |
| [`lem:compact_shells`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=29 "TeX line 1139") | [`lem_compact_shells_a`](../GaussianComparison/Cascade/Shells.lean#L471) | [Details](paper5.md#L152) |
| [`thm:sympath_nosync`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=30 "TeX line 1169") | [`thm_sympath_nosync`](../GaussianComparison/Cascade/SymPathNS.lean#L1198) | [Details](paper5.md#L153) |
| [`cor:gordon_nosync`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=30 "TeX line 1195") | [`cor_gordon_nosync`](../GaussianComparison/Cascade/NoSyncCor.lean#L226) | [Details](paper5.md#L154) |
| [`cor:kbounds_nosync`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=31 "TeX line 1214") | [`cor_kbounds_nosync_selected`](../GaussianComparison/Cascade/NoSyncCor.lean#L418) | [Details](paper5.md#L117) |
| [`thm:upper_brouwer`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=13 "TeX line 506") | [`upper_brouwer_jensen`](../GaussianComparison/Cascade/Jensen.lean#L123) | [Details](paper5.md#L164) |
| [`thm:conc_k`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=15 "TeX line 576") | [`thm_conc_k_explicit`](../GaussianComparison/Cascade/ConcMain.lean#L606) | [Details](paper5.md#L118) |
| [`prop:stiefel_cvx`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=16 "TeX line 611") | [`prop_stiefel_cvx_a`](../GaussianComparison/Cascade/StiefelConv.lean#L763) | [Details](paper5.md#L168) |
| [`thm:highT`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=16 "TeX line 621") | [`thm_highT_a`](../GaussianComparison/Cascade/HighTCube.lean#L71) | [Details](paper5.md#L169) |
| [`lem:typemod`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=23 "TeX line 894") | [`lem_typemod`](../GaussianComparison/Cascade/TypeMod.lean#L893) | [Details](paper5.md#L119) |
| [`thm:matrix_hj_slice`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=23 "TeX line 902") | [`hj_slice_semiconcave`](../GaussianComparison/Cascade/HJSmooth.lean#L53) | [Details](paper5.md#L173) |
| [`thm:lowerall_k`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=17 "TeX line 656") | [`thm_lowerall_k`](../GaussianComparison/Cascade/LowerAll.lean#L327) | [Details](paper5.md#L185) |
| [`lem:functionals`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=19 "TeX line 703") | [`lem_functionals_a_psi`](../GaussianComparison/Cascade/PsiExt.lean#L464) | [Details](paper5.md#L192) |
| [`lem:gtype`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=19 "TeX line 721") | [`lem_gtype_a`](../GaussianComparison/Cascade/GType.lean#L286) | [Details](paper5.md#L193) |
| [`lem:usc`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=20 "TeX line 751") | [`lem_usc`](../GaussianComparison/Cascade/Usc.lean#L524) | [Details](paper5.md#L194) |
| [`thm:matrix_typeall`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=20 "TeX line 757") | [`thm_matrix_typeall_a`](../GaussianComparison/Cascade/TypeAllA.lean#L614) | [Details](paper5.md#L204) |
| [`cor:statbound`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=21 "TeX line 785") | [`cor_statbound`](../GaussianComparison/Cascade/ProductCor.lean#L43) | [Details](paper5.md#L207) |
| [`lem:twopoint_k`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=22 "TeX line 825") | [`lem_twopoint_k`](../GaussianComparison/Cascade/TwoPoint.lean#L944) | [Details](paper5.md#L209) |
| [`cor:matrix_compact`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=22 "TeX line 867") | [`cor_matrix_compact_ab`](../GaussianComparison/Cascade/ProductCor.lean#L67) | [Details](paper5.md#L211) |
| [`lem:nuc_red`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=24 "TeX line 923") | [`lem_nuc_red_a`](../GaussianComparison/Cascade/Product.lean#L280) | [Details](paper5.md#L215) |
| [`lem:tinquad_k`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=24 "TeX line 940") | [`lem_tinquad_k`](../GaussianComparison/Cascade/TinQuadK.lean#L1335) | [Details](paper5.md#L216) |
| [`cor:matrix_gramshell`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=25 "TeX line 953") | [`cor_matrix_gramshell_ub`](../GaussianComparison/Cascade/ProductCor.lean#L114) | [Details](paper5.md#L217) |
| [`thm:cubelimit`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=26 "TeX line 991") | [`thm_cubelimit`](../GaussianComparison/Cascade/CubeLimThm.lean#L801) | [Details](paper5.md#L224) |
| [`prop:ampcube`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=27 "TeX line 1043") | [`prop_ampcube`](../GaussianComparison/Cascade/AmpCube.lean#L611) | [Details](paper5.md#L226) |
| [`lem:logconc`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=42 "TeX line 1439") | [`lem_logconc`](../GaussianComparison/Cascade/LogConc.lean#L923) | [Details](paper5.md#L118) |
| [`lem:finsync`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=46 "TeX line 1604") | [`lem_finsync`](../GaussianComparison/Cascade/FinSync.lean#L378) | [Details](paper5.md#L120) |
| [`lem:ggibp`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=46 "TeX line 1616") | [`lem_ggibp`](../GaussianComparison/Cascade/GGIbpMain.lean#L301) | [Details](paper5.md#L181) |
| [`lem:logZ`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=47 "TeX line 1628") | [`lem_logZ_explicit`](../GaussianComparison/Cascade/LogZ.lean#L76) | [Details](paper5.md#L114) |
| [`lem:contactgg`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=47 "TeX line 1644") | [`lem_contactgg`](../GaussianComparison/Cascade/ContactC.lean#L928) | [Details](paper5.md#L184) |
| [`lem:huber`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=57 "TeX line 1952") | [`lem_huber_explicit`](../GaussianComparison/Cascade/PaperClaims.lean#L79) | [Details](paper5.md#L123) |
| [`lem:cavconc`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=60 "TeX line 2025") | [`H_dev`](../GaussianComparison/Cascade/CavConc.lean#L391) | [Details](paper5.md#L196) |
| [`lem:cavoverlap`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=60 "TeX line 2047") | [`Gam_small`](../GaussianComparison/Cascade/CavE.lean#L277) | [Details](paper5.md#L197) |
| [`lem:cavrow`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=62 "TeX line 2089") | [`rowLim_B`](../GaussianComparison/Cascade/CavF.lean#L356) | [Details](paper5.md#L199) |
| [`lem:cavinc`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=63 "TeX line 2133") | [`old_law`](../GaussianComparison/Cascade/CavI.lean#L85) | [Details](paper5.md#L200) |
| [`lem:cavfun`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=64 "TeX line 2161") | [`neg_vInc_div_le`](../GaussianComparison/Cascade/CavG.lean#L102) | [Details](paper5.md#L201) |
| [`lem:cavcons`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=64 "TeX line 2185") | [`main_inc`](../GaussianComparison/Cascade/CavJ.lean#L365) | [Details](paper5.md#L125) |
| [`lem:ampse`](https://raw.githubusercontent.com/DBosch0/Papers/main/paper5/paper5.pdf#page=67 "TeX line 2270") | [`lem_ampse`](../GaussianComparison/Cascade/AmpSE.lean#L1082) | [Details](paper5.md#L225) |
