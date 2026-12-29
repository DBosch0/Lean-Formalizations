# Manuscript and Lean declaration index

See the [final audit](final-audit.md) for the original 187 statements. The [Paper III rewrite audit](../../notes/paper3-rewrite.md) adds five lettered summaries, the general random-code proposition and the weighted cross-overlap definition to this index. This label index also includes a Paper II remark. Each row links to one checked declaration relevant to the label. For multipart results the link may cover just one component. The paper maps give the other components. An entry here does not certify equivalence.

## Paper I

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:structure`](../../papers/paper1/paper1_dynamics.tex#L270) | [`gram_blocks`](../FrozenCGMT/Structure.lean#L53) | [Details](paper1.md#L61) |
| [`lem:stein`](../../papers/paper1/paper1_dynamics.tex#L505) | [`sylvester_existsUnique`](../FrozenCGMT/Sylvester.lean#L79) | [Details](paper1.md#L95) |
| [`lem:signs`](../../papers/paper1/paper1_dynamics.tex#L546) | [`inv_minBlock_pos`](../FrozenCGMT/BlockDefinite.lean#L105) | [Details](paper1.md#L55) |
| [`prop:fp-exist`](../../papers/paper1/paper1_dynamics.tex#L583) | [`fp_exist_rows`](../FrozenCGMT/Frozen/FPExist.lean#L1447) | [Details](paper1.md#L102) |
| [`lem:B`](../../papers/paper1/paper1_dynamics.tex#L646) | [`block_norm_ge`](../FrozenCGMT/BlockDefinite.lean#L68) | [Details](paper1.md#L51) |
| [`thm:blockdef`](../../papers/paper1/paper1_dynamics.tex#L686) | [`saddle_existsUnique`](../FrozenCGMT/SaddleSmooth.lean#L45) | [Details](paper1.md#L54) |
| [`thm:main`](../../papers/paper1/paper1_dynamics.tex#L721) | [`mean_ent_ann`](../FrozenCGMT/General/AnnealedGaps.lean#L84) | [Details](paper1.md#L142) |
| [`cor:rowlaw`](../../papers/paper1/paper1_dynamics.tex#L736) | [`joint_rowlaw_L`](../FrozenCGMT/Frozen/RowJoint.lean#L397) | [Details](paper1.md#L151) |
| [`cor:fp-unique`](../../papers/paper1/paper1_dynamics.tex#L769) | [`fp_unique`](../FrozenCGMT/FixedPoint.lean#L23) | [Details](paper1.md#L98) |
| [`thm:obs`](../../papers/paper1/paper1_dynamics.tex#L801) | [`obs_paper_moments`](../FrozenCGMT/Annealed/InstancesGen.lean#L123) | [Details](paper1.md#L167) |
| [`cor:obs-smooth`](../../papers/paper1/paper1_dynamics.tex#L818) | [`obs_smooth_paper_block`](../FrozenCGMT/Annealed/BlockES.lean#L1779) | [Details](paper1.md#L167) |
| [`thm:obs-w2`](../../papers/paper1/paper1_dynamics.tex#L862) | [`seq_joint_w2`](../FrozenCGMT/W2/JointW2.lean#L223) | [Details](paper1.md#L183) |
| [`cor:chaos`](../../papers/paper1/paper1_dynamics.tex#L889) | [`seq_chaosJLR_quadratic`](../FrozenCGMT/W2/JointQuadratic.lean#L101) | [Details](paper1.md#L193) |
| [`lem:deriv`](../../papers/paper1/paper1_dynamics.tex#L991) | [`saddle_contDiff`](../FrozenCGMT/SaddleSmooth.lean#L68) | [Details](paper1.md#L54) |
| [`prop:V`](../../papers/paper1/paper1_dynamics.tex#L1020) | [`prop_V`](../FrozenCGMT/Frozen/V.lean#L231) | [Details](paper1.md#L111) |
| [`prop:O1`](../../papers/paper1/paper1_dynamics.tex#L1035) | [`prop_O1`](../FrozenCGMT/Frozen/O1.lean#L389) | [Details](paper1.md#L116) |
| [`prop:O2`](../../papers/paper1/paper1_dynamics.tex#L1049) | [`prop_O2`](../FrozenCGMT/Frozen/O2.lean#L689) | [Details](paper1.md#L119) |
| [`lem:causal`](../../papers/paper1/paper1_dynamics.tex#L1266) | [`causal_inverse_bound`](../FrozenCGMT/Causal.lean#L57) | [Details](paper1.md#L207) |
| [`lem:causal-fp`](../../papers/paper1/paper1_dynamics.tex#L1289) | [`fp_unique`](../FrozenCGMT/MSR/FixedPoint.lean#L472) | [Details](paper1.md#L212) |
| [`thm:nonconvex`](../../papers/paper1/paper1_dynamics.tex#L1314) | [`nonconvex_corr_full`](../FrozenCGMT/MSR/OrderCorrM.lean#L87) | [Details](paper1.md#L250) |
| [`lem:mask`](../../papers/paper1/paper1_dynamics.tex#L1374) | [`maskedForm_cov`](../FrozenCGMT/MaskCov.lean#L67) | [Details](paper1.md#L60) |
| [`thm:sgd`](../../papers/paper1/paper1_dynamics.tex#L1415) | [`masks_tagged`](../FrozenCGMT/MSR/TaggedMasks.lean#L178) | [Details](paper1.md#L224) |
| [`thm:longtime`](../../papers/paper1/paper1_dynamics.tex#L1505) | [`longtime_gd`](../FrozenCGMT/MSR/LongTimeGD.lean#L583) | [Details](paper1.md#L271) |
| [`lem:gedge`](../../papers/paper1/paper1_dynamics.tex#L1541) | [`gedge_full`](../FrozenCGMT/Gaussian/GedgeH3.lean#L574) | [Details](paper1.md#L268) |
| [`prop:Scrit`](../../papers/paper1/paper1_dynamics.tex#L1566) | [`longtime_gd_scrit`](../FrozenCGMT/MSR/LongTimeGD.lean#L652) | [Details](paper1.md#L269) |
| [`prop:ben-bd`](../../papers/paper1/paper1_dynamics.tex#L1659) | [`ben_src_popHyp`](../FrozenCGMT/BEN/Shift.lean#L292) | [Details](paper1.md#L291) |
| [`thm:ben-K`](../../papers/paper1/paper1_dynamics.tex#L1675) | [`ben_K_concl`](../FrozenCGMT/BEN/Full.lean#L134) | [Details](paper1.md#L290) |
| [`lem:galerkin`](../../papers/paper1/paper1_dynamics.tex#L1688) | [`galerkin_rate_H1_norm_exists`](../FrozenCGMT/BEN/PicardGlobal.lean#L454) | [Details](paper1.md#L296) |
| [`thm:ben-ct`](../../papers/paper1/paper1_dynamics.tex#L1699) | [`ben_ct`](../FrozenCGMT/BEN/CtInstances.lean#L182) | [Details](paper1.md#L305) |
| [`prop:ben-principle`](../../papers/paper1/paper1_dynamics.tex#L1788) | [`ben_fenchel_flow`](../FrozenCGMT/BEN/FenchelFlow.lean#L98) | [Details](paper1.md#L286) |
| [`prop:reg-bd`](../../papers/paper1/paper1_dynamics.tex#L1805) | [`popHypReg`](../FrozenCGMT/BEN/Reg.lean#L268) | [Details](paper1.md#L317) |
| [`thm:reg`](../../papers/paper1/paper1_dynamics.tex#L1817) | [`reg_ct`](../FrozenCGMT/BEN/CtInstances.lean#L194) | [Details](paper1.md#L305) |
| [`lem:gfstab`](../../papers/paper1/paper1_dynamics.tex#L1844) | [`gfstab_general`](../FrozenCGMT/Convex/MonoFlow.lean#L480) | [Details](paper1.md#L309) |
| [`thm:convex`](../../papers/paper1/paper1_dynamics.tex#L1855) | [`convexGenY_a`](../FrozenCGMT/Convex/GenLossCtY.lean#L30) | [Details](paper1.md#L319) |
| [`lem:apriori`](../../papers/paper1/paper1_dynamics.tex#L2448) | [`apriori_ann_q`](../FrozenCGMT/General/AprioriAnnQ.lean#L38) | [Details](paper1.md#L129) |
| [`lem:var`](../../papers/paper1/paper1_dynamics.tex#L2461) | [`var_V_ann`](../FrozenCGMT/General/AnnealedGaps.lean#L693) | [Details](paper1.md#L139) |
| [`lem:regs`](../../papers/paper1/paper1_dynamics.tex#L2503) | [`O1_integral_eq`](../FrozenCGMT/General/RegsC1.lean#L196) | [Details](paper1.md#L118) |
| [`lem:crossing`](../../papers/paper1/paper1_dynamics.tex#L2561) | [`lem_crossing`](../FrozenCGMT/Estimates/Expectation.lean#L579) | [Details](paper1.md#L133) |
| [`lem:firstorder`](../../papers/paper1/paper1_dynamics.tex#L2633) | [`lem_firstorder`](../FrozenCGMT/Estimates/Expectation.lean#L633) | [Details](paper1.md#L136) |
| [`lem:psiold`](../../papers/paper1/paper1_dynamics.tex#L3353) | [`hasFDerivAt_psiOld`](../FrozenCGMT/Gaussian/GordonAux.lean#L753) | [Details](paper1.md#L340) |
| [`lem:reduction`](../../papers/paper1/paper1_dynamics.tex#L3374) | [`gordon_reduction`](../FrozenCGMT/Gaussian/GordonAux.lean#L1223) | [Details](paper1.md#L340) |
| [`prop:gordon`](../../papers/paper1/paper1_dynamics.tex#L3386) | [`prop_gordon`](../FrozenCGMT/Gaussian/GordonValue.lean#L1838) | [Details](paper1.md#L342) |
| [`prop:ridge-bd`](../../papers/paper1/paper1_dynamics.tex#L3523) | [`ridge_hess_inv`](../FrozenCGMT/Ridge/Action.lean#L287) | [Details](paper1.md#L328) |
| [`prop:svd`](../../papers/paper1/paper1_dynamics.tex#L3539) | [`exists_svd`](../FrozenCGMT/Ridge/SVD.lean#L41) | [Details](paper1.md#L329) |
| [`prop:mp`](../../papers/paper1/paper1_dynamics.tex#L3549) | [`ridge_mp_all`](../FrozenCGMT/Ridge/MPIdentLow.lean#L577) | [Details](paper1.md#L332) |
| [`thm:ridge`](../../papers/paper1/paper1_dynamics.tex#L3576) | [`ridge_concl`](../FrozenCGMT/Ridge/Action.lean#L294) | [Details](paper1.md#L328) |

## Paper II

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:cov`](../../papers/paper2/paper2_static.tex#L290) | [`lem_cov`](../FrozenCGMT/Static/Cov.lean#L115) | [Details](paper2.md#L95) |
| [`prop:rsb`](../../papers/paper2/paper2_static.tex#L431) | [`random_replica_identity`](../FrozenCGMT/Static/ReplicaIdentity.lean#L19) | [Details](paper2.md#L98) |
| [`lem:mcs`](../../papers/paper2/paper2_static.tex#L502) | [`mcs_sym`](../FrozenCGMT/Static/Shell.lean#L188) | [Details](paper2.md#L99) |
| [`thm:rsb`](../../papers/paper2/paper2_static.tex#L543) | [`random_rsb`](../FrozenCGMT/Static/RandomLandscape.lean#L76) | [Details](paper2.md#L100) |
| [`cor:rsb-gap`](../../papers/paper2/paper2_static.tex#L599) | [`random_shell_bounds`](../FrozenCGMT/Static/RandomBounds.lean#L258) | [Details](paper2.md#L103) |
| [`rem:rsb-mult`](../../papers/paper2/paper2_static.tex#L614) | [`symmetric_comparison`](../FrozenCGMT/Static/CompactSymmetry.lean#L11) | [Details](paper2.md#L104) |
| [`lem:skewdec`](../../papers/paper2/paper2_static.tex#L690) | [`skewdec_law`](../FrozenCGMT/Static/SkewLaw.lean#L84) | [Details](paper2.md#L108) |
| [`cor:intra`](../../papers/paper2/paper2_static.tex#L717) | [`basin_average`](../FrozenCGMT/Static/BasinAverage.lean#L8) | [Details](paper2.md#L109) |
| [`prop:crossing`](../../papers/paper2/paper2_static.tex#L758) | [`shell_crossing`](../FrozenCGMT/Static/ShellCrossing.lean#L101) | [Details](paper2.md#L110) |
| [`cor:spacing`](../../papers/paper2/paper2_static.tex#L808) | [`shell_crossing`](../FrozenCGMT/Static/ShellCrossing.lean#L101) | [Details](paper2.md#L112) |
| [`thm:basins`](../../papers/paper2/paper2_static.tex#L828) | [`partition_gap`](../FrozenCGMT/Static/BasinPartition.lean#L230) | [Details](paper2.md#L113) |
| [`thm:wells`](../../papers/paper2/paper2_static.tex#L894) | [`orbit_gap`](../FrozenCGMT/Static/ThreeWells.lean#L435) | [Details](paper2.md#L114) |
| [`thm:wells`](../../papers/paper2/paper2_static.tex#L894) | [`grid_orbit_gap`](../FrozenCGMT/Static/ThreeWells.lean#L457) | [Details](paper2.md#L114) |
| [`thm:panchenko`](../../papers/paper2/paper2_static.tex#L986) | [`panchenko_psd`](../FrozenCGMT/Static/SingularGG.lean#L62) | [Details](paper2.md#L115) |
| [`thm:mgordon`](../../papers/paper2/paper2_static.tex#L1014) | [`thm_mgordon`](../FrozenCGMT/Static/MGordonQuant.lean#L1977) | [Details](paper2.md#L116) |
| [`prop:counter`](../../papers/paper2/paper2_static.tex#L1210) | [`prop_counter`](../FrozenCGMT/Static/Counter.lean#L1400) | [Details](paper2.md#L117) |
| [`thm:offshell`](../../papers/paper2/paper2_static.tex#L1248) | [`offshell_sup`](../FrozenCGMT/Static/OffShellSup.lean#L10) | [Details](paper2.md#L118) |
| [`lem:offshell`](../../papers/paper2/paper2_static.tex#L1263) | [`random_offshell_deriv`](../FrozenCGMT/Static/ReplicaIdentity.lean#L77) | [Details](paper2.md#L119) |
| [`lem:gg`](../../papers/paper2/paper2_static.tex#L1954) | [`countable_gg`](../FrozenCGMT/Static/CountableGG.lean#L116) | [Details](paper2.md#L120) |
| [`lem:near`](../../papers/paper2/paper2_static.tex#L2022) | [`lem_near`](../FrozenCGMT/Static/Near.lean#L191) | [Details](paper2.md#L121) |
| [`fact:sync`](../../papers/paper2/paper2_static.tex#L2049) | [`sync_nonnegative`](../FrozenCGMT/Static/SingularGG.lean#L21) | [Details](paper2.md#L122) |
| [`lem:tourn`](../../papers/paper2/paper2_static.tex#L2066) | [`exists_transitive`](../FrozenCGMT/Static/Tournament.lean#L17) | [Details](paper2.md#L123) |
| [`prop:sym`](../../papers/paper2/paper2_static.tex#L2078) | [`prop_sym`](../FrozenCGMT/Static/Panchenko.lean#L496) | [Details](paper2.md#L124) |

## Paper III

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:process`](../../papers/paper3/paper3.tex#L254) | [`process_rows_gaussian`](../FrozenCGMT/Limit/ProcessLaw.lean#L15) | [Details](paper3.md#L116) |
| [`thm:mainA`](../../papers/paper3/paper3.tex#L326) | [`thm_secmom`](../FrozenCGMT/Limit/SecMom.lean#L266) | [Details](paper3.md#L753) |
| [`thm:mainB`](../../papers/paper3/paper3.tex#L343) | [`cor_spectral`](../FrozenCGMT/Limit/CorSpectral.lean#L638) | [Details](paper3.md#L754) |
| [`thm:mainC`](../../papers/paper3/paper3.tex#L355) | [`thm_twophase`](../FrozenCGMT/Limit/MP.lean#L2095) | [Details](paper3.md#L755) |
| [`thm:mainD`](../../papers/paper3/paper3.tex#L367) | [`prop_cubelift`](../FrozenCGMT/Limit/Cube.lean#L2184) | [Details](paper3.md#L756) |
| [`thm:mainE`](../../papers/paper3/paper3.tex#L380) | [`thm_hiersupinf_closed`](../FrozenCGMT/Limit/HierZero.lean#L125) | [Details](paper3.md#L757) |
| [`lem:mp`](../../papers/paper3/paper3.tex#L450) | [`lem_mp`](../FrozenCGMT/Limit/MP.lean#L1181) | [Details](paper3.md#L118) |
| [`prop:code`](../../papers/paper3/paper3.tex#L470) | [`prop_code`](../FrozenCGMT/Limit/PureCode.lean#L1475) | [Details](paper3.md#L123) |
| [`lem:radial`](../../papers/paper3/paper3.tex#L609) | [`lem_radial`](../FrozenCGMT/Limit/Radial.lean#L1572) | [Details](paper3.md#L126) |
| [`prop:remclass`](../../papers/paper3/paper3.tex#L621) | [`prop_remclass`](../FrozenCGMT/Limit/RemClass.lean#L1570) | [Details](paper3.md#L127) |
| [`thm:secmom`](../../papers/paper3/paper3.tex#L694) | [`thm_secmom`](../FrozenCGMT/Limit/SecMom.lean#L266) | [Details](paper3.md#L129) |
| [`cor:secmom`](../../papers/paper3/paper3.tex#L724) | [`cor_secmom`](../FrozenCGMT/Limit/SecMom.lean#L399) | [Details](paper3.md#L130) |
| [`cor:restricted`](../../papers/paper3/paper3.tex#L745) | [`cor_restricted`](../FrozenCGMT/Limit/SecMom.lean#L678) | [Details](paper3.md#L132) |
| [`prop:fixedcode`](../../papers/paper3/paper3.tex#L776) | [`prop_fixedcode_a`](../FrozenCGMT/Limit/SecMom.lean#L1839) | [Details](paper3.md#L133) |
| [`lem:qradial`](../../papers/paper3/paper3.tex#L850) | [`qradial_ratio`](../FrozenCGMT/Limit/RatioRadial.lean#L72) | [Details](paper3.md#L135) |
| [`thm:spectral`](../../papers/paper3/paper3.tex#L877) | [`spectral_product`](../FrozenCGMT/Limit/SpectralIII.lean#L571) | [Details](paper3.md#L138) |
| [`cor:spectral`](../../papers/paper3/paper3.tex#L897) | [`cor_spectral`](../FrozenCGMT/Limit/CorSpectral.lean#L638) | [Details](paper3.md#L139) |
| [`prop:allcodes`](../../papers/paper3/paper3.tex#L914) | [`prop_allcodes_a`](../FrozenCGMT/Limit/AllCodes.lean#L391) | [Details](paper3.md#L140) |
| [`lem:pairangle`](../../papers/paper3/paper3.tex#L945) | [`lem_pairangle`](../FrozenCGMT/Limit/PairAngle.lean#L369) | [Details](paper3.md#L141) |
| [`thm:spread`](../../papers/paper3/paper3.tex#L963) | [`thm_spread`](../FrozenCGMT/Limit/Spread.lean#L957) | [Details](paper3.md#L143) |
| [`prop:remclassq`](../../papers/paper3/paper3.tex#L986) | [`prop_remclassq`](../FrozenCGMT/Limit/RemClassQ.lean#L1249) | [Details](paper3.md#L136) |
| [`lem:ranktwo`](../../papers/paper3/paper3.tex#L1003) | [`ranktwo_ratio`](../FrozenCGMT/Limit/RatioPair.lean#L8), [`ranktwo_ratio_extended`](../FrozenCGMT/Limit/RatioPair.lean#L141) | [Details](paper3.md#L142) |
| [`lem:mpinv`](../../papers/paper3/paper3.tex#L1061) | [`lem_mpinv`](../FrozenCGMT/Limit/MP.lean#L785) | [Details](paper3.md#L119) |
| [`lem:rootrep`](../../papers/paper3/paper3.tex#L1077) | [`lem_rootrep`](../FrozenCGMT/Limit/MP.lean#L1818) | [Details](paper3.md#L120) |
| [`thm:twophase`](../../papers/paper3/paper3.tex#L1092) | [`thm_twophase`](../FrozenCGMT/Limit/MP.lean#L2095) | [Details](paper3.md#L121) |
| [`thm:edgeub`](../../papers/paper3/paper3.tex#L1121) | [`thm_edgeub`](../FrozenCGMT/Limit/Planted.lean#L398) | [Details](paper3.md#L145) |
| [`prop:plantedub`](../../papers/paper3/paper3.tex#L1135) | [`random_upper`](../FrozenCGMT/Limit/PlantedRandom.lean#L149) | [Details](paper3.md#L146) |
| [`thm:cubelm`](../../papers/paper3/paper3.tex#L1174) | [`thm_cubelm`](../FrozenCGMT/Limit/CubeLM.lean#L1548) | [Details](paper3.md#L148) |
| [`lem:lifted1`](../../papers/paper3/paper3.tex#L1189) | [`lem_lifted1`](../FrozenCGMT/Limit/Cube.lean#L1177) | [Details](paper3.md#L149) |
| [`prop:cubelift`](../../papers/paper3/paper3.tex#L1212) | [`prop_cubelift`](../FrozenCGMT/Limit/Cube.lean#L2184) | [Details](paper3.md#L150) |
| [`prop:cube1rsb`](../../papers/paper3/paper3.tex#L1259) | [`cube1rsb_optimum`](../FrozenCGMT/Limit/Cube.lean#L2701) | [Details](paper3.md#L151) |
| [`prop:cubesm`](../../papers/paper3/paper3.tex#L1307) | [`prop_cubesm`](../FrozenCGMT/Limit/CubeSM.lean#L366) | [Details](paper3.md#L152) |
| [`lem:interp`](../../papers/paper3/paper3.tex#L1385) | [`lem_interp`](../FrozenCGMT/Limit/Transport.lean#L612) | [Details](paper3.md#L159) |
| [`prop:deriv`](../../papers/paper3/paper3.tex#L1416) | [`prop_deriv_closed`](../FrozenCGMT/Limit/ClosedDeriv.lean#L23), [`prop_deriv_C1`](../FrozenCGMT/Limit/ClosedDeriv.lean#L259) | [Details](paper3.md#L160) |
| [`cor:monotone`](../../papers/paper3/paper3.tex#L1428) | [`cor_monotone`](../FrozenCGMT/Limit/Transport.lean#L1631) | [Details](paper3.md#L161) |
| [`thm:path`](../../papers/paper3/paper3.tex#L1445) | [`thm_path`](../FrozenCGMT/Limit/Transport.lean#L2468) | [Details](paper3.md#L162) |
| [`def:c`](../../papers/paper3/paper3.tex#L1461) | [`def_c_wellposed`](../FrozenCGMT/Limit/Transport.lean#L2546) | [Details](paper3.md#L163) |
| [`cor:bounds`](../../papers/paper3/paper3.tex#L1482) | [`cor_bounds`](../FrozenCGMT/Limit/Transport.lean#L2807) | [Details](paper3.md#L164) |
| [`thm:char`](../../papers/paper3/paper3.tex#L1502) | [`characteristic_ac_iff`](../FrozenCGMT/Limit/Level.lean#L379) | [Details](paper3.md#L165) |
| [`prop:fourpoint`](../../papers/paper3/paper3.tex#L1529) | [`prop_fourpoint`](../FrozenCGMT/Limit/Transport.lean#L4143) | [Details](paper3.md#L166) |
| [`prop:inner`](../../papers/paper3/paper3.tex#L1570) | [`prop_inner_feasible`](../FrozenCGMT/Limit/Transport.lean#L3780) | [Details](paper3.md#L167) |
| [`thm:sympath`](../../papers/paper3/paper3.tex#L1625) | [`thm_sympath_nosync`](../FrozenCGMT/Cascade/SymPathNS.lean#L1198) | [Details](paper3.md#L168) |
| [`cor:kbounds`](../../papers/paper3/paper3.tex#L1662) | [`cor_kbounds_nosync_selected`](../FrozenCGMT/Cascade/NoSyncCor.lean#L418) | [Details](paper3.md#L169) |
| [`prop:cone`](../../papers/paper3/paper3.tex#L1680) | [`cor_kbounds_nosync_hull`](../FrozenCGMT/Cascade/NoSyncCor.lean#L563) | [Details](paper3.md#L170) |
| [`prop:fm`](../../papers/paper3/paper3.tex#L1720) | [`prop_fm`](../FrozenCGMT/Limit/Codes.lean#L459) | [Details](paper3.md#L124) |
| [`cor:secmompos`](../../papers/paper3/paper3.tex#L1736) | [`cor_secmompos`](../FrozenCGMT/Limit/SecMom.lean#L630) | [Details](paper3.md#L131) |
| [`prop:rotinv`](../../papers/paper3/paper3.tex#L1746) | [`prop_rotinv`](../FrozenCGMT/Limit/Codes.lean#L2711) | [Details](paper3.md#L125) |
| [`thm:hierid`](../../papers/paper3/paper3.tex#L1805) | [`thm_hierid_random`](../FrozenCGMT/Limit/HierLandscape.lean#L157) | [Details](paper3.md#L172) |
| [`cor:hierub`](../../papers/paper3/paper3.tex#L1831) | [`cor_hierub_random`](../FrozenCGMT/Limit/HierLandscape.lean#L222) | [Details](paper3.md#L173) |
| [`lem:hiercode`](../../papers/paper3/paper3.tex#L1845) | [`lem_hiercode_closed`](../FrozenCGMT/Limit/HierZero.lean#L35) | [Details](paper3.md#L174) |
| [`thm:hiersupinf`](../../papers/paper3/paper3.tex#L1878) | [`thm_hiersupinf_closed`](../FrozenCGMT/Limit/HierZero.lean#L125) | [Details](paper3.md#L175) |
| [`prop:hiercoupled`](../../papers/paper3/paper3.tex#L1916) | [`prop_hiercoupled`](../FrozenCGMT/Limit/HierCoup.lean#L688) | [Details](paper3.md#L176) |
| [`prop:frozenkm`](../../papers/paper3/paper3.tex#L1999) | [`prop_frozenkm`](../FrozenCGMT/Limit/Perceptron.lean#L585) | [Details](paper3.md#L154) |
| [`lem:frozenred`](../../papers/paper3/paper3.tex#L2033) | [`lem_frozenred`](../FrozenCGMT/Limit/Perceptron.lean#L2481) | [Details](paper3.md#L155) |
| [`cor:frozencap`](../../papers/paper3/paper3.tex#L2054) | [`cor_frozencap`](../FrozenCGMT/Limit/Perceptron.lean#L3067) | [Details](paper3.md#L156) |
| [`prop:percval`](../../papers/paper3/paper3.tex#L2069) | [`prop_percval`](../FrozenCGMT/Limit/Perceptron.lean#L5417) | [Details](paper3.md#L157) |
| [`cor:hiersign`](../../papers/paper3/paper3.tex#L2133) | [`cor_hiersign`](../FrozenCGMT/Limit/HierSign.lean#L408) | [Details](paper3.md#L177) |
| [`prop:hierend`](../../papers/paper3/paper3.tex#L2147) | [`prop_hierend_random`](../FrozenCGMT/Limit/HierLandscape.lean#L237) | [Details](paper3.md#L178) |
| [`cor:hierend`](../../papers/paper3/paper3.tex#L2157) | [`cor_hierend`](../FrozenCGMT/Limit/Hier.lean#L983) | [Details](paper3.md#L179) |
| [`prop:rootcond`](../../papers/paper3/paper3.tex#L2184) | [`rootcond_ratio`](../FrozenCGMT/Limit/RatioRoot.lean#L22) | [Details](paper3.md#L183) |
| [`prop:jointrep`](../../papers/paper3/paper3.tex#L2194) | [`original_weak_gaussian`](../FrozenCGMT/Limit/EdgeEndpoints.lean#L23) | [Details](paper3.md#L184) |
| [`prop:auxrep`](../../papers/paper3/paper3.tex#L2215) | [`auxiliary_pair_ratio`](../FrozenCGMT/Limit/RatioAux.lean#L269) | [Details](paper3.md#L185) |
| [`prop:remclassgen`](../../papers/paper3/paper3.tex#L2377) | [`prop_remclassq_gen`](../FrozenCGMT/Limit/RemClassQ.lean#L1041) | [Details](paper3.md#L758) |
| [`prop:finiterank`](../../papers/paper3/paper3.tex#L2403) | [`prop_finiterank`](../FrozenCGMT/Limit/FiniteRank.lean#L1353) | [Details](paper3.md#L137) |
| [`prop:hierad`](../../papers/paper3/paper3.tex#L3708) | [`prop_hierad_random`](../FrozenCGMT/Limit/HierLandscape.lean#L188) | [Details](paper3.md#L180) |
| [`lem:frozen`](../../papers/paper3/paper3.tex#L3737) | [`lem_frozen_a`](../FrozenCGMT/Limit/HierSupInf.lean#L1075) | [Details](paper3.md#L181) |
| [`cor:hierad`](../../papers/paper3/paper3.tex#L3779) | [`cor_hierad_exists`](../FrozenCGMT/Limit/AdaptivePath.lean#L76) | [Details](paper3.md#L182) |

## Paper IV

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:gram`](../../papers/paper4/paper4.tex#L214) | [`lem_gram`](../FrozenCGMT/Attention/Model.lean#L472) | [Details](paper4.md#L77) |
| [`thm:lb`](../../papers/paper4/paper4.tex#L279) | [`thm_lb`](../FrozenCGMT/Attention/Uncond.lean#L235) | [Details](paper4.md#L79) |
| [`prop:explicit`](../../papers/paper4/paper4.tex#L323) | [`prop_explicit`](../FrozenCGMT/Attention/Upper.lean#L497) | [Details](paper4.md#L80) |
| [`prop:linub`](../../papers/paper4/paper4.tex#L354) | [`prop_linub`](../FrozenCGMT/Attention/LinUB.lean#L178) | [Details](paper4.md#L82) |
| [`lem:rotinv`](../../papers/paper4/paper4.tex#L373) | [`lem_rotinv`](../FrozenCGMT/Attention/RotInv.lean#L660) | [Details](paper4.md#L81) |
| [`prop:ampub`](../../papers/paper4/paper4.tex#L412) | [`prop_ampub_bdd`](../FrozenCGMT/Attention/AmpUB.lean#L22) | [Details](paper4.md#L85) |
| [`cor:uncond`](../../papers/paper4/paper4.tex#L444) | [`cor_uncond_full`](../FrozenCGMT/Attention/Uncond.lean#L321) | [Details](paper4.md#L97) |
| [`cor:localise`](../../papers/paper4/paper4.tex#L475) | [`cor_localise_pos`](../FrozenCGMT/Attention/Uncond.lean#L420) | [Details](paper4.md#L98) |
| [`lem:se-fixed`](../../papers/paper4/paper4.tex#L625) | [`lem_se_fixed`](../FrozenCGMT/Attention/SEFixed.lean#L284) | [Details](paper4.md#L88) |
| [`prop:amp`](../../papers/paper4/paper4.tex#L639) | [`prop_amp`](../FrozenCGMT/Attention/SEFixed.lean#L449) | [Details](paper4.md#L89) |
| [`thm:limit`](../../papers/paper4/paper4.tex#L662) | [`thm_limit`](../FrozenCGMT/Attention/LimitThm.lean#L204) | [Details](paper4.md#L95) |
| [`lem:jump`](../../papers/paper4/paper4.tex#L709) | [`lem_jump_a`](../FrozenCGMT/Attention/Jump.lean#L234) | [Details](paper4.md#L92) |
| [`prop:noconv`](../../papers/paper4/paper4.tex#L728) | [`prop_noconv_a`](../FrozenCGMT/Attention/Jump.lean#L3172) | [Details](paper4.md#L93) |
| [`cor:noconv`](../../papers/paper4/paper4.tex#L753) | [`cor_noconv`](../FrozenCGMT/Attention/Jump.lean#L3487) | [Details](paper4.md#L94) |
| [`thm:lbk`](../../papers/paper4/paper4.tex#L886) | [`thm_lbk`](../FrozenCGMT/Attention/LowerBoundK.lean#L309) | [Details](paper4.md#L102) |
| [`prop:linubk`](../../papers/paper4/paper4.tex#L906) | [`prop_linubk`](../FrozenCGMT/Attention/LinUB.lean#L63) | [Details](paper4.md#L104) |
| [`prop:ampubk`](../../papers/paper4/paper4.tex#L923) | [`prop_ampubk_bdd`](../FrozenCGMT/Attention/AmpK.lean#L21) | [Details](paper4.md#L106) |
| [`lem:softprox`](../../papers/paper4/paper4.tex#L1152) | [`softProx_adm`](../FrozenCGMT/Attention/Amp.lean#L249) | [Details](paper4.md#L86) |
| [`lem:explore`](../../papers/paper4/paper4.tex#L1167) | [`explore`](../FrozenCGMT/Attention/Explore.lean#L289) | [Details](paper4.md#L87) |
| [`prop:ach`](../../papers/paper4/paper4.tex#L1190) | [`ach_riskK`](../FrozenCGMT/Attention/AchGen.lean#L189) | [Details](paper4.md#L87) |
| [`lem:segram`](../../papers/paper4/paper4.tex#L1220) | [`se_core`](../FrozenCGMT/Attention/SELaw.lean#L186) | [Details](paper4.md#L87) |
| [`lem:offshell-u`](../../papers/paper4/paper4.tex#L1447) | [`lem_offshell_u`](../FrozenCGMT/Attention/OffShellU.lean#L272) | [Details](paper4.md#L101) |
| [`lem:rotinvk`](../../papers/paper4/paper4.tex#L1561) | [`lem_rotinvk`](../FrozenCGMT/Attention/RotInv.lean#L530) | [Details](paper4.md#L103) |

## Paper V

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:exchange`](../../papers/paper5/paper5.tex#L282) | [`lem_exchange`](../FrozenCGMT/Cascade/Setting.lean#L248) | [Details](paper5.md#L113) |
| [`lem:cascade`](../../papers/paper5/paper5.tex#L388) | [`lem_cascade_i`](../FrozenCGMT/Cascade/CascadeLaw.lean#L1935) | [Details](paper5.md#L141) |
| [`lem:sumrule`](../../papers/paper5/paper5.tex#L410) | [`lem_sumrule_a`](../FrozenCGMT/Cascade/Interp.lean#L62) | [Details](paper5.md#L144) |
| [`lem:onesided`](../../papers/paper5/paper5.tex#L440) | [`lem_onesided`](../FrozenCGMT/Cascade/Interp.lean#L233) | [Details](paper5.md#L145) |
| [`lem:skew_vanish`](../../papers/paper5/paper5.tex#L477) | [`lem_skew_vanish_general`](../FrozenCGMT/Cascade/SkewGeneral.lean#L62) | [Details](paper5.md#L146) |
| [`lem:compact_shells`](../../papers/paper5/paper5.tex#L1139) | [`lem_compact_shells_a`](../FrozenCGMT/Cascade/Shells.lean#L471) | [Details](paper5.md#L152) |
| [`thm:sympath_nosync`](../../papers/paper5/paper5.tex#L1169) | [`thm_sympath_nosync`](../FrozenCGMT/Cascade/SymPathNS.lean#L1198) | [Details](paper5.md#L153) |
| [`cor:gordon_nosync`](../../papers/paper5/paper5.tex#L1195) | [`cor_gordon_nosync`](../FrozenCGMT/Cascade/NoSyncCor.lean#L226) | [Details](paper5.md#L154) |
| [`cor:kbounds_nosync`](../../papers/paper5/paper5.tex#L1214) | [`cor_kbounds_nosync_selected`](../FrozenCGMT/Cascade/NoSyncCor.lean#L418) | [Details](paper5.md#L117) |
| [`thm:upper_brouwer`](../../papers/paper5/paper5.tex#L506) | [`upper_brouwer_jensen`](../FrozenCGMT/Cascade/Jensen.lean#L123) | [Details](paper5.md#L164) |
| [`thm:conc_k`](../../papers/paper5/paper5.tex#L576) | [`thm_conc_k_explicit`](../FrozenCGMT/Cascade/ConcMain.lean#L606) | [Details](paper5.md#L118) |
| [`prop:stiefel_cvx`](../../papers/paper5/paper5.tex#L611) | [`prop_stiefel_cvx_a`](../FrozenCGMT/Cascade/StiefelConv.lean#L763) | [Details](paper5.md#L168) |
| [`thm:highT`](../../papers/paper5/paper5.tex#L621) | [`thm_highT_a`](../FrozenCGMT/Cascade/HighTCube.lean#L71) | [Details](paper5.md#L169) |
| [`lem:typemod`](../../papers/paper5/paper5.tex#L894) | [`lem_typemod`](../FrozenCGMT/Cascade/TypeMod.lean#L893) | [Details](paper5.md#L119) |
| [`thm:matrix_hj_slice`](../../papers/paper5/paper5.tex#L902) | [`hj_slice_semiconcave`](../FrozenCGMT/Cascade/HJSmooth.lean#L53) | [Details](paper5.md#L173) |
| [`thm:lowerall_k`](../../papers/paper5/paper5.tex#L656) | [`thm_lowerall_k`](../FrozenCGMT/Cascade/LowerAll.lean#L327) | [Details](paper5.md#L185) |
| [`lem:functionals`](../../papers/paper5/paper5.tex#L703) | [`lem_functionals_a_psi`](../FrozenCGMT/Cascade/PsiExt.lean#L464) | [Details](paper5.md#L192) |
| [`lem:gtype`](../../papers/paper5/paper5.tex#L721) | [`lem_gtype_a`](../FrozenCGMT/Cascade/GType.lean#L286) | [Details](paper5.md#L193) |
| [`lem:usc`](../../papers/paper5/paper5.tex#L751) | [`lem_usc`](../FrozenCGMT/Cascade/Usc.lean#L524) | [Details](paper5.md#L194) |
| [`thm:matrix_typeall`](../../papers/paper5/paper5.tex#L757) | [`thm_matrix_typeall_a`](../FrozenCGMT/Cascade/TypeAllA.lean#L614) | [Details](paper5.md#L204) |
| [`cor:statbound`](../../papers/paper5/paper5.tex#L785) | [`cor_statbound`](../FrozenCGMT/Cascade/ProductCor.lean#L43) | [Details](paper5.md#L207) |
| [`lem:twopoint_k`](../../papers/paper5/paper5.tex#L825) | [`lem_twopoint_k`](../FrozenCGMT/Cascade/TwoPoint.lean#L944) | [Details](paper5.md#L209) |
| [`cor:matrix_compact`](../../papers/paper5/paper5.tex#L867) | [`cor_matrix_compact_ab`](../FrozenCGMT/Cascade/ProductCor.lean#L67) | [Details](paper5.md#L211) |
| [`lem:nuc_red`](../../papers/paper5/paper5.tex#L923) | [`lem_nuc_red_a`](../FrozenCGMT/Cascade/Product.lean#L280) | [Details](paper5.md#L215) |
| [`lem:tinquad_k`](../../papers/paper5/paper5.tex#L940) | [`lem_tinquad_k`](../FrozenCGMT/Cascade/TinQuadK.lean#L1335) | [Details](paper5.md#L216) |
| [`cor:matrix_gramshell`](../../papers/paper5/paper5.tex#L953) | [`cor_matrix_gramshell_ub`](../FrozenCGMT/Cascade/ProductCor.lean#L114) | [Details](paper5.md#L217) |
| [`thm:cubelimit`](../../papers/paper5/paper5.tex#L991) | [`thm_cubelimit`](../FrozenCGMT/Cascade/CubeLimThm.lean#L801) | [Details](paper5.md#L224) |
| [`prop:ampcube`](../../papers/paper5/paper5.tex#L1043) | [`prop_ampcube`](../FrozenCGMT/Cascade/AmpCube.lean#L611) | [Details](paper5.md#L226) |
| [`lem:logconc`](../../papers/paper5/paper5.tex#L1439) | [`lem_logconc`](../FrozenCGMT/Cascade/LogConc.lean#L923) | [Details](paper5.md#L118) |
| [`lem:finsync`](../../papers/paper5/paper5.tex#L1604) | [`lem_finsync`](../FrozenCGMT/Cascade/FinSync.lean#L378) | [Details](paper5.md#L120) |
| [`lem:ggibp`](../../papers/paper5/paper5.tex#L1616) | [`lem_ggibp`](../FrozenCGMT/Cascade/GGIbpMain.lean#L301) | [Details](paper5.md#L181) |
| [`lem:logZ`](../../papers/paper5/paper5.tex#L1628) | [`lem_logZ_explicit`](../FrozenCGMT/Cascade/LogZ.lean#L76) | [Details](paper5.md#L114) |
| [`lem:contactgg`](../../papers/paper5/paper5.tex#L1644) | [`lem_contactgg`](../FrozenCGMT/Cascade/ContactC.lean#L928) | [Details](paper5.md#L184) |
| [`lem:huber`](../../papers/paper5/paper5.tex#L1952) | [`lem_huber_explicit`](../FrozenCGMT/Cascade/PaperClaims.lean#L79) | [Details](paper5.md#L123) |
| [`lem:cavconc`](../../papers/paper5/paper5.tex#L2025) | [`H_dev`](../FrozenCGMT/Cascade/CavConc.lean#L391) | [Details](paper5.md#L196) |
| [`lem:cavoverlap`](../../papers/paper5/paper5.tex#L2047) | [`Gam_small`](../FrozenCGMT/Cascade/CavE.lean#L277) | [Details](paper5.md#L197) |
| [`lem:cavrow`](../../papers/paper5/paper5.tex#L2089) | [`rowLim_B`](../FrozenCGMT/Cascade/CavF.lean#L356) | [Details](paper5.md#L199) |
| [`lem:cavinc`](../../papers/paper5/paper5.tex#L2133) | [`old_law`](../FrozenCGMT/Cascade/CavI.lean#L85) | [Details](paper5.md#L200) |
| [`lem:cavfun`](../../papers/paper5/paper5.tex#L2161) | [`neg_vInc_div_le`](../FrozenCGMT/Cascade/CavG.lean#L102) | [Details](paper5.md#L201) |
| [`lem:cavcons`](../../papers/paper5/paper5.tex#L2185) | [`main_inc`](../FrozenCGMT/Cascade/CavJ.lean#L365) | [Details](paper5.md#L125) |
| [`lem:ampse`](../../papers/paper5/paper5.tex#L2270) | [`lem_ampse`](../FrozenCGMT/Cascade/AmpSE.lean#L1082) | [Details](paper5.md#L225) |
