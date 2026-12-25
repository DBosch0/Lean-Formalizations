# Manuscript and Lean declaration index

See the [final audit](final-audit.md) for the 187 theorem, lemma, proposition and corollary environments. This label index also includes a Paper II remark. Each row links to one checked declaration relevant to the label. For multipart results the link may cover just one component. The paper maps give the other components. An entry here does not certify equivalence.

## Paper I

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:structure`](../../paper1_dynamics.tex#L259) | [`gram_blocks`](../FrozenCGMT/Structure.lean#L53) | [Details](paper1.md#L61) |
| [`lem:stein`](../../paper1_dynamics.tex#L506) | [`sylvester_existsUnique`](../FrozenCGMT/Sylvester.lean#L79) | [Details](paper1.md#L95) |
| [`lem:signs`](../../paper1_dynamics.tex#L547) | [`inv_minBlock_pos`](../FrozenCGMT/BlockDefinite.lean#L105) | [Details](paper1.md#L55) |
| [`prop:fp-exist`](../../paper1_dynamics.tex#L584) | [`fp_exist_rows`](../FrozenCGMT/Frozen/FPExist.lean#L1447) | [Details](paper1.md#L102) |
| [`lem:B`](../../paper1_dynamics.tex#L646) | [`block_norm_ge`](../FrozenCGMT/BlockDefinite.lean#L68) | [Details](paper1.md#L51) |
| [`thm:blockdef`](../../paper1_dynamics.tex#L686) | [`saddle_existsUnique`](../FrozenCGMT/SaddleSmooth.lean#L45) | [Details](paper1.md#L54) |
| [`thm:main`](../../paper1_dynamics.tex#L721) | [`frozen_comparison_full`](../FrozenCGMT/Frozen/VarBound.lean#L606) | [Details](paper1.md#L142) |
| [`cor:rowlaw`](../../paper1_dynamics.tex#L736) | [`rowlaw_L_rows`](../FrozenCGMT/Frozen/RowMain.lean#L307) | [Details](paper1.md#L151) |
| [`cor:fp-unique`](../../paper1_dynamics.tex#L769) | [`fp_unique`](../FrozenCGMT/FixedPoint.lean#L23) | [Details](paper1.md#L98) |
| [`thm:obs`](../../paper1_dynamics.tex#L801) | [`obs_paper`](../FrozenCGMT/Annealed/Paper.lean#L272) | [Details](paper1.md#L167) |
| [`cor:obs-smooth`](../../paper1_dynamics.tex#L818) | [`obs_smooth_paper`](../FrozenCGMT/Annealed/Paper.lean#L313) | [Details](paper1.md#L167) |
| [`thm:obs-w2`](../../paper1_dynamics.tex#L871) | [`seq_joint_w2`](../FrozenCGMT/W2/JointW2.lean#L223) | [Details](paper1.md#L183) |
| [`cor:chaos`](../../paper1_dynamics.tex#L898) | [`seq_chaosJLR_quadratic`](../FrozenCGMT/W2/JointQuadratic.lean#L101) | [Details](paper1.md#L193) |
| [`lem:deriv`](../../paper1_dynamics.tex#L1000) | [`saddle_contDiff`](../FrozenCGMT/SaddleSmooth.lean#L68) | [Details](paper1.md#L54) |
| [`prop:V`](../../paper1_dynamics.tex#L1029) | [`prop_V`](../FrozenCGMT/Frozen/V.lean#L231) | [Details](paper1.md#L111) |
| [`prop:O1`](../../paper1_dynamics.tex#L1044) | [`prop_O1`](../FrozenCGMT/Frozen/O1.lean#L389) | [Details](paper1.md#L116) |
| [`prop:O2`](../../paper1_dynamics.tex#L1058) | [`prop_O2`](../FrozenCGMT/Frozen/O2.lean#L689) | [Details](paper1.md#L119) |
| [`lem:causal`](../../paper1_dynamics.tex#L1254) | [`causal_inverse_bound`](../FrozenCGMT/Causal.lean#L57) | [Details](paper1.md#L207) |
| [`lem:causal-fp`](../../paper1_dynamics.tex#L1274) | [`fp_unique`](../FrozenCGMT/MSR/FixedPoint.lean#L472) | [Details](paper1.md#L212) |
| [`thm:nonconvex`](../../paper1_dynamics.tex#L1299) | [`nonconvex_corr_full`](../FrozenCGMT/MSR/OrderCorrM.lean#L87) | [Details](paper1.md#L250) |
| [`lem:mask`](../../paper1_dynamics.tex#L1353) | [`maskedForm_cov`](../FrozenCGMT/MaskCov.lean#L67) | [Details](paper1.md#L60) |
| [`thm:sgd`](../../paper1_dynamics.tex#L1394) | [`masks_tagged`](../FrozenCGMT/MSR/TaggedMasks.lean#L178) | [Details](paper1.md#L224) |
| [`thm:longtime`](../../paper1_dynamics.tex#L1488) | [`longtime_gd`](../FrozenCGMT/MSR/LongTimeGD.lean#L583) | [Details](paper1.md#L271) |
| [`lem:gedge`](../../paper1_dynamics.tex#L1551) | [`gedge_full`](../FrozenCGMT/Gaussian/GedgeH3.lean#L574) | [Details](paper1.md#L268) |
| [`prop:Scrit`](../../paper1_dynamics.tex#L1589) | [`longtime_gd_scrit`](../FrozenCGMT/MSR/LongTimeGD.lean#L652) | [Details](paper1.md#L269) |
| [`prop:ben-bd`](../../paper1_dynamics.tex#L1689) | [`ben_src_popHyp`](../FrozenCGMT/BEN/Shift.lean#L292) | [Details](paper1.md#L291) |
| [`thm:ben-K`](../../paper1_dynamics.tex#L1705) | [`ben_K_concl`](../FrozenCGMT/BEN/Full.lean#L134) | [Details](paper1.md#L290) |
| [`lem:galerkin`](../../paper1_dynamics.tex#L1718) | [`galerkin_rate_H1_norm_exists`](../FrozenCGMT/BEN/PicardGlobal.lean#L454) | [Details](paper1.md#L296) |
| [`thm:ben-ct`](../../paper1_dynamics.tex#L1728) | [`ben_ct`](../FrozenCGMT/BEN/CtInstances.lean#L182) | [Details](paper1.md#L305) |
| [`prop:ben-principle`](../../paper1_dynamics.tex#L1802) | [`ben_saddle_dom_src`](../FrozenCGMT/BEN/PrincipleDomain.lean#L292) | [Details](paper1.md#L286) |
| [`prop:reg-bd`](../../paper1_dynamics.tex#L1816) | [`popHypReg`](../FrozenCGMT/BEN/Reg.lean#L268) | [Details](paper1.md#L317) |
| [`thm:reg`](../../paper1_dynamics.tex#L1828) | [`reg_ct`](../FrozenCGMT/BEN/CtInstances.lean#L194) | [Details](paper1.md#L305) |
| [`lem:gfstab`](../../paper1_dynamics.tex#L1846) | [`gfstab_general`](../FrozenCGMT/Convex/MonoFlow.lean#L480) | [Details](paper1.md#L309) |
| [`thm:convex`](../../paper1_dynamics.tex#L1857) | [`convexGenY_a`](../FrozenCGMT/Convex/GenLossCtY.lean#L30) | [Details](paper1.md#L319) |
| [`lem:apriori`](../../paper1_dynamics.tex#L2476) | [`apriori_ann_q`](../FrozenCGMT/General/AprioriAnnQ.lean#L38) | [Details](paper1.md#L129) |
| [`lem:var`](../../paper1_dynamics.tex#L2489) | [`var_rowAvgL_diff`](../FrozenCGMT/Annealed/VarDiff.lean#L118) | [Details](paper1.md#L139) |
| [`lem:regs`](../../paper1_dynamics.tex#L2524) | [`O1_integral_eq`](../FrozenCGMT/General/RegsC1.lean#L196) | [Details](paper1.md#L118) |
| [`lem:crossing`](../../paper1_dynamics.tex#L2581) | [`lem_crossing`](../FrozenCGMT/Estimates/Expectation.lean#L579) | [Details](paper1.md#L133) |
| [`lem:firstorder`](../../paper1_dynamics.tex#L2653) | [`lem_firstorder`](../FrozenCGMT/Estimates/Expectation.lean#L633) | [Details](paper1.md#L136) |
| [`lem:psiold`](../../paper1_dynamics.tex#L3320) | [`hasFDerivAt_psiOld`](../FrozenCGMT/Gaussian/GordonAux.lean#L753) | [Details](paper1.md#L340) |
| [`lem:reduction`](../../paper1_dynamics.tex#L3341) | [`gordon_reduction`](../FrozenCGMT/Gaussian/GordonAux.lean#L1223) | [Details](paper1.md#L340) |
| [`prop:gordon`](../../paper1_dynamics.tex#L3354) | [`prop_gordon`](../FrozenCGMT/Gaussian/GordonValue.lean#L1838) | [Details](paper1.md#L342) |
| [`prop:ridge-bd`](../../paper1_dynamics.tex#L3480) | [`ridge_hess_inv`](../FrozenCGMT/Ridge/Action.lean#L287) | [Details](paper1.md#L328) |
| [`prop:svd`](../../paper1_dynamics.tex#L3496) | [`exists_svd`](../FrozenCGMT/Ridge/SVD.lean#L41) | [Details](paper1.md#L329) |
| [`prop:mp`](../../paper1_dynamics.tex#L3506) | [`ridge_mp_all`](../FrozenCGMT/Ridge/MPIdentLow.lean#L577) | [Details](paper1.md#L332) |
| [`thm:ridge`](../../paper1_dynamics.tex#L3533) | [`ridge_concl`](../FrozenCGMT/Ridge/Action.lean#L294) | [Details](paper1.md#L328) |

## Paper II

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:cov`](../../paper2_static.tex#L291) | [`lem_cov`](../FrozenCGMT/Static/Cov.lean#L115) | [Details](paper2.md#L145) |
| [`prop:rsb`](../../paper2_static.tex#L428) | [`random_interp`](../FrozenCGMT/Static/RandomBounds.lean#L18) | [Details](paper2.md#L131) |
| [`lem:mcs`](../../paper2_static.tex#L497) | [`mcs_sym`](../FrozenCGMT/Static/Shell.lean#L188) | [Details](paper2.md#L161) |
| [`thm:rsb`](../../paper2_static.tex#L538) | [`random_rsb`](../FrozenCGMT/Static/RandomLandscape.lean#L76) | [Details](paper2.md#L131) |
| [`cor:rsb-gap`](../../paper2_static.tex#L594) | [`random_shell_bounds`](../FrozenCGMT/Static/RandomBounds.lean#L175) | [Details](paper2.md#L131) |
| [`lem:skewdec`](../../paper2_static.tex#L691) | [`skewdec_law`](../FrozenCGMT/Static/SkewLaw.lean#L84) | [Details](paper2.md#L182) |
| [`cor:intra`](../../paper2_static.tex#L718) | [`basin_average`](../FrozenCGMT/Static/BasinAverage.lean#L8) | [Details](paper2.md#L110) |
| [`prop:crossing`](../../paper2_static.tex#L752) | [`shell_crossing`](../FrozenCGMT/Static/ShellCrossing.lean#L101) | [Details](paper2.md#L133) |
| [`cor:spacing`](../../paper2_static.tex#L803) | [`shell_crossing`](../FrozenCGMT/Static/ShellCrossing.lean#L101) | [Details](paper2.md#L133) |
| [`thm:panchenko`](../../paper2_static.tex#L867) | [`panchenko_psd`](../FrozenCGMT/Static/SingularGG.lean#L62) | [Details](paper2.md#L114) |
| [`thm:mgordon`](../../paper2_static.tex#L895) | [`thm_mgordon`](../FrozenCGMT/Static/MGordonQuant.lean#L1977) | [Details](paper2.md#L115) |
| [`prop:counter`](../../paper2_static.tex#L1086) | [`prop_counter`](../FrozenCGMT/Static/Counter.lean#L1400) | [Details](paper2.md#L116) |
| [`thm:offshell`](../../paper2_static.tex#L1123) | [`thm_offshell`](../FrozenCGMT/Static/Separated.lean#L206) | [Details](paper2.md#L117) |
| [`lem:offshell`](../../paper2_static.tex#L1138) | [`offshell_identity`](../FrozenCGMT/Static/OffShell.lean#L72) | [Details](paper2.md#L118) |
| [`lem:gg`](../../paper2_static.tex#L1812) | [`countable_gg`](../FrozenCGMT/Static/CountableGG.lean#L116) | [Details](paper2.md#L134) |
| [`lem:near`](../../paper2_static.tex#L1880) | [`lem_near`](../FrozenCGMT/Static/Near.lean#L191) | [Details](paper2.md#L220) |
| [`lem:tourn`](../../paper2_static.tex#L1924) | [`exists_transitive`](../FrozenCGMT/Static/Tournament.lean#L17) | [Details](paper2.md#L221) |
| [`prop:sym`](../../paper2_static.tex#L1936) | [`prop_sym`](../FrozenCGMT/Static/Panchenko.lean#L496) | [Details](paper2.md#L123) |

## Paper III

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:process`](../../paper3.tex#L218) | [`process_rows_gaussian`](../FrozenCGMT/Limit/ProcessLaw.lean#L15) | [Details](paper3.md#L116) |
| [`lem:mp`](../../paper3.tex#L284) | [`lem_mp`](../FrozenCGMT/Limit/MP.lean#L1181) | [Details](paper3.md#L118) |
| [`prop:code`](../../paper3.tex#L334) | [`prop_code`](../FrozenCGMT/Limit/PureCode.lean#L1475) | [Details](paper3.md#L123) |
| [`lem:radial`](../../paper3.tex#L519) | [`lem_radial`](../FrozenCGMT/Limit/Radial.lean#L1572) | [Details](paper3.md#L126) |
| [`prop:remclass`](../../paper3.tex#L554) | [`prop_remclass`](../FrozenCGMT/Limit/RemClass.lean#L1570) | [Details](paper3.md#L127) |
| [`thm:secmom`](../../paper3.tex#L674) | [`thm_secmom`](../FrozenCGMT/Limit/SecMom.lean#L266) | [Details](paper3.md#L129) |
| [`cor:secmom`](../../paper3.tex#L704) | [`cor_secmom`](../FrozenCGMT/Limit/SecMom.lean#L399) | [Details](paper3.md#L130) |
| [`cor:restricted`](../../paper3.tex#L729) | [`cor_restricted`](../FrozenCGMT/Limit/SecMom.lean#L678) | [Details](paper3.md#L132) |
| [`prop:fixedcode`](../../paper3.tex#L758) | [`prop_fixedcode_a`](../FrozenCGMT/Limit/SecMom.lean#L1839) | [Details](paper3.md#L133) |
| [`lem:qradial`](../../paper3.tex#L857) | [`lem_qradial`](../FrozenCGMT/Limit/QRadial.lean#L2055) | [Details](paper3.md#L135) |
| [`thm:spectral`](../../paper3.tex#L909) | [`spectral_product`](../FrozenCGMT/Limit/SpectralIII.lean#L571) | [Details](paper3.md#L138) |
| [`cor:spectral`](../../paper3.tex#L944) | [`cor_spectral`](../FrozenCGMT/Limit/CorSpectral.lean#L638) | [Details](paper3.md#L139) |
| [`prop:allcodes`](../../paper3.tex#L969) | [`prop_allcodes_a`](../FrozenCGMT/Limit/AllCodes.lean#L391) | [Details](paper3.md#L140) |
| [`lem:pairangle`](../../paper3.tex#L1001) | [`lem_pairangle`](../FrozenCGMT/Limit/PairAngle.lean#L369) | [Details](paper3.md#L141) |
| [`thm:spread`](../../paper3.tex#L1031) | [`thm_spread`](../FrozenCGMT/Limit/Spread.lean#L957) | [Details](paper3.md#L143) |
| [`prop:remclassq`](../../paper3.tex#L1075) | [`prop_remclassq`](../FrozenCGMT/Limit/RemClassQ.lean#L1249) | [Details](paper3.md#L136) |
| [`prop:finiterank`](../../paper3.tex#L1093) | [`prop_finiterank`](../FrozenCGMT/Limit/FiniteRank.lean#L1353) | [Details](paper3.md#L137) |
| [`lem:ranktwo`](../../paper3.tex#L1139) | [`ranktwo_extended`](../FrozenCGMT/Limit/RankExtended.lean#L19) | [Details](paper3.md#L142) |
| [`lem:mpinv`](../../paper3.tex#L1233) | [`lem_mpinv`](../FrozenCGMT/Limit/MP.lean#L785) | [Details](paper3.md#L119) |
| [`lem:rootrep`](../../paper3.tex#L1253) | [`lem_rootrep`](../FrozenCGMT/Limit/MP.lean#L1818) | [Details](paper3.md#L120) |
| [`thm:twophase`](../../paper3.tex#L1288) | [`thm_twophase`](../FrozenCGMT/Limit/MP.lean#L2095) | [Details](paper3.md#L121) |
| [`thm:edgeub`](../../paper3.tex#L1316) | [`thm_edgeub`](../FrozenCGMT/Limit/Planted.lean#L398) | [Details](paper3.md#L145) |
| [`prop:plantedub`](../../paper3.tex#L1377) | [`random_upper`](../FrozenCGMT/Limit/PlantedRandom.lean#L149) | [Details](paper3.md#L146) |
| [`thm:cubelm`](../../paper3.tex#L1426) | [`thm_cubelm`](../FrozenCGMT/Limit/CubeLM.lean#L1548) | [Details](paper3.md#L148) |
| [`lem:lifted1`](../../paper3.tex#L1476) | [`lem_lifted1`](../FrozenCGMT/Limit/Cube.lean#L1177) | [Details](paper3.md#L149) |
| [`prop:cubelift`](../../paper3.tex#L1492) | [`prop_cubelift`](../FrozenCGMT/Limit/Cube.lean#L2184) | [Details](paper3.md#L150) |
| [`prop:cube1rsb`](../../paper3.tex#L1540) | [`cube1rsb_optimum`](../FrozenCGMT/Limit/Cube.lean#L2701) | [Details](paper3.md#L151) |
| [`prop:cubesm`](../../paper3.tex#L1610) | [`prop_cubesm`](../FrozenCGMT/Limit/CubeSM.lean#L366) | [Details](paper3.md#L152) |
| [`lem:interp`](../../paper3.tex#L1690) | [`lem_interp`](../FrozenCGMT/Limit/Transport.lean#L612) | [Details](paper3.md#L159) |
| [`prop:deriv`](../../paper3.tex#L1727) | [`prop_deriv`](../FrozenCGMT/Limit/Transport.lean#L1174) | [Details](paper3.md#L160) |
| [`cor:monotone`](../../paper3.tex#L1758) | [`cor_monotone`](../FrozenCGMT/Limit/Transport.lean#L1631) | [Details](paper3.md#L161) |
| [`thm:path`](../../paper3.tex#L1780) | [`thm_path`](../FrozenCGMT/Limit/Transport.lean#L2468) | [Details](paper3.md#L162) |
| [`cor:bounds`](../../paper3.tex#L1830) | [`cor_bounds`](../FrozenCGMT/Limit/Transport.lean#L2807) | [Details](paper3.md#L164) |
| [`thm:char`](../../paper3.tex#L1850) | [`characteristic_iff`](../FrozenCGMT/Limit/Level.lean#L257) | [Details](paper3.md#L165) |
| [`prop:fourpoint`](../../paper3.tex#L1888) | [`prop_fourpoint`](../FrozenCGMT/Limit/Transport.lean#L4143) | [Details](paper3.md#L166) |
| [`prop:inner`](../../paper3.tex#L1945) | [`prop_inner_feasible`](../FrozenCGMT/Limit/Transport.lean#L3780) | [Details](paper3.md#L167) |
| [`thm:sympath`](../../paper3.tex#L2009) | [`thm_sympath_nosync`](../FrozenCGMT/Cascade/SymPathNS.lean#L1198) | [Details](paper3.md#L168) |
| [`cor:kbounds`](../../paper3.tex#L2059) | [`cor_kbounds_nosync_selected`](../FrozenCGMT/Cascade/NoSyncCor.lean#L418) | [Details](paper3.md#L454) |
| [`prop:cone`](../../paper3.tex#L2082) | [`prop_cone`](../FrozenCGMT/Limit/SymPath.lean#L2028) | [Details](paper3.md#L170) |
| [`prop:fm`](../../paper3.tex#L2122) | [`prop_fm`](../FrozenCGMT/Limit/Codes.lean#L459) | [Details](paper3.md#L124) |
| [`cor:secmompos`](../../paper3.tex#L2143) | [`cor_secmompos`](../FrozenCGMT/Limit/SecMom.lean#L630) | [Details](paper3.md#L131) |
| [`prop:rotinv`](../../paper3.tex#L2153) | [`prop_rotinv`](../FrozenCGMT/Limit/Codes.lean#L2711) | [Details](paper3.md#L125) |
| [`thm:hierid`](../../paper3.tex#L2214) | [`thm_hierid_random`](../FrozenCGMT/Limit/HierLandscape.lean#L157) | [Details](paper3.md#L172) |
| [`cor:hierub`](../../paper3.tex#L2240) | [`cor_hierub_random`](../FrozenCGMT/Limit/HierLandscape.lean#L222) | [Details](paper3.md#L173) |
| [`lem:hiercode`](../../paper3.tex#L2254) | [`lem_hiercode_closed`](../FrozenCGMT/Limit/HierZero.lean#L35) | [Details](paper3.md#L174) |
| [`thm:hiersupinf`](../../paper3.tex#L2287) | [`thm_hiersupinf_closed`](../FrozenCGMT/Limit/HierZero.lean#L125) | [Details](paper3.md#L175) |
| [`prop:hiercoupled`](../../paper3.tex#L2371) | [`prop_hiercoupled`](../FrozenCGMT/Limit/HierCoup.lean#L688) | [Details](paper3.md#L176) |
| [`prop:frozenkm`](../../paper3.tex#L2478) | [`prop_frozenkm`](../FrozenCGMT/Limit/Perceptron.lean#L585) | [Details](paper3.md#L154) |
| [`lem:frozenred`](../../paper3.tex#L2519) | [`lem_frozenred`](../FrozenCGMT/Limit/Perceptron.lean#L2481) | [Details](paper3.md#L155) |
| [`cor:frozencap`](../../paper3.tex#L2540) | [`cor_frozencap`](../FrozenCGMT/Limit/Perceptron.lean#L3067) | [Details](paper3.md#L156) |
| [`prop:percval`](../../paper3.tex#L2562) | [`prop_percval`](../FrozenCGMT/Limit/Perceptron.lean#L5417) | [Details](paper3.md#L157) |
| [`cor:hiersign`](../../paper3.tex#L2626) | [`cor_hiersign`](../FrozenCGMT/Limit/HierSign.lean#L408) | [Details](paper3.md#L177) |
| [`prop:hierend`](../../paper3.tex#L2646) | [`prop_hierend_random`](../FrozenCGMT/Limit/HierLandscape.lean#L237) | [Details](paper3.md#L178) |
| [`cor:hierend`](../../paper3.tex#L2659) | [`cor_hierend`](../FrozenCGMT/Limit/Hier.lean#L983) | [Details](paper3.md#L179) |
| [`prop:rootcond`](../../paper3.tex#L2695) | [`prop_rootcond_b_gaussian`](../FrozenCGMT/Limit/EdgeEndpoints.lean#L50) | [Details](paper3.md#L183) |
| [`prop:jointrep`](../../paper3.tex#L2735) | [`original_weak_gaussian`](../FrozenCGMT/Limit/EdgeEndpoints.lean#L23) | [Details](paper3.md#L184) |
| [`prop:auxrep`](../../paper3.tex#L2850) | [`auxiliary_pair`](../FrozenCGMT/Limit/ReplicaAuxiliary.lean#L77) | [Details](paper3.md#L185) |
| [`prop:hierad`](../../paper3.tex#L3502) | [`prop_hierad_random`](../FrozenCGMT/Limit/HierLandscape.lean#L188) | [Details](paper3.md#L180) |
| [`lem:frozen`](../../paper3.tex#L3531) | [`lem_frozen_a`](../FrozenCGMT/Limit/HierSupInf.lean#L1075) | [Details](paper3.md#L181) |
| [`cor:hierad`](../../paper3.tex#L3572) | [`cor_hierad_exists`](../FrozenCGMT/Limit/AdaptivePath.lean#L76) | [Details](paper3.md#L182) |

## Paper IV

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:gram`](../../paper4.tex#L214) | [`lem_gram`](../FrozenCGMT/Attention/Model.lean#L472) | [Details](paper4.md#L77) |
| [`thm:lb`](../../paper4.tex#L279) | [`thm_lb`](../FrozenCGMT/Attention/Uncond.lean#L235) | [Details](paper4.md#L79) |
| [`prop:explicit`](../../paper4.tex#L323) | [`prop_explicit`](../FrozenCGMT/Attention/Upper.lean#L497) | [Details](paper4.md#L80) |
| [`prop:linub`](../../paper4.tex#L354) | [`prop_linub`](../FrozenCGMT/Attention/LinUB.lean#L178) | [Details](paper4.md#L82) |
| [`lem:rotinv`](../../paper4.tex#L373) | [`lem_rotinv`](../FrozenCGMT/Attention/RotInv.lean#L660) | [Details](paper4.md#L81) |
| [`prop:ampub`](../../paper4.tex#L412) | [`prop_ampub_bdd`](../FrozenCGMT/Attention/AmpUB.lean#L22) | [Details](paper4.md#L85) |
| [`cor:uncond`](../../paper4.tex#L444) | [`cor_uncond_full`](../FrozenCGMT/Attention/Uncond.lean#L321) | [Details](paper4.md#L97) |
| [`cor:localise`](../../paper4.tex#L475) | [`cor_localise_pos`](../FrozenCGMT/Attention/Uncond.lean#L420) | [Details](paper4.md#L98) |
| [`lem:se-fixed`](../../paper4.tex#L625) | [`lem_se_fixed`](../FrozenCGMT/Attention/SEFixed.lean#L284) | [Details](paper4.md#L88) |
| [`prop:amp`](../../paper4.tex#L639) | [`prop_amp`](../FrozenCGMT/Attention/SEFixed.lean#L449) | [Details](paper4.md#L89) |
| [`thm:limit`](../../paper4.tex#L662) | [`thm_limit`](../FrozenCGMT/Attention/LimitThm.lean#L204) | [Details](paper4.md#L95) |
| [`lem:jump`](../../paper4.tex#L709) | [`lem_jump_a`](../FrozenCGMT/Attention/Jump.lean#L234) | [Details](paper4.md#L92) |
| [`prop:noconv`](../../paper4.tex#L728) | [`prop_noconv_a`](../FrozenCGMT/Attention/Jump.lean#L3172) | [Details](paper4.md#L93) |
| [`cor:noconv`](../../paper4.tex#L753) | [`cor_noconv`](../FrozenCGMT/Attention/Jump.lean#L3487) | [Details](paper4.md#L94) |
| [`thm:lbk`](../../paper4.tex#L886) | [`thm_lbk`](../FrozenCGMT/Attention/LowerBoundK.lean#L309) | [Details](paper4.md#L102) |
| [`prop:linubk`](../../paper4.tex#L906) | [`prop_linubk`](../FrozenCGMT/Attention/LinUB.lean#L63) | [Details](paper4.md#L104) |
| [`prop:ampubk`](../../paper4.tex#L923) | [`prop_ampubk_bdd`](../FrozenCGMT/Attention/AmpK.lean#L21) | [Details](paper4.md#L106) |
| [`lem:softprox`](../../paper4.tex#L1152) | [`softProx_adm`](../FrozenCGMT/Attention/Amp.lean#L249) | [Details](paper4.md#L86) |
| [`lem:explore`](../../paper4.tex#L1167) | [`explore`](../FrozenCGMT/Attention/Explore.lean#L289) | [Details](paper4.md#L87) |
| [`prop:ach`](../../paper4.tex#L1190) | [`ach_riskK`](../FrozenCGMT/Attention/AchGen.lean#L189) | [Details](paper4.md#L87) |
| [`lem:segram`](../../paper4.tex#L1220) | [`se_core`](../FrozenCGMT/Attention/SELaw.lean#L186) | [Details](paper4.md#L87) |
| [`lem:offshell-u`](../../paper4.tex#L1447) | [`lem_offshell_u`](../FrozenCGMT/Attention/OffShellU.lean#L272) | [Details](paper4.md#L101) |
| [`lem:rotinvk`](../../paper4.tex#L1561) | [`lem_rotinvk`](../FrozenCGMT/Attention/RotInv.lean#L530) | [Details](paper4.md#L103) |

## Paper V

| Manuscript | Lean declaration | Claim map |
|---|---|---|
| [`lem:exchange`](../../paper5.tex#L265) | [`lem_exchange`](../FrozenCGMT/Cascade/Setting.lean#L248) | [Details](paper5.md#L113) |
| [`lem:cascade`](../../paper5.tex#L370) | [`lem_cascade_i`](../FrozenCGMT/Cascade/CascadeLaw.lean#L1935) | [Details](paper5.md#L141) |
| [`lem:sumrule`](../../paper5.tex#L402) | [`lem_sumrule_a`](../FrozenCGMT/Cascade/Interp.lean#L62) | [Details](paper5.md#L144) |
| [`lem:onesided`](../../paper5.tex#L466) | [`lem_onesided`](../FrozenCGMT/Cascade/Interp.lean#L233) | [Details](paper5.md#L145) |
| [`lem:skew_vanish`](../../paper5.tex#L503) | [`lem_skew_vanish_general`](../FrozenCGMT/Cascade/SkewGeneral.lean#L62) | [Details](paper5.md#L146) |
| [`lem:compact_shells`](../../paper5.tex#L597) | [`lem_compact_shells_a`](../FrozenCGMT/Cascade/Shells.lean#L471) | [Details](paper5.md#L152) |
| [`thm:sympath_nosync`](../../paper5.tex#L627) | [`thm_sympath_nosync`](../FrozenCGMT/Cascade/SymPathNS.lean#L1198) | [Details](paper5.md#L153) |
| [`cor:gordon_nosync`](../../paper5.tex#L657) | [`cor_gordon_nosync`](../FrozenCGMT/Cascade/NoSyncCor.lean#L226) | [Details](paper5.md#L154) |
| [`cor:kbounds_nosync`](../../paper5.tex#L676) | [`cor_kbounds_nosync_selected`](../FrozenCGMT/Cascade/NoSyncCor.lean#L418) | [Details](paper5.md#L117) |
| [`thm:upper_brouwer`](../../paper5.tex#L705) | [`upper_brouwer_jensen`](../FrozenCGMT/Cascade/Jensen.lean#L123) | [Details](paper5.md#L164) |
| [`thm:conc_k`](../../paper5.tex#L778) | [`thm_conc_k_explicit`](../FrozenCGMT/Cascade/ConcMain.lean#L606) | [Details](paper5.md#L118) |
| [`prop:stiefel_cvx`](../../paper5.tex#L813) | [`prop_stiefel_cvx_a`](../FrozenCGMT/Cascade/StiefelConv.lean#L763) | [Details](paper5.md#L168) |
| [`thm:highT`](../../paper5.tex#L823) | [`thm_highT_a`](../FrozenCGMT/Cascade/HighTCube.lean#L71) | [Details](paper5.md#L169) |
| [`lem:typemod`](../../paper5.tex#L871) | [`lem_typemod`](../FrozenCGMT/Cascade/TypeMod.lean#L893) | [Details](paper5.md#L119) |
| [`thm:matrix_hj_slice`](../../paper5.tex#L883) | [`hj_slice_semiconcave`](../FrozenCGMT/Cascade/HJSmooth.lean#L53) | [Details](paper5.md#L173) |
| [`thm:lowerall_k`](../../paper5.tex#L954) | [`thm_lowerall_k`](../FrozenCGMT/Cascade/LowerAll.lean#L327) | [Details](paper5.md#L185) |
| [`lem:functionals`](../../paper5.tex#L992) | [`lem_functionals_a_psi`](../FrozenCGMT/Cascade/PsiExt.lean#L464) | [Details](paper5.md#L192) |
| [`lem:gtype`](../../paper5.tex#L1043) | [`lem_gtype_a`](../FrozenCGMT/Cascade/GType.lean#L286) | [Details](paper5.md#L193) |
| [`lem:usc`](../../paper5.tex#L1092) | [`lem_usc`](../FrozenCGMT/Cascade/Usc.lean#L524) | [Details](paper5.md#L194) |
| [`thm:matrix_typeall`](../../paper5.tex#L1113) | [`thm_matrix_typeall_a`](../FrozenCGMT/Cascade/TypeAllA.lean#L614) | [Details](paper5.md#L204) |
| [`cor:statbound`](../../paper5.tex#L1142) | [`cor_statbound`](../FrozenCGMT/Cascade/ProductCor.lean#L43) | [Details](paper5.md#L207) |
| [`lem:twopoint_k`](../../paper5.tex#L1170) | [`lem_twopoint_k`](../FrozenCGMT/Cascade/TwoPoint.lean#L944) | [Details](paper5.md#L209) |
| [`cor:matrix_compact`](../../paper5.tex#L1212) | [`cor_matrix_compact_ab`](../FrozenCGMT/Cascade/ProductCor.lean#L67) | [Details](paper5.md#L211) |
| [`lem:nuc_red`](../../paper5.tex#L1264) | [`lem_nuc_red_a`](../FrozenCGMT/Cascade/Product.lean#L280) | [Details](paper5.md#L215) |
| [`lem:tinquad_k`](../../paper5.tex#L1297) | [`lem_tinquad_k`](../FrozenCGMT/Cascade/TinQuadK.lean#L1335) | [Details](paper5.md#L216) |
| [`cor:matrix_gramshell`](../../paper5.tex#L1347) | [`cor_matrix_gramshell_ub`](../FrozenCGMT/Cascade/ProductCor.lean#L114) | [Details](paper5.md#L217) |
| [`thm:cubelimit`](../../paper5.tex#L1380) | [`thm_cubelimit`](../FrozenCGMT/Cascade/CubeLimThm.lean#L801) | [Details](paper5.md#L224) |
| [`prop:ampcube`](../../paper5.tex#L1431) | [`prop_ampcube`](../FrozenCGMT/Cascade/AmpCube.lean#L611) | [Details](paper5.md#L226) |
| [`lem:logconc`](../../paper5.tex#L1592) | [`lem_logconc`](../FrozenCGMT/Cascade/LogConc.lean#L923) | [Details](paper5.md#L118) |
| [`lem:finsync`](../../paper5.tex#L1757) | [`lem_finsync`](../FrozenCGMT/Cascade/FinSync.lean#L378) | [Details](paper5.md#L120) |
| [`lem:ggibp`](../../paper5.tex#L1769) | [`lem_ggibp`](../FrozenCGMT/Cascade/GGIbpMain.lean#L301) | [Details](paper5.md#L181) |
| [`lem:logZ`](../../paper5.tex#L1781) | [`lem_logZ_explicit`](../FrozenCGMT/Cascade/LogZ.lean#L76) | [Details](paper5.md#L114) |
| [`lem:contactgg`](../../paper5.tex#L1797) | [`lem_contactgg`](../FrozenCGMT/Cascade/ContactC.lean#L928) | [Details](paper5.md#L184) |
| [`lem:huber`](../../paper5.tex#L1862) | [`lem_huber_explicit`](../FrozenCGMT/Cascade/PaperClaims.lean#L79) | [Details](paper5.md#L123) |
| [`lem:cavconc`](../../paper5.tex#L1935) | [`H_dev`](../FrozenCGMT/Cascade/CavConc.lean#L391) | [Details](paper5.md#L196) |
| [`lem:cavoverlap`](../../paper5.tex#L1957) | [`Gam_small`](../FrozenCGMT/Cascade/CavE.lean#L277) | [Details](paper5.md#L197) |
| [`lem:cavrow`](../../paper5.tex#L1999) | [`rowLim_B`](../FrozenCGMT/Cascade/CavF.lean#L356) | [Details](paper5.md#L199) |
| [`lem:cavinc`](../../paper5.tex#L2043) | [`old_law`](../FrozenCGMT/Cascade/CavI.lean#L85) | [Details](paper5.md#L200) |
| [`lem:cavfun`](../../paper5.tex#L2071) | [`neg_vInc_div_le`](../FrozenCGMT/Cascade/CavG.lean#L102) | [Details](paper5.md#L201) |
| [`lem:cavcons`](../../paper5.tex#L2095) | [`main_inc`](../FrozenCGMT/Cascade/CavJ.lean#L365) | [Details](paper5.md#L125) |
| [`lem:ampse`](../../paper5.tex#L2180) | [`lem_ampse`](../FrozenCGMT/Cascade/AmpSE.lean#L1082) | [Details](paper5.md#L225) |
