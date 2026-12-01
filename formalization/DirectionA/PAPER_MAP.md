# PDF 与 Lean 覆盖对应

状态：**v0.42.0 已处理最后记录的三项边界旁注：性质闭包反例、允许孤点后实际图类上确界1、零权重刚性反例；另以P₃的精确β/期望澄清原文森林取等措辞。此前A1–A6主要结果、全部数表及最优集计数已验证。当前已记录的未完成数学项目清单为空，原句读法与修正说明见BOUNDARY_NOTES.md。**

| PDF 章节 / 命题 | 状态 | 对应声明或剩余工作 |
| --- | --- | --- |
| A1.1–A1.8 主要定理 | 主要定理复用，固定k渐近与逐图差异另已验证 | `DominationTransfer` 的转移、精确常数、夹逼、整数通项、着色、孤立点修正；固定k渐近及cor(C₄,2)的森林/二部严格差异由本工程验证 |
| A2.3.2 完整预算链 | 已验证 | `allocation_budget`，实际最小支配数、实际 beta、排列期望 |
| A2.3.3 排列交换刚性 | 已验证双向条件 | `prefix_exchange_equation`、`finite_threshold_rigidity`、`positive_selection_equality_iff`；条件用等价的“每条边端点真孪生且权重相同”表述，`core_reachable_iff` 识别实际核心完全分量 |
| A2.5.1 一般图等号分类 | 内在分解及外给实际分量同构的双向等价均已验证 | `equality_iff_optimal_corona_core`、`every_vertex_in_corona_component`；`equality_iff_optimal_corona_components`补齐外给最优叶冠分量同构到真实整图取等的反向接口，不要求分配证书输入 |
| A2.5.1.1 全部最优整数参数 | 已验证 | `all_optimal_parameters`、`optimal_parameters_within_one`，包括 k=0 和整数根并列条件 |
| A2.5.2 夹逼性质的共同等号结构 | 已验证内在分解表述 | `sandwich_equality_iff_corona_core`；只用包含退化图与禁止 K_(k+2) 的夹逼条件，不额外要求遗传性或分量并封闭性 |
| A2.5.3 全部最优集与全局计数 | 单分量分类及全局分量乘积均已验证 | `corona_all_optima`、`number_of_actual_corona_optima`；`actualKOptimaComponentEquiv`给真实全局/局部最优集双射；`equality_actualKOptima_corona_product`从实际取等推出∏binom(m_c,k+1)，允许混合参数及空图 |
| A3.O.9 局部与选择公共预算 | 已验证 | `allocation_budget` |
| A3 的排列有限平均收益界 | 已验证 | `prefix_score_difference` 无取等假设；`repair_average_gain` 对任意双射成立；`allocation_repair_gain` 直接支付真实图亏损 |
| A3 的具体局部交换与真实权重差 | 已验证 | `localSwap_involutive`、`localSwap_preserves_sum`、`graph_before_swap_other`、`localSwap_absolute_difference`；局部相邻并非全图相邻，正反方向均处理 |
| A3 的局部顺序均匀律 | 已验证 | `relativeOrder_hits_equal`、`relativeOrder_uniform_sum`、`activeEdgeJump_local`、`local_relative_jump_bound`、`allocation_local_relative_gain`；全图排列数消去，归一化只含局部 r! |
| A3.O.10 前缀概率与实际图收益积分 | 已验证 | `prefixOrders_card`、`conditionalPrefixProbability_formula`、`adjacentPrefixAverage_eq_integral`、`activeEdgeJump_eq_prefixStatistic`、`local_graph_gain_eq_integral`、`allocation_graph_integral_gain`；相邻概率 2/r，指定前缀条件概率 1/[(r−1)binom(r−2,s)]；平均修复收益等于实际阈值差积分除以 r |
| A3.O.11 专属邻点的条件求和与积分下界 | 已验证并接入实际图收益 | `prefixMixture_insert`、`prefixMixture_restrict`、`prefixMixture_inter_card_event`、`threshold_coordinate_abs_lower`、`threshold_mixture_lower`、`threshold_integral_lower`、`graph_prefix_integral_lower_one_side`；两事件互斥、k=0 边界均处理 |
| A3 的两个阈值事件共同命中精确概率 O.6 | 已验证一般公式 | `threeBlockFiber_card`、`jointPrefixFiber_card`、`jointPrefixIntegral_formula`；对任意实际有限邻点子集按共同/专属三块显式计数，保留全部指标约束，并连接真实区间积分 |
| A3.O.7 实际图单边交换精确收益 | 已验证 | `threshold_integral_exact_over`、`graph_prefix_integral_exact`、`actual_repair_average_exact`；非负权重及 k<端点核心度时，实际平均正修复收益等于 [w_u/d_u+w_v/d_v−2min(w_u,w_v)J]/r |
| A3.O.7 全部模式最小值 λ* | 已验证 | `exactGainPatterns_nonempty`、`jointPatternGain_uniform_lower`、`minimumExactGain_pos`、`good_edge_minimumExactGain`；所有允许最优参数与非孪生模式均有统一正下界，并连接实际图收益 |
| A3 非真孪生好边的粗定量刚性 | 已验证阶乘强度版本 | `threshold_difference_witness`、`realize_prefix_jump`、`non_twin_local_margin`、`good_edge_deficit_margin`、`near_equality_good_edges_twins`；1≤2(2Δ)!𝔡，不宣称论文的多项式收益 |
| A3 的幂函数积分与两事件解析量 | 已验证 | `betaMoment_factorial`、`bernsteinMass_integral`、`bernsteinMass_weighted_integral`、`switchIntegral_formula`，均是 mathlib 的真实区间积分，k=0 省去第二事件 |
| A3.O.12 逐边实际图收益的多项式下界 | 已验证 | `graph_polynomial_gain_one_side`、`graph_integral_gain_comm`、`non_twin_graph_polynomial_gain`、`allocation_polynomial_budget`；两端核心度在 [2k+2,D]、权重至少 w₋，非真孪生边的实际收益至少 w₋(k+1)/[4D(D²−1)] |
| A3.O.13 不交局部块的多块修复预算 | 统一 λ₀ 与精确 λ* 版本均已验证 | `disjoint_good_exact_surplus`、`exists_defect_packing_exact_budget`；实际同时修复、极大打包与 T₀≥λ*数量，无事件独立性假设 |
| A3.O.14 的极大不交族与相交覆盖 | 已验证 | `exists_maximal_block_packing`、`maximal_packing_covers_nonempty`、`exists_defect_packing_budget`；实际候选族的每个局部块与某个已选块相交，已选族满足公共收益预算 |
| A3.O.14 的半径 3 候选端点覆盖与计数 | 已验证实际图版本 | `edgeStates_card_bound`、`mem_edgeRadius_iff_walk`、`overlapping_blocks_radius_three`、`packing_endpoints_card_bound`、`packing_endpoints_card_bound_restrict`；半径集合等价于实际诱导图短游走，候选端点数≤h(D)\|𝓕\|；全部非干净好点的分类连接见下行 |
| A3.O.14 全部非干净好点的分类及坏点附近计数 | 已验证 | `CleanCoreAt` 定义于原始核心实际连通分量；`nonclean_has_nontwin_neighbor`、`nonCleanGood_cover`、`nearBadGood_card_bound`；全部非干净好点由坏点两步区域与合格候选端点覆盖，近坏好点数≤DΣ坏点核心度 |
| A3.O.14 实际好参数代入与核心结构删除 | 已验证 | `good_core_data`、`eligible_good_deletion_sixth_power`、`nonclean_good_deletion_bound`、`structural_core_deletion_bound`；由实际最优参数和饱和性自动推导界；删除全部坏核心、非干净好核心及其分配点的费用≤Σ坏点[a+1+A₀D₀d]+32Δ⁶T₀ |
| A3.O.14 原始完整干净核心分量保留 | 已验证 | `retained_structural_core_clean`、`retained_original_component_preserved`、`retained_structural_parts_preserved`；剩余核心的整个原始全好完全分量及全部分配点保留；污染删除后的整块性质见下行，外部边仍需匹配阶段 |
| A3.O.14 归属污染来源与剩余度数 | 已验证 | `extraOutside_card_bound`、`foreign_core_is_bad`、`partOwner_eq`；额外归属邻接只能来自坏核心，每个坏核心额外外部邻点数≤Δ−d−a |
| A3.O.14 污染整块大小与删除费用 | 已验证 | `clean_part_card_same`、`clean_fullBlock_card_bound`、`maximumGoodBlockSize_le_square`、`pollutionDeletion_card_bound`、`preMatching_deletion_bound`；M* 为实际最优参数有限最大值，M*≤Δ²；匹配前费用≤Σ坏点[a+1+A₀D₀d+M*(Δ−d−a)]+32Δ⁶T₀ |
| A3.O.14 匹配前唯一核心归属及整块保留 | 已验证 | `preMatching_core_neighbors_singleton`、`pollution_meets_clean_block_deleted`、`preMatching_remaining_fullBlock`；每个保留外部点在原图中核心邻点集合为归属核心单点，原始干净整块整体保留；尚未排除外部点之间的边 |
| A3.O.4 单块避开概率及 p*>1/4 | 已验证局部计数与有限最小值 | `avoiding_subsets_eq`、`uniformAvoidProbability_one`、`uniformAvoidProbability_two`、`goodPairProbability_formula`、`minimumAvoidProbability_gt_quarter`、`clean_block_two_avoid_lower`；v0.13.0 已组合为具体原图 beta 最优选择族及全局匹配期望 |
| A3.O.15/O.14 后的极大外部匹配与整块删除 | 已验证，匹配费用已支付 | 极大匹配、整块删除及实际叶冠分量均已验证；`outside_matching_cost_paid` 以 (2M*/p*)(𝔡−L−T₀) 支付 2M*q |
| A3 最终剩余实际分量为最优叶冠图 | 已验证显式同构及匹配费用已支付的删除证书 | `exists_corona_deletion_with_paid_matching` 给出实际 Z、所有真实可达分量的最优叶冠同构及 W_B+32Δ⁶T₀+(2M*/p*)(𝔡−L−T₀) 费用界；完整优化系数仍待计费 |
| A3.O.14 的候选核心及分配点删除费用 | 已验证交换阶段版本 | `ownedCoreDeletion_card`、`packing_owned_deletion_budget`、`candidate_owned_deletion_sixth_power`；构造实际 X_E，局部度数、权重、好点集包含及分配规模条件下，\|X_E\|≤A h(D)T₀/λ₀≤32Δ⁶T₀；极大打包和收益证书在最终定理内部构造 |
| A3 非真孪生好边的多项式亏损界 | 已验证 | `good_edge_polynomial_deficit_margin`、`polynomial_near_equality_good_edges_twins`；Δ≥2k+4、最大度≤Δ，非真孪生好边迫使 𝔡≥(k+1)/[4Δ(Δ²−1)]，严格小于该阈值则相邻好核心真孪生 |
| A3.O.16 交换费用的六次方估计 | 已验证并已接入最终统一稳定性 | `exchange_cost_polynomial_bound`、`nonclean_good_deletion_bound`、`allocation_corona_deletion_sixth_power`；交换费用与坏核心、污染、匹配费用使用同一亏损预算 |
| A3 的坏核心线性控制 | 正有限间隙及论文 κ* 版本均已验证 | `lossGap_pos`、`bad_core_bound` 保留；`bad_core_cost_le_optimized_sum` 验证全部实际坏核心加权费用≤κ*L |
| A3.O.15 公共计费及精确参数系数 | 已验证 | `eligible_good_deletion_exact`、`matching_stage_deletion_from_candidate`、`allocation_corona_deletion_exact`；同一个实际 Z 使用 κ*L+A h(D)T₀/λ*+(2M*/p*)(𝔡−L−T₀) 公共预算，没有重复支付 |
\| A3.O.15 未覆盖匹配节省与全局期望 \| 已验证 \| `sampledCoreSelection_optimal`、`sampled_uncoveredFrequency_lower`、`outside_matching_deficit_budget`；构造具体 beta 最优有限乘积族，计数实际全局事件，得到 L+T₀+p*\|M\|≤𝔡 \|
| A3.1.1 统一 32Δ⁶ 稳定性与近等号推论 | 已验证一般图论结论 | `exists_corona_deletion_sixth_power`、`near_equality_corona_deletion`；最大度≤Δ、无孤立点、Δ≥2k+4，存在实际 Z，大小≤32Δ⁶𝔡，且每个剩余真实可达分量显式同构最优 cor(K_m,a) |
| A3.1.1 精确参数稳定性与近等号推论 | 已验证 | `exists_corona_deletion_exact`、`near_equality_corona_deletion_exact`；一般无孤立点有限图、最大度≤Δ、Δ≥2k+4，实际 Z 满足大小≤K̂𝔡，K̂≤32Δ⁶，且剩余真实分量显式同构于最优叶冠图 |
| A3.O.5 精确坏核心系数 | 已验证 | `goodSizeCap_eq_max_add_one`、`optimizedBadCoefficient`、`bad_core_cost_le_optimized_sum`；全部正损失整数类型上的实际有限最大值 κ*，W_B≤κ*L、0≤κ*≤4Δ⁶ |
| A3 的 Δ=6、k=1 参数实例 | 精确常数及完整图论删除界均已验证 | κ*=1155、p*=3/10、λ*=7/180、K̂=43200/7；`exists_corona_deletion_six_one_exact` 给一般图实际删除集与最优叶冠分量，已超出单模式数值核对 |
| A3.O.17 正局部损失及坏核心费用的统一界 | 已验证 | `constant_common_denominator`、`one_le_scaled_positive_localLoss`；正整数 q≤Δ² 且 qC=N，清分母得到整数，正损失满足 1≤2Δ³ℓ；逐项费用≤2Δ³，故 W_B≤4Δ⁶L |
| A3.7 具体稳定性数表 | 全部十行及真实图论删除推论均已验证 | `stabilityTable_exact`精确求值K̂；新增九行全部最优参数含Δ12并列、κ*/λ*/p*已核验；`stabilityTable_integer_rounding`给全部取整；实际删除集与近等号推论由三个stabilityTable包装连接 |
| A4.1.1 全部半数等号图 | 全范围必要性与充分性均已验证 | `half_range_equality_iff_connectedComponents`：1≤Δ≤2k+3 的统一 iff，包含非临界、k≥1 临界和 k=0、Δ=3 四个六点例外；右侧仅含结构模型及同构 |
| A4 非临界外部模型输入与度界 | 已验证 | `HalfComponentModel` 只含结构同构/度条件；任意有限底图可重标号接入；`leafCorona_core_degree`、`leafCorona_maxDegree_iff`、`square_degree_exact` 给全部边界条件 |
| 分量加法、全局最优集与同构不变性 | 下界、完整加法与计数乘积均已验证 | `gammaK_eq_sum_components`、`gammaOrd_eq_sum_components`；`mem_actualKOptima_iff_components`、`card_actualKOptima_eq_prod_components`；`actualKOptimaIsoEquiv`给实际同构下的最优集双射 |
| A4.2.1 普通最小核心及外部匹配 | 已验证 | `minimum_core_hall`、`minimum_core_external_matching`、`allocation_of_minimum_core`；无孤立点下实际邻接单射，非预设分配 |
| A4.2.2 内部边最少核心及两私有邻点 | 已验证 | `exists_least_edge_minimum_core`、`least_edge_core_two_private`、`externalPrivate_subset_part`；单点份额必为核心孤立点 |
| A4.H3–H4 半数预算及局部零损失类型 | 已验证 | `half_allocation_budget`、`half_least_edge_core_types`；仅 (a,d)=(1,0) 或临界 (2,2k+1) |
| A4.3.1 完美匹配的强制预选 | 已验证 | `pairing_forced_selection`、`pairing_forced_vertex`；真实相邻对合模型及`perfectPairingEquivPerfectMatching`与mathlib的完美匹配子图双射，任意可行 S 扩张为半数大小内的 k-退化支配集 |
| A4 非临界半数等号的实际完美匹配 | 已验证 | `half_noncritical_ordinary_minimum`、`half_noncritical_exists_pairing`；Δ≤2k+2、γₖ=n/2 推出普通 γ=n/2 及实际匹配构造 |
| A4.3 普通可节省匹配边及亏损 | 已验证 | `pairing_forced_avoiding`、`ordinarySaving_dominating`、`ordinarySaving_deficit`；实际省去完整匹配对，k≥1 时亏损≥1，普通半数等号排除证书 |
| A4.3 无普通节省证书的结构 | 已验证 | `nonsaving_pair_leaf_or_square`、`nonsaving_component_classification`；每对有叶端点或位于完整隔离 C4，实际分量显式同构 |
| A4.4 非临界分类及全图充分性 | 双向已验证 | `half_noncritical_equality_iff_components` 与 `half_noncritical_equality_iff_connectedComponents`；必要性内部构造匹配/真实分量同构，充分性接受纯结构模型输入并汇总至实际全图支配数 |
| A4.5 四圈支配数与全部最优集 | 全部参数的最小值及局部计数均已验证 | `square_gamma`=2；`actualKOptima_square_zero`恰为两个对角集；`actualKOptima_square_of_one_le`在k≥1时恰为全部六个二点集，基数定理可接一般分量乘积 |
| A4.4 临界 k≥1 完整分类 | 必要性与充分性均已验证 | `critical_equality_iff_connectedComponents`；原图真实分量为单叶冠/C4/cor(K_(2k+2),2)，包含底图度界和外部分量同构输入 |
| A4.4 剩余外部边与原图分离 | 已验证 | `critical_different_blocks_no_external_edge`、`critical_positive_external_avoids_zero`、`critical_zero_no_escape`、`critical_fullBlock_reachable_iff`；除 k=0 同块交叉边外不再欠边排除 |
| A4.4 标准双叶冠同构与森林度 5 | 已验证 | `critical_positive_corona_reachable` 显式双射到原图可达分量；`forest_five_equality_iff_components` 给 k=1、最大度≤5 的完整 iff |
| A4.4 临界 k=0 六点分类 | 必要性与充分性均已验证 | `six_matrix_dichotomy` 全部 16 模式内核验证；`critical_six_exception_reachable` 原图分量显式同构；`cubic_independent_equality_iff_connectedComponents` 完整 iff |
| A4.5 四个六点图的全部最优集计数 | 已验证 | `six_exception_gamma`、`mem_sixOptimalSets_iff`、`six_exception_optimum_counts`；实际 γ₀=3，全部最优集数依次 2、4、3、2 |
| A4.4 临界正权核心完全块 | 已验证 | `selection_edge_rigidity_at` 只要求两端正权；`critical_positive_reachable_iff`、`critical_positive_component` 给真实核心分量及 K_(2k+2) 顶点双射，k=0 为 K2 |
| A4.4 两私有点及同归属边排除 | 已验证 | `critical_positive_private`、`critical_positive_saturated`、`critical_positive_part_independent`；均针对原图邻接 |
| A4.4 零权部分普通半数等号与分类 | 原图真实分量结论已验证 | `critical_zero_original_component_models` 经封闭诱导图分量同构，将 G[W0] 的模型传递到原图实际可达分量；正权私有点到 W0 的边已排除 |
| 普通半数等号的通用匹配/模型接口 | 已验证 | `ordinary_half_exists_pairing`、`ordinary_half_gammaK`、`ordinary_half_model_classification`；无需预设匹配，度上界不要求非临界 |
| A4.5 任意底图单叶冠全部最优集 | 已验证 | `leafCorona_gamma`、`leafCorona_all_optima`，底图允许孤立点 |
| A4.5 双叶冠中单个完全核心块全部最优集 | 已验证 | `corona_all_optima`，取 a=2 |
| A4.H11 非临界普通亏损转移 | 已验证，已接入完整非临界删除定理 | `noncritical_ordinary_deficit_transfer`：无孤立点、最大度≤Δ、2≤Δ≤2k+2 时 δₒ≤(Δ−1)δₖ；近半数推论同步验证 |
| A4.H10 普通支配稳定性 | 实际删点与真实分量模型已验证，常数改进 | `exists_ordinary_half_deletion` 无最大度假设给实际 X、费用≤6δₒ、剩余无孤立点及普通半数下界；`exists_ordinary_model_deletion` 给单叶冠/C4 真实分量及继承底图度界 |
| A4.H11 非临界半数稳定性 | 实际删点与真实分量模型已验证，常数改进 | `exists_half_range_noncritical_deletion`：1≤Δ≤2k+2，实际 X 满足费用≤6(Δ−1)δₖ；`near_half_range_noncritical_deletion` 给 εn 版本，Δ=1 删除集必为空 |
| A4.H6 普通节省多证书与普通删除 | 打包预算及更强的一般图删除界已验证 | `exists_ordinary_domination_packing` 保留；普通实际删除由最小核心整块替换直接完成，费用≤6δₒ，不要求完美匹配 |
| A4.H7 k≥1 完美匹配稳定性 | 完整实际删除已验证，系数从三次方改进为线性 | `exists_pairing_degenerate_model_deletion`：最大度≤Δ、Δ≥1、k≥1，实际 X 满足费用≤6(2Δ−1)δₖ，仍有实际完美匹配，每个真实分量为单叶冠/C4 并继承底图度界；近半数推论同步验证 |
| A4.H8 独立完美匹配稳定性 | 完整实际删除及独立半数等号已验证，系数从二次方改进为线性 | `exists_pairing_independent_half_deletion`：实际 X 费用≤6(2Δ−1)δ₀，仍有实际完美匹配且 2γ₀=剩余阶数；`independent_nonsaving_gamma_half` 排除见证后给实际数值等式，未断言单叶冠/C4 |
| A4.H14 临界正权核心纯化 | 实际删除、原始块结构及完整费用已验证 | `exists_critical_core_purification`：k≥1、最大度≤2k+3，实际 X 费用≤Pδₖ；原始完整 K_(2k+2) 核心、原始两私有分配点、整块保留；P(1)=3240 |
| A4.H15 纯化后亏损 | 已验证实际剩余图结论 | `gammaK_after_deletion_upper`、`halfDeficit_after_deletion` 给一般图转移；`critical_purification_remaining_deficit` 给实际 R 无孤立点及 0≤δₖ(R)≤(1+P/2)δₖ(G) |
| A4 临界边界交换增益 | 一般真实图结论已验证 | `switchIntegral_formula_of_threshold` 门槛 k+2≤d；`critical_nontwin_graph_gain` 在 d=2k+1、权重1 时实际收益≥1/(4d²)；内部极大打包与半径覆盖共同支付 12hd²T |
| A4 零权部分无需取等的模型 | 已验证且第一阶段完整保留 | `critical_zero_models_without_equality` 仅需普通最小核心，诱导零权图已属于单叶冠/C4 模型；跨正权外部点的边尚需处理 |
| A4.7.2 正权外部边与公共匹配预算 | 完整实际费用已验证 | `critical_matching_common_budget`：真实有限样本频率给 L+T+p·card(M)≤原图 δₖ；极大匹配及整块删除后正权外部点独立，零权完整保留 |
| A4.7.3 零权交叉边删除 | 完整实际证书及费用已验证，颜色数改进 | `critical_cross_family_saving` 给真实余图节省；`critical_cross_deletion_budget` 给费用≤3(2k+2)²δₖ(R)，端点 Δ−1 色、同零点可服务多块；实际整块删除并清除跨边 |
| A4.H13 k≥1 完整临界稳定性 | 完整实际删除与真实分量同构已验证 | `exists_critical_model_deletion` 内部构造全部删除阶段，费用≤Qₖδₖ，每个实际余图分量为单叶冠/C4/双叶冠；近半数推论同步验证 |
| A4.H16 k=1、最大度≤5 数值实例 | 更强的实际图论删除界已验证 | `exists_critical_model_deletion_five_one` 与 `criticalStabilityCoefficient_one`：实际 X 费用≤81048δ₁，改进原稿 7910478，含全部余图分量同构 |
| A4.H17 独立临界次三次稳定性 | 完整实际删除与真实分量模型已验证，系数由 1542 改进为 60 | `exists_cubic_independent_model_deletion` 内部构造所有删除阶段，费用≤60δ₀；实际余图分量为单叶冠/C4/T0–T3；近半数推论同步验证 |
| A4 独立临界原始六点坏块 | 无全图取等的模型同构已验证，删除费用为零 | `least_edge_owned_replacement_lower`、`cubic_clean_independent_lower`、`cubic_clean_six_exception_iso`；独立两点替换违反实际最小核心或最少内部边数 |
| A4 独立临界精确禁止匹配 | 已验证原图公共预算与实际边清除 | `CubicForbiddenPair` 只匹配同归属/跨正块边，保留同块两侧交叉；频率≥1/4，纯化加匹配实际费用≤48δ₀ |
| A4.6–A4.9 半数范围稳定性、一般性质推广 | γₖ 主要稳定性及一般性质的全半数范围结构删除均已验证 | `exists_property_half_range_deletion`、`near_equality_property_half_range_deletion`：实际 X、原有分支系数和全部真实余图分量模型；只需包含退化选集 |
| A3/A4 一般性质亏损与稳定性 | 已验证 | `property_gamma_le_gammaK`、`deficit_le_propertyDeficit`、`halfDeficit_le_propertyDeficit`；非半数精确系数与全部半数分支直接接入实际删除和近等号推论，无需遗传性或分量并封闭性 |
| A4 一般性质半数等号分类 | 全范围必要性与充分性均已验证 | `sandwich_half_equality_iff_connectedComponents`、`sandwich_half_equality_iff_gammaK`、零亏损及 `PropertyFamily` 接口；下夹逼给上界，禁止团模型逐分量下界给充分性，不限制性质本身 |
| A4 普通删点系数6的最优性 | 实际 C₇ 及两个目标均已验证 | `sevenCycle_gammaOrd`=3、亏损1/2、实际最小删点数3；`ordinary_half_deletion_coefficient_iff`、`ordinary_model_deletion_coefficient_iff` 均给统一系数有效 iff ≥6 |
| 全部分量支配数可加性 | 普通与任意k退化版本均已验证 | `gammaK_eq_sum_components`、`gammaOrd_eq_sum_components`；实际最优集拼接给缺失的上界，度数限制引理验证退化性，允许孤立点 |
| A1/转移论文(25)–(26) 固定k渐近 | 全k含0、全部最优参数及实际上确界均已验证 | `fixed_optimal_linear_isBigO`、`fixed_parameter_constant_expansion_isBigO`、`fixed_parameter_extremal_expansion_isBigO`；有限最优误差≤2k+2，标准O_k(Δ⁻²)余项 |
| 森林/二部论文§7.2 | 本工程中的跨论文接口已验证 | `cDegenerate_one_eq_forest`、`fixed_forest_constant_expansion_isBigO`、`fixed_bipartite_constant_expansion_isBigO`；1/Δ修正系数3+2√2 |
| 森林/二部论文§7.3、转移论文第6节逐图差异 | 同一个实际12点例子已验证 | `squareDoubleCorona_gammaOrd`=4、`_gammaBip`=4、`_gammaForest`=5；`_shared_supremum_gap`给实际上确界相等同时逐图严格不同，退化数序列也已验证 |
| A5.2.1 列表着色精确常数 | 已验证 | `degenerate_listColorable`、`list_coloring_exact_constant` |
| A5.2.2 变动参数相变 | 全部比例及实际上确界版本已验证 | `moving_constant_limit`、`moving_extremal_constant_limit`：任意Δ序列趋∞且k/Δ→θ，则极限max(1/2,1−θ)；严格上半区最终恒为1/2；固定k极限为1 |
| A5.2.3 最优参数与渐近展开 | 标准Big-O定量结论及实际上确界版本均已验证 | `moving_optimal_sqrt_error`、`moving_optimal_sqrt_isBigO` 控制全部最优参数含并列；`moving_constant_expansion_isBigO`、`moving_extremal_constant_expansion_isBigO` 给显式平方根修正项及O(Δ⁻¹)余项；仅固定内部比例 |
| A6 线性阶最优反例与删点距离 | 原文两个构造及普通目标更强反例均已验证 | 半数族tP₃⊔N K₂亏损t/2、距离t；严格高于半数的最优叶冠加tK₂族亏损t(2C−1)、距离2t；普通目标族tC₇⊔N K₂亏损t/2、距离3t。均有任意大、任意近极值及任意缺陷份数的见证；未声称各族比值全局最优 |
| A6 半数范围的原文路径族及完整模型距离 | 已验证全部k与2≤Δ≤2k+3 | `halfPathFamily_minimum_full_model_deletion`：实际tP₃⊔N K₂亏损t/2、最小删点数t；`halfPathFamily_near_half_coefficient_lower`允许任意近半数、任意大阶数和任意缺陷份数；严格高于半数的构造见下行 |
| A6 严格高于半数的原文最优叶冠族 | 已验证全部最优参数含并列及完整模型距离 | `aboveHalfFamily_minimum_model_deletion`、`aboveHalfFamily_distance_deficit_ratio`给距离2t和比值2/(2C−1)；`aboveHalfFamily_near_equality_coefficient_lower`给任意近极值与任意缺陷份数见证 |
| A1.1 性质闭包边界 | 已验证 | `order_le_one_hereditary`与`order_le_one_not_closedUnderIsolated`：至多一点性质遗传，但添加实际孤点可破坏性质 |
| A1.8 允许孤点的比例上确界 | 已验证实际上确界且可任意大阶数达到 | `cPropertyWithIsolates_eq_one`、`cDegenerateWithIsolates_eq_one`、`exists_arbitrarily_large_isolates_sharp_graph`，只需性质包含k退化选集，允许Δ=0 |
| A2.3.3 零权重与森林旁注 | 零权反例已验证；森林措辞已澄清 | 任意图零权β=期望=0；P₃在k=1单位权下β=3而期望8/3，在k=2下均为3且非TwinEdges。全点最优与期望取等不得混同，见BOUNDARY_NOTES.md |

## 定义及假设

1. 图均为实际有限简单图；退化性来自 `DominationTransfer.Degeneracy`。
2. `Allocation G` 是对实际图 G 的核心及唯一外部分配，其存在性已由前一个工程证明。预算和刚性定理对每个合法分配成立。
3. `deficit G Δ k` 直接使用实际最小 k 退化支配数，不将亏损当成外加变量。
4. 局部刚性与坏核心删除界使用 Δ≥2k+4；局部预算还要求无孤点分配给出的 a≥1、d+a≤Δ。
5. `corona_all_optima` 要求 m≥k+1、a≥2。a=1 不满足“必须选 k+1 个核心”的结论，因此单独用任意底图的 `SingleLeaf` 处理。
6. 列表着色定义对所有具有有限列表的任意可判等、非空颜色类型量化；颜色函数定义在环境顶点集，约束仅限 D。对诱导图的非空有限列表问题，这是通常的列表着色含义；未伪装成 mathlib 自带的另一个定义。
7. `OptimalCoronaCore` 仅包含实际图的邻接、归属分割、最优局部参数和度饱和条件，不包含支配数等式、所需下界或证明字段。已从实际零亏损推导其全部条件，反向独立证明其叶子下界。没有把最终稳定性放进自定义公理或结论同义假设。

8. `fullBlock_reachable_iff` 在原图中证明块顶点集恰为实际可达分量；`corona_component_iso` 通过核心枚举及每组叶子的枚举构造真正的双射，并逐类验证邻接双向条件。

9. A3 的积分全部使用 mathlib 的 `intervalIntegral`。v0.5.0–v0.10.0 连接收益、结构删除及归属污染；v0.11.0 验证极大外部匹配、整块删除、实际最优叶冠分量及局部 p* 概率。v0.13.0 补齐全局 beta 最优乘积选择族、实际匹配期望及费用支付。v0.14.0 已完成统一 32Δ⁶ 定量稳定性；v0.16.0 补齐共同邻点精确组合公式及实际单边收益；v0.17.0 再补齐全部模式最小值 λ*、严格正性及完整精确稳定性费用链。

10. 匹配用有向顶点对的有限集合表示，要求每条对确为实际图边、不同边端点集合不相交。未覆盖性直接检查同一核心选择与两个端点之间无边；每条边对应一个不同的独立集遗漏顶点，未重复占用同一节省资源。

11. `relativeOrder` 从真实全排列的比较关系构造局部排列。纤维等势通过局部标签置换扩展为全体顶点置换证明，不把“相对顺序均匀”当作公理。`extendRelativeOrder` 具体构造每个局部顺序的全局扩展并验证右逆。

12. `localSwap` 的触发条件对交换保持，双射的逆就是自身。对块外顶点，只有邻接端点时才可能受交换影响；此时该顶点已在局部块内。因此未用“所有全局顶点都不在两端之间”这一过强假设。

## v0.17.0 新增与后续证明顺序

新增 7 个证明模块、42 个审计定理，累计 561 个声明。`CanonicalGainPattern` 用实际有限坐标块实现所有允许模式，并以已有专属坐标下界证明每个非孪生模式收益至少为 λ₀。`ExactGainMinimum` 因而取得非空有限域上的最小值 λ*，证明 λ*≥λ₀>0，而不是仅检查某张图中出现的模式。

`ExactPatternGraph` 证明实际图好核心边对应合法模式，精确收益等于该模式值，故至少为 λ*。`ExactGainPacking` 验证实际不交块预算及极大候选打包，`ExchangeDeletionAccounting` 沿同一批实际删除集合传播费用。`ExactCoronaStability` 合并 κ*L、A h(D)T₀/λ* 和匹配剩余亏损，得到一般图实际 |Z|≤K̂𝔡≤32Δ⁶𝔡；真实 Reachable 分量显式同构结论保持。

Δ=6、k=1 已证明全部模式的最小值 λ*=7/180，且 K̂=43200/7；`exists_corona_deletion_six_one_exact` 是一般图的实际删除定理。一般近等号 εn 表述也已验证。这里的精确常数是论文有限公式给出的已证上界，不声称是所有稳定性证明中的最优值。

1. 如需覆盖 A3 数表，可将一般精确常数定理实例化至其余参数行，并补整数上整包装及其他附属结论。
2. A4 的最小边核心、Hall 匹配、非临界等号匹配和强制预选已于 v0.18.0 完成；接续处理完整分量分类、特殊六点图和半数稳定性。
3. 实现 A5 极限、A6 删点距离锐性反例，以及外给分量同构输入和最优集乘积计数接口。

## v0.18.0 新增与后续证明顺序

新增 6 个证明模块，34 个定理及 1 个匹配构造审计；累计 596 个声明。以普通最小且内部边最少核心为起点，证明 Hall 匹配、两私有邻点和实际分配，不把先前 A3 的核心条件替代为 A4 所需条件。半数零亏损导出局部类型；非临界时普通支配数同样达到半数，并构造真实完美匹配。匹配表示为相邻无不动点对合，尚未另封装 mathlib 子图完美匹配类型的适配器。

强制预选扩张独立证明，对任意 k 和任意可行预选集合成立。它是完整分类所需的工具，目前不等于完整等号图分类。

1. 用匹配的局部强制选择构造严格节省证书，完成非临界单叶冠/C4 必要性。
2. 分析临界双点份额的饱和结构，完成双叶冠及 k=0 四个六点图的分类。
3. 将局部节省证书打包并支付删除费用，完成 A4 半数稳定性；之后处理 A5–A6。

## v0.19.0 新增与后续证明顺序

新增 7 个模块、23 个定理和 3 个含证明字段的构造审计，累计 622 个声明。`PairingSaving` 把已被预选集合支配的完整匹配对从最大扩张中排除，给出实际支配集与实际亏损预算。`OrdinarySaving` 验证一对外部指定点的严格节省。

`PairingSquare` 从不存在普通节省证书推导每条非叶匹配边位于隔离方形，`PairingSquareComponent` 构造到真实可达分量的四点双射并验证全部邻接。`LeafPairingCorona` 为所有含叶匹配对定向，以诱导核心图为底图构造真正单叶冠同构。`HalfMatchingComponents` 因而完成非临界一般图的分量结构必要性。`SquareDomination` 独立验证 C4 对全部 k 的精确支配数。

1. 非临界结构必要性已完成；可补外给分量同构输入到全图等号的统一接口及底图度界包装。
2. 处理临界正权重核心的饱和结构、外部边排除、双叶冠和 k=0 四个六点图。
3. 打包匹配节省证书，验证坏配对覆盖及最终删除费用，完成 A4 定量稳定性。
4. 之后处理 A5–A6 和其余附属接口。

## v0.20.0 新增与后续证明顺序

新增 5 个模块、26 个定理和 2 个含证明字段的同构构造审计，累计 650 个声明。`DominationIso` 将实际支配集与退化性沿双射传递，验证 γₖ 同构不变性。`ComponentDomination` 将实际全图最优集限制到真实分量，通过商映射的纤维求和得到分量最小值和不超过全图最小值，不依赖未证明的完整加法性。

`HalfModelDegrees` 证明核心度加一、叶度为一及 C4 度恰为二。`HalfComponentModel` 只记录度条件与图同构，底图统一为 Fin m 上的任意有限简单图。`NoncriticalHalfClassification` 因而完成 A4.1.1 非临界部分的完整 iff，包括外部模型输入、混合分量及空图。此前必要性和充分性接口、底图度界的待办已解决。

1. 临界 Δ=2k+3：从已有正权逐边交换证明抽出仅需两端正权和度条件的版本，避免套用 A3 高于半数参数定理。
2. 验证正权核心完全块、零权部分半数等号、外部边排除；分别完成 k≥1 双叶冠与 k=0 四个六点例外。
3. 区分普通、k≥1、独立节省证书，完成多证书打包、坏配对覆盖和 A4 稳定性计费。
4. 之后处理 A5–A6、完整分量加法及全部最优集乘积计数等附属接口。

## v0.21.0 新增与后续证明顺序

新增 7 个模块、32 个定理，累计 682 个声明。逐边交换只需两端正权，因此可在实际 β=μ 的全核心中处理零权孤立核心。临界正权图的真实分量显式同构于 K_(2k+2)，各正权点有两个原图私有邻点并且度饱和。同一归属的私有点之间无边，由普通最小核心的边数最小性直接推出。

零权块诱导图 G[W0] 的普通支配下界来自替换原图核心的最小性；精确阶数为 2|Z|，并构造实际完美匹配、全部 γⱼ 的半数等号以及单叶冠/C4 分量模型。已排除正权核心到 W0 的边；尚未排除其外部私有点到 W0 的边，因此这些还不是完整原图的隔离分量分类。

1. 排除不同正权块之间的外部边及正权外部点到 W0 的边，使用 W0 中可强制包含指定点的半数独立支配集。
2. k≥1 时排除同块不同归属之间的外部边，完成双叶冠；k=0 保留并分类两组私有点的交叉边，完成四个六点图。
3. 结合已验证分量汇总与模型同构接口封闭完整临界分类，再处理证书打包和定量稳定性。
4. 之后处理 A5–A6 和其他附属接口。

## v0.22.0 新增与后续证明顺序

新增 8 个模块、29 个定理及 1 个同构构造审计，累计 712 个声明。块内最优选择替换排除跨块外部边，k≥1 时还排除同块不同归属外部边。零权强制独立最优集可替换原核心而保持普通最小和边数最小，由私有邻点下界排除正权私有点到 W0 的边。

W0 和每个完整正权块均在原图中封闭；通用封闭诱导图分量同构把零权模型传递至原图。标准双叶冠同构也包含真实顶点双射及全部邻接双向证明。`CriticalComponentModel` 不包含支配数等式，结合模型精确值和此前分量汇总，完成 Δ=2k+3、k≥1 的完整 iff。森林 k=1、最大度≤5 的实例已封装。

1. k=0、Δ=3：真实正权块已经是六点分量，穷尽两组私有点的交叉模式，完成 T0–T3 模型、精确独立支配数和全图 iff。
2. 区分普通、k≥1 和独立节省证书，完成多证书打包、坏配对覆盖及 A4 定量稳定性。
3. 之后处理 A5–A6、其余数表和附属接口。

## v0.23.0 新增与后续证明顺序

新增 7 个模块、21 个定理和 1 个图构造审计，累计 734 个声明。四条交叉边给出全部 16 种模式；内核验证每种模式要么存在两点以内的独立支配集，要么在明确重标号后同构于 T0–T3。一般图论替换论证排除真实最少边核心块的两点独立支配分支，故得到原图真实六点分量的四模型同构。

四模型实际 γ₀=3，最优集数 2、4、3、2 均已验证。最大度≤3 的独立支配 iff 与此前两种范围合并，`half_range_equality_iff_connectedComponents` 完成 A4.1.1 的全参数统一充要分类。此处的有限判定由 Lean 内核检查，无外部枚举结果或未经内核检查的判定公理。

1. 转向 A4 定量稳定性：正式定义并打包普通、k≥1、独立三类节省证书，核对每个无向配对的覆盖计数。
2. 验证非临界普通亏损转移、临界核心纯化及最终删除费用，连接到已完成的目标图族分类。
3. 之后处理 A5–A6、其余数表、完整分量加法及最优集乘积计数等附属接口。

## v0.24.0 新增与剩余环节

新增 7 个模块、35 个定理，累计审计 769 个声明。普通亏损 δₒ 由实际普通支配数定义；非临界 δₒ≤(Δ−1)δₖ 已由真实最小核心及局部损失预算证明，未假设普通支配的删除结论。

多份节省见证的支撑均对匹配封闭且至多六点。打包保证目标匹配对互不重叠、指定点每对至多一个、指定点避开目标，并由强制预选构造实际 D。普通支配只要求支撑不交；k≥1 要求支撑之间无边；k=0 另要求各证书指定点独立。最大基数族及对全部候选的相交/跨边覆盖在 Lean 中构造，未预设极大族。

下一步把覆盖关系转为按无向配对计数的有界度估计，构造保留匹配的实际删除集，再接入已经验证的无节省分量分类。之后处理一般无孤立点图的归约和普通删除定理，结合本版亏损转移完成非临界删除界。临界稳定性、一般性质推广及 A5–A6 仍待继续。

## v0.25.0 新增与剩余环节

新增 3 个模块、16 个定理，累计审计 785 个声明。对任意最小普通核心及任意核心子集 T，其整块诱导图的每个普通支配集至少有 card(T) 个点；不要求临界参数、取等、内部边数最小或块间无边。

保留分配数为 1 的核心及其完整分配点，得到无孤立点且普通支配半数下界的实际诱导图。被删块费用≤6δₒ；已有普通半数分类给出每个剩余真实分量的模型同构及底图度界。接入 v0.24.0 亏损转移，完成 1≤Δ≤2k+2 的 6(Δ−1)δₖ 实际删除界，含 Δ=1 零删除边界及近半数推论。相较 H.10/H.11 原稿，这是严格更强的系数，而非仅有形式相似的数值估计。

后续优先处理 H.7/H.8：取全部有效见证，构造匹配封闭的删除集，证明剩余见证提升导致与极大性矛盾，并支付邻域费用。之后处理临界正权核心纯化和整块计费、一般性质推广。C₇ 对普通统一系数 6 的最优性、A5–A6 和其他附属接口仍未形式化。

## v0.26.0 新增与剩余环节

新增 5 个模块、28 个定理及 1 个带证明字段的匹配限制构造审计，累计 814 个声明。全部普通/独立有效见证构成真实有限候选族，内部极大分离打包的支撑并 S 对匹配封闭且大小≤6t；删除 S 的外邻点及伴点后的总费用≤(2Δ−1)card(S)。

任何剩余见证都能提升到原图，支撑完全避开删除集，因此不交且不邻接任何已选支撑，与覆盖关系矛盾。k≥1 剩余真实分量接入单叶冠/C4 同构；k=0 通过每个独立支配集必须命中每个匹配对，得到实际独立支配数为一半。两种情形的实际匹配均由原始匹配限制得到，费用≤6(2Δ−1)δₖ，近半数推论同步验证。

H.7/H.8 已不再是后续缺口。接下来处理临界正权核心纯化及其实际删点费用，将本版线性匹配费用接入临界最终稳定性。一般性质推广、C₇ 对普通系数 6 的最优性、A5–A6 和其他附属接口仍待形式化。

## v0.27.0 新增与剩余环节

新增 6 个模块、35 个定理，累计审计 849 个声明。临界度 2k+1 的真实积分增益单独证明为 1/(4d²)，未误用 A3 度数≥2k+2 的工具。全部缺陷候选的极大不交族、相交覆盖及 t≤4d²T 均在定理内部构造。坏点数≤2dL、近坏数和半径三覆盖共同支付实际整块删除，精确 P 与 H.14 相同，k=1 为 3240。

剩余好核心属于原始全好完整完全分量，有实际 K_(2k+2) 顶点双射；原始两私有分配点和原始核心邻域饱和均已验证。完整核心块与全部分配点保留，零权部分也完整保留。零权诱导图在普通最小核心条件下已满足单叶冠/C4 模型，不需要全图取等。

一般图可行支配集在旧集合与删除点的并内补全，给 γₖ(G)≤γₖ(G−X)+card(X)，以及实际剩余图的 H.15；整块删除无孤立点已单独证明。仍需清除正权外部附加边、正权与零权部分交叉边，并汇总最终临界删除费用。此处原始完全分量指核心诱导图，不把它误报为整个剩余图的最终叶冠分量。独立临界、一般性质推广、C₇ 最优性及 A5–A6 仍待形式化。

## v0.28.0 新增与剩余环节

新增 9 个模块、65 个定理和 2 个同构构造审计，累计 916 个声明。全部阶段的真实有限集合、原始样本空间、极大匹配、交叉见证族、着色计数和最终真实分量同构均已验证。正权匹配用原图 L/T/pq 公共预算；交叉费用支付真实第一阶段剩余亏损，再用 H.15 统一转回原图。

交叉见证端点有自身零权核心与指定正权外点两个外邻点，因此颜色数为 Δ−1；同一个零权端点可同时服务多个正块，无须额外乘 Δ。实际最终费用为 Q=max(A,B,6m/p)+3m²(1+P/2)，k=1 得 81048。最终定理从无孤立点、最大度及 k≥1 出发，不要求预设块分解、无跨边、预算或目标同构。

k≥1 的完整临界 H.13 及近半数推论已完成。后续处理独立临界 k=0、Δ=3 的 H.17、一般性质推广、C₇ 最优性及 A5–A6。此前历史段落中的临界待办应以本版覆盖说明为准。

## v0.29.0 新增与剩余环节

新增 4 个模块、23 个定理及 1 个禁止边子图构造审计，累计 940 个声明。次三次非孤立普通最少边核心均为分配数2、度1的好点，原始好核心分量已是完整 K2。坏孤立核心整块删除费用≤6L。精确禁止匹配只清除同归属和跨块外部边，不排除同一六点块内两侧交叉；真实有限频率≥1/4，原图公共预算支付纯化加匹配≤48δ₀。

一般归属块独立替换引理允许外部点之间跨块邻接，只要求替换点不邻接块外核心。实际六点独立两点替换因此被最小核心/最少内部边数排除，原始干净六点块已属于 T0–T3，无需另删坏六点块。零权内部模型也无需额外修复。保留实际净化数 x≤6L、匹配费用≤12q 及交叉费用≤12δ₀(R)，由 δ₀(R)≤δ₀(G)+x/2 和 L+T+q/4≤δ₀(G)，合并得实际总费用 x+12q+12δ₀(R)≤42L+12q+12δ₀(G)≤60δ₀(G)。完整剩余可达分量同构与近半数推论均已验证。

独立临界 H.17 已不再是缺口。后续处理一般性质夹逼推广、C₇ 对普通系数6的最优性、A5–A6、其他数表及附属接口。旧版本中的独立临界待办应以本版覆盖说明为准。

## v0.30.0 新增与剩余环节

新增 2 个模块、16 个定理，累计审计 956 个声明。一般性质的可行性及实际最小值比较给原有亏损≤性质亏损。原删除集与真实分量同构直接保留，系数无需放大。全部半数范围以 H(Δ,k) 统一，分支为 6(Δ−1)、60、Q_k，Δ=1 零费用也已验证。非半数范围保留精确 K̂，所有分支均有 εn 近等号版本。

这些结构稳定性定理只需包含 k 退化选集，不需禁止团或任何性质闭包。后者仍用于共同极值和等号反向充分性；本版未声称完成一般环境相关性质在所有半数模型上的数值等号接口。主要后续为该接口、C₇ 最优性、A5–A6 及附属项目。旧版本中的一般性质稳定性待办以本版覆盖说明为准。

## v0.31.0 新增与剩余环节

新增 2 个模块、13 个定理，累计审计 969 个声明。全半数范围的一般夹逼性质等号分类已经补齐，性质最小值取半数 iff γ_k 取半数 iff 所有实际连通分量属于既定结构模型。禁止团条件沿实际同构和分量限制传递；全图 P 支配集的支配性与禁止团条件逐分量求下界，不需要限制 P 本身。

给出实际性质零亏损等价版本和 `DominationTransfer.PropertyFamily` 的直接接口，可行性由包含退化图推得。旧版本中的一般性质半数等号反向待办已完成；后续主要为 C₇ 最优性、A5–A6、其余数表及附属接口。

## v0.32.0 新增与剩余环节

新增 2 个模块、16 个定理及 1 个实际七圈图构造审计，累计审计 986 个声明。C₇ 普通支配数为3，亏损1/2；至多删两点时，剩余有孤立点或存在严格少于半阶的实际普通支配集。删三点可以达到无孤立半数目标，纯结构目标的最小删除数同样为3。实际单叶冠/C₄分量模型通过一般桥接引理推出无孤立半数目标，故具体反例同时约束结构版本。

两个普遍系数谓词直接量化所有有限图的实际删除集；结合此前一般图6倍上界，均证明系数有效 iff ≥6。有限计算只处理具体 C₇ 见证，使用内核 `decide` 而非 `native_decide`。后续主要为 A5 变动参数渐近、A6 不交并放大与其他模型距离最优性、数表和附属接口。旧版本中的普通 C₇ 系数最优性待办已完成。

## v0.33.0 新增与剩余环节

新增3个模块、29个定理及1个实际删点不交并同构审计，累计审计1016个声明。普通与全部k退化支配数的实际分量可加性已补齐，不再只是单向下界。不交并的普通支配数精确相加，并已验证真实删点余图的交换同构与普通半数目标向原始块的限制。

实际族 C₇⊔N K₂ 的阶数7+2N、普通支配数3+N、亏损1/2，目标模型的最小删点数恰为3。对任意ε>0、阶数下界B及c<6，存在该族中的实际图，阶数≥B且γ≥(1/2−ε)n，而任意实际目标模型删点都严格大于c倍亏损。因此系数6的最优性在任意近半数区间依然成立。A6其他模型及多份缺陷的放大未完成，A5、数表及其余接口仍待推进。

## v0.34.0 新增与剩余环节

新增2个模块、23个定理，累计审计1039个声明。实际最小普通修复距离已经定义并证明达到性、下界、精确不交并可加性和6倍亏损上界；在原图度界下，无孤立半数目标与实际分量模型目标对同一删除集等价，最小距离一致。

普通族tC₇⊔N K₂的实际阶数7t+2N、普通支配数3t+N、亏损t/2及最小距离3t全部验证。对任意ε>0、阶数下界B及缺陷份数下界T，可选t≥max(1,T)及填充分量N达到近半数条件，同时返回实际最优删点集和全部剩余真实分量模型。普通多缺陷放大不再是缺口；A6其他目标族、A5、其余数表及接口仍待推进。

## v0.35.0 新增与剩余环节

新增2个模块、10个定理，累计审计1049个声明。A5.2.2完整相变极限已验证，适用于任意趋∞的最大度自然数序列及收敛的自然数参数比例；实际图比值上确界同样收敛。不要求单调度数或另给候选极限。严格上半区最终半数平台、临界值及固定k极限已覆盖。

证明使用精确有理差值、统一上包络及固定整数候选下界，避免平方根取整序列也能完成真实Tendsto证明。A5.2.3的最优参数平方根尺度与O误差展开、固定k更精细展开、A6其他目标、数表及接口仍待推进。

## v0.36.0 新增与剩余环节

新增2个模块、8个定理，累计审计1057个声明。A5.2.3 已完成标准Big-O表述：任意趋∞度数序列、固定0<θ<1/2及k−θΔ=O(1)，所有最终最优整数参数均有同一有界平方根尺度误差；常数及实际图上确界的显式Δ⁻¹ᐟ²项之后，余项为O(Δ⁻¹)。

根误差通过qpoly精确残差和正差值因子估计，再接全部最优整数的取整误差≤1。常数余项通过精确坐标变换恒等式、三元紧盒上的连续多项式界及正极限分母完成。未将任何所需误差界、候选极限或目标展开藏入额外前提。固定k更精细展开、A6其他目标、数表及接口仍待推进。

## v0.37.0 新增与剩余环节

新增3个模块、16个定理，累计审计1073个声明。固定k渐近式(25)、(26)已完成：任意k∈ℕ均有全部最优整数参数的有限误差界≤2k+2；标准Big-O版参数误差O_k(1)，常数余项O_k(Δ⁻²)。实际上确界和k=1显式系数同样验证。

1退化/森林的逐图一致性推出对应实际上确界函数一致；森林/二部共同极值常数进一步传递渐近式，完成本工程内对最初森林/二部论文§7.2的衔接。独立的ForestBipartite工程文件未修改。A6其他目标族、C4等逐图差异例子、其余数表和辅助接口仍待推进。

## v0.38.0 新增与剩余环节

新增2个模块、22个公开定理及1个图构造审计，累计审计1096个声明。cor(C₄,2)的实际普通、二部、森林及所有退化支配数已验证。逐图差异例子同时对应最初森林/二部论文§7.3和转移论文第6节；独立工程文件未修改，跨论文接口位于DirectionA。

下界以任意底图双叶冠的必选集、规范基数和退化性等价为基础，限制实际全图支配集的所选核心；显式三核心秩和二色证书由内核检查。不使用native_decide或外部枚举假设。旧版本的cor(C₄,2)逐图差异待办已完成；A6其他目标族、其余数表和辅助接口仍待推进。

## v0.39.0 新增与剩余环节

新增3个模块、27个公开定理及2个图构造审计，累计审计1125个声明。A6的半数范围路径族已连接真实k退化最小值及完整A4等号模型，精确最小删点数t与亏损t/2均已验证；每个删除集的目标等价性消除了只验证指定修复的局限。

任意t、k均可通过独立边填充达到任意大阶数及任意接近半数；允许缺陷份数趋大，所有c<2被该族排除。未声称系数2全局最优。A6严格高于半数的最优叶冠加K₂族、其余数表和辅助接口仍待推进。

## v0.40.0 新增与剩余环节

新增3个模块、32个公开定理及2个图/同构构造审计，累计审计1159个声明。A6原文两个线性阶构造现均已验证，包括完整等号类上的真实最小距离与任意近极值填充。严格高于半数族适用于任意最优整数参数，包含并列；其精确距离比值2/(2C−1)是全局系数下界，不声称全局最优。

A2外给实际最优叶冠分量同构到整图等号的双向接口已补齐。剩余项目为部分数表、全局最优集乘积计数及其他辅助包装；整篇仍按partial发布。历史待办以本版状态及主表为准。

## v0.41.0 新增与覆盖核对

主代理与GPT‑6.2 Astra（high）协作完成6个模块、106个公开定理及10个定义/双射审计，累计1275项。A3.7全部10行精确稳定性数表与整数值已验证，并接真实图论删除推论。全局最优集分量乘积含空图、异型分量及并列参数；等号图的二项式乘积从真实取等推导。mathlib完美匹配桥接同时完成。

数表证书穷尽各行完整有限参数域及正损失类型；一般定理仍不依赖这十行。计数采用显式限制/程序集和图同构双射，不将所需基数或局部最优性作为输入假设。历史“其余数表、乘积计数、mathlib匹配接口”待办已完成。

最终覆盖复核另补齐A4.5四圈的全部最优集分类及2/6局部计数，新增SquareOptimalSets模块。仍未单列形式化的原文旁注可定位为：导言的“至多一顶点”性质闭包反例、允许孤点时改用更大图类的上确界1、零权重导致刚性条件失效的说明。这些不替代或削弱已验证主定理；不再用笼统“其余数表/乘积计数未完成”描述现状。

## v0.42.0 边界说明与清单状态

新增2个模块、20个公开定理及5个定义审计，累计1300项。上一版本明确定位的三项旁注现已处理。允许孤点的比例上确界使用真实图类与实际最小值，非预设上确界；零权/正权反例使用真实P₃图及真实最大权重。

森林原句仅可把全点选集解释为最大权重的达到者；不能无条件解释为选择期望界取等。P₃,k=1的精确值3与8/3将两者区分，P₃,k=2提供删除最小度假设后的真实正权取等非团例子。来源PDF未改写，说明单列于BOUNDARY_NOTES.md。当前已记录的未完成数学项目为空；开放研究问题和文献优先权不据此宣称解决。
