# 阶段一验收

验证快照 `569f82c57f37ff128dbfdeb045c6f6e104072a90`，范围为附件第 1–8 节与 Remark 1.2。PDF SHA-256 为 `0d4a818d1edec4638ce7e8caa86bdb35a8b5de5508dbe7b934cb08db62043ed6`。
Lean `leanprover/lean4:v4.34.1`，Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`，Verso Blueprint `a1cf70667112dcffe15faea9f8783e63dd9644e8`。

## 构建、公理与定义

- 普通 `lake build` 通过。扫描覆盖 190 个 Lean 文件，核心 `sorry`、定义 `sorry`、自定义公理、导入循环均为零。
- 原生 `#check` 和 `#print axioms` 覆盖 200 条登记声明。没有探针失败或自定义公理。
- 两个已登记外部证明根仍开放。主结论继承 `EXT-yor-bridge-atom`。`EXT-cover-heat-kernel` 是对数覆盖端点密度的阶段二义务。

## 陈述与前提

逐项对照 PDF 第 4–5 页和第 14–15 页的证明。路径空间、二维高斯坐标方差、原点起始条件和固定时长缩放与正文一致。`IsPlanarWienerLaw` 固定连续 Wiener 概率律，`planarWienerMeasure` 已有对应构造。

- `BrownianWinding.singleLevelAsymptotics`。定理 1.1 覆盖双侧有符号绕数、各个 p>0、几乎处处界及任一固定正时长的运动。
- `BrownianWinding.loopSectorMoments`。推论 1.3 保持每个 p>0 的矩极限及非负二阶矩误差，环路均值对所有非零整数绕数成立。
- `BrownianWinding.motionSectorMeans`。命题 1.4 保留角向约定中带符号的 −1/n、闭弦约定的二阶渐近，以及 p≥1 的下界。
- `BrownianWinding.cumulativeAsymptotics`。推论 1.5 使用 n≥N 的单边累计面积，均值首阶修正为 1/(2N)，覆盖运动和单位环路。
- `BrownianWinding.singleSectorOccupation`。定理 1.6 在一个满测事件上同时对所有有界连续试验函数给出弱收敛。每个固定有界 Lipschitz 函数有几乎处处和 Lᵖ 定量界。

Remark 1.2 的 Werner 绕数目标由起点与终点确定，与原水平的距离至多为一。原定理和占用测度定理覆盖该约定。

## 图与登记

原生站点构建、查询及持久化检查通过。登记有 50 个论文目标、48 项论文贡献（含 9 项定义）、9 个外部输入组。Verso 核对 147 条手写依赖和 55 个关联节点。

[阶段一目标表](reports/audits/G1_targets.json)将 48 项论文贡献分为 34 项已验证和 14 项条件性完成。[阶段一 Lean 审计](reports/audits/G1_validation.json)中有 21 条声明直接或间接依赖 `sorryAx`。

[阶段一 Verso 图](reports/audits/G1_blueprint-validation.json)按图上的依赖关系着色。48 项论文贡献中，30 项连同上游依赖全部完成，18 项自身已完成、上游仍有未闭合节点。图中的数学依赖和 Lean 声明的实际公理依赖分别统计。
