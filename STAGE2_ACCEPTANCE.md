# 阶段二验收

阶段一通过记录见 [阶段一验收](STAGE1_ACCEPTANCE.md)，冻结提交为 `569f82c`。Lean 和 Verso 原生回放使用同一份阶段二源码快照 `1bbece763fdef3b0e7f0ce4673f05242be66696d`。本仓库的 Lean 源码和工具链配置取自附有该验收记录的提交 `9a508a21a73f08e9c2959caf9e1830ea3f31e37f`。

- Lean 固定工具链为 `leanprover/lean4:v4.34.1`，完整 Lake 构建通过。
- 已检查 221 个登记声明的公理依赖。源码与传递审计中的证明缺口、自定义公理和导入环均为零。
- 论文新目标共 48 项，阶段二义务共 14 项，其中 EXT 为 8 项。
- Verso 图覆盖 50 个登记目标，生成站点位于 `_out/site`。

构建证据见 [Lean 运行回执](reports/audits/G2_lean_exit.json) 和 [Verso 运行回执](reports/audits/G2_blueprint_exit.json)。声明和依赖检查见 [Lean 审计](audit/validation.json)、[Blueprint 审计](audit/blueprint-validation.json) 和 [登记表验收](reports/audits/G2_registry.json)。
