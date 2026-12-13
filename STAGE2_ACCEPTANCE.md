# 阶段二验收

阶段一通过记录见 [阶段一验收](STAGE1_ACCEPTANCE.md)，冻结提交为 `569f82c`。Lean 和 Verso 原生回放使用同一份阶段二源码快照 `1bbece763fdef3b0e7f0ce4673f05242be66696d`。本仓库的数学证明源码和工具链配置取自附有该验收记录的提交 `9a508a21a73f08e9c2959caf9e1830ea3f31e37f`。

- Lean 固定工具链为 `leanprover/lean4:v4.34.1`，完整 Lake 构建通过。
- 已检查 221 个登记声明的公理依赖。源码与传递审计中的证明缺口、自定义公理和导入环均为零。
- 论文贡献共 48 项（含 9 项定义），阶段二义务共 14 项，其中 EXT 为 8 项。
- Verso 图覆盖 50 个登记目标和 8 个外部输入。58 个节点均已连同依赖完成。

构建证据见 [Lean 运行回执](reports/audits/G2_lean_exit.json) 和 [Verso 运行回执](reports/audits/G2_blueprint_exit.json)。声明和依赖检查见 [Lean 审计](audit/validation.json)、[原始 G2 Blueprint 审计](reports/audits/G2_blueprint-validation.json) 和 [登记表验收](reports/audits/G2_registry.json)。

[当前版本的 Blueprint 审计](audit/blueprint-validation.json)对应本仓库随附的文件。原工程的审计还计入了论文 PDF。两版的证明模块、声明及数学依赖一致。
