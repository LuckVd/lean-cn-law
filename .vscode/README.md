# VS Code 工作区

本目录只放工作区入口和说明。打开仓库时会推荐官方 Lean 4 扩展；
不会安装扩展，也不默认替换 Lean 语言服务器或修改用户配置。

- 官方扩展与 InfoView 界面由 [vscode-lean4](https://github.com/leanprover/vscode-lean4/blob/master/lean4-infoview/README.md) 提供。
- [术语预览转接](../scripts/lean_term_preview_server.py) 在送给 Lean 的编辑缓冲区补齐导入，不写回作者文件。
- [位置映射](../scripts/lean_term_preview_protocol.py) 处理诊断、目标和定义跳转。编辑器里的源码位置与法源索引中的历史条款位置是两套坐标。
- [真实条文回归](../scripts/tests/editor/test_lean_term_preview_real_article.py) 验证转接层与 Lean 的交互。

可选预览需要与当前代码版本配套的完整 SQLite 术语索引。转接程序以
`python3 scripts/lean_term_preview_server.py --index <索引路径> --revision <提交号> -- lean --server`
启动；这是供编辑器启动的语言服务器入口，不是让作者每次手动执行的任务。没有合格索引时继续使用普通 Lean 配置，不提交个人索引路径或临时启动参数。

## 在条文末尾查看回归

macOS 或 Linux 上，先用 Lake 构建该条和测试依赖。可在仓库根目录运行

```sh
lake build CnLaw CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionStateNature CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionOrganization CnLawNational.N.Constitution.S001
code .vscode/embedded-tests.code-workspace
```

没有 `code` 命令时，在 VS Code 选择“文件 → 从文件打开工作区”，打开
[内嵌测试工作区](embedded-tests.code-workspace)。只在信任的仓库使用。该工作区通过
`lean4.envPathExtensions` 将[启动脚本](../scripts/embedded-preview-bin/lake)加入扩展进程的 PATH。
它只在本仓库根目录接管 `lake serve`，其他命令仍交给原 Lake。无需术语索引。

打开带 `CNLAW-EMBEDDED-TESTS` 的已登记条文，在末尾的证明中移动光标查看
InfoView 目标。失败的 `#guard` 会在原行报错。改动无需保存。编辑器的文本着色
仍可能显示为注释，成功的 `#guard` 通常没有消息。关闭该工作区、直接打开仓库文件夹即可退出预览。

[预览](../scripts/embedded_test_preview.py)只改变送给 Lean 的内存副本。
它将测试依赖放入预览文件头，并在本条声明之后检查测试。遇到直接反向导入本条的本地测试依赖，
转接层读取已保存的依赖源码，在本条与测试之间展开，避免导入自身。
因此预览时正文也可见测试所需的额外导入。提交前仍要用作者预检分别检查生产模块和独立回归。
不要依赖预览中的额外导入给正文补依赖。此入口不改写源文件，也不改变常规构建和查询。

## 逐层折叠句法树

在上面的内嵌测试工作区中，点击行号旁的箭头可以收起或展开这一行下面缩进更深的内容。
例如在第四条中，收起 `| NOUN "歧视"` 会保留同级的“和”与“压迫”。
收起父级 `| NOUN` 则会隐藏这三个子项。词下的 `use_term` 和 `model` 也能单独折叠。
要同时折叠同一深度的多处内容，可在命令面板搜索“折叠级别”（Fold Level）。

此工作区对所有 Lean 4 文件使用 VS Code 的缩进折叠。折叠边界由换行和缩进决定，
单行叶节点没有可折叠的内部行。直接打开仓库文件夹可恢复原有的 Lean 折叠方式。
