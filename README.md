# A single-qudit counterexample to the expected inverse sumset estimate

## Original statement

Setting: $d$ an odd prime, $s,t\in\mathbb F_d\setminus\{0\}$ with $s^2+t^2=1$, $U_{s,t}|i,j\rangle=|si+tj,-ti+sj\rangle$, and $\rho\boxtimes\sigma=\mathrm{Tr}_2[U_{s,t}(\rho\otimes\sigma)U_{s,t}^*]$. $S$ is von Neumann entropy (natural log), $D(\rho\Vert\sigma)=\mathrm{Tr}\rho(\log\rho-\log\sigma)$ when $\mathrm{supp}\rho\subseteq\mathrm{supp}\sigma$ and $+\infty$ otherwise. With $\omega=e^{2\pi i/d}$, $w(p,q)=\omega^{-pq/2}Z^pX^q$ and $\Xi_\rho(p,q)=\mathrm{Tr}(\rho\,w(-p,-q))$, the mean state is $\mathcal M(\rho)=d^{-1}\sum_{|\Xi_\rho(x)|=1}\Xi_\rho(x)w(x)$, $R=\mathrm{rank}\,\mathcal M(\rho)$, $\mathrm{MG}(\rho)=1-\max_{0<|\Xi_\rho(x)|<1}|\Xi_\rho(x)|$ (0 if the set is empty), $\lambda=(1-\mathrm{MG})^2$, $\delta_q[\rho]=\exp(S(\rho\boxtimes\rho)-S(\rho))$. The expected estimate (58), for $1<\delta_q[\rho]\le C$, reads $D(\rho\Vert\mathcal M(\rho))\le\frac{\log R}{\log R-\log[1+\lambda(R\,\mathrm{Tr}\rho^2-1)]}\log C$. Take $d=7$, $s=t=2$ (so $s^2+t^2=8=1$ in $\mathbb F_7$), $\rho=\tfrac12(|0\rangle\langle0|+|1\rangle\langle1|)$, $C=\sqrt2$. Then $1<\delta_q[\rho]\le\sqrt2$; $D(\rho\Vert\mathcal M(\rho))=\log(7/2)$; for every $\ell\in[0,1]$ the right-hand side of (58) with $\lambda$ replaced by $\ell$ is at most $\tfrac12\log 7$; and $\log(7/2)>\tfrac12\log7$. Hence (58) fails for this $\rho$ and $C$.

## Source or original work

Mathesis: bu-gu-jaffe-2025-mixed-state-inverse-sumset, version 2.
Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23885950-a-counterexample-to-bu-gu-jaffe-s-expected-mixed-state-inverse-sumset/blob/f37fdda920a33f8aff217ad4157d568b8bf0555f/versions/v2/manuscript/mixed-state-inverse-sumset/note.tex
Statement location: quote_1: bytes 4225..4534 sha256 eb7d607faa85265bce37fe3b36dac7457f1a855a74dcd584fe9af38b8c59b079; quote_2: bytes 3155..3210 sha256 0d77e1d1a641dfc3fedabb949622aa43bcf130d5b8aa7287f4b6c737120855a2
Mathesis target: mathesis-papers/10.5281-zenodo.23885950-a-counterexample-to-bu-gu-jaffe-s-expected-mixed-state-inverse-sumset/direct-cd13b43c04780a8a72ec17c7
Source SHA-256: ec34d7f7a5194a6853c3e3e0e88a634a35ab88572950612704051879efb07bab
Target SHA-256: 8ef07b5c4bad5507f2c62f94c32d883ed6c238a56cc055e583fc7c7520d3386a
Public package SHA-256: f85b5e88f58564ea4dba43cf60de3a00d55ff46206bff518a51388985ef5bfdc

## Definitions and assumptions

definitions: All conventions are from §1 of the note (following BGJ). Qudit dimension $d$ (odd prime), $s,t\in\mathbb F_d\setminus\{0\}$ with $s^2+t^2=1$. $U_{s,t}|i,j\rangle=|si+tj,-ti+sj\rangle$ and $\rho\boxtimes_{s,t}\sigma=\mathrm{Tr}_2[U_{s,t}(\rho\otimes\sigma)U_{s,t}^*]$. $S(\rho)=-\mathrm{Tr}\rho\log\rho$ (natural log, $0\log0=0$). $D(\rho\Vert\sigma)=\mathrm{Tr}\rho(\log\rho-\log\sigma)$ if $\mathrm{supp}\rho\subseteq\mathrm{supp}\sigma$, else $+\infty$. $Z|j\rangle=\omega^j|j\rangle$, $X|j\rangle=|j+1\rangle$, $\omega=e^{2\pi i/d}$, $w(p,q)=\omega^{-pq/2}Z^pX^q$ (with $1/2$ meaning $2^{-1}\in\mathbb F_d$); characteristic function $\Xi_\rho(p,q)=\mathrm{Tr}(\rho\,w(-p,-q))$. Mean state $\mathcal M(\rho)=d^{-1}\sum_{|\Xi_\rho(x)|=1}\Xi_\rho(x)w(x)$ (retain exactly the characteristic coefficients of modulus one). $R(\rho)=\mathrm{rank}\,\mathcal M(\rho)$; $\mathrm{MG}(\rho)=1-\max_{0<|\Xi_\rho(x)|<1}|\Xi_\rho(x)|$ ($=0$ if the set is empty); $\lambda=(1-\mathrm{MG}(\rho))^2$; $\delta_q[\rho]=\exp(S(\rho\boxtimes\rho)-S(\rho))$. The expected estimate (BGJ 58), when $1<\delta_q[\rho]\le C$: $D(\rho\Vert\mathcal M(\rho))\le \frac{\log R}{\log R-\log[1+\lambda(R\,\mathrm{Tr}\rho^2-1)]}\log C$.

domains: $d=7$, $s=t=2\in\mathbb F_7$; $\rho$ is the $7\times7$ complex density matrix $\frac12(|0\rangle\langle0|+|1\rangle\langle1|)$; $C=\sqrt2\in\mathbb R$; $\ell\in[0,1]\subset\mathbb R$.

quantifiers: A single fixed instance; the only quantifier is $\forall\ell\in[0,1]$ in the bound on the right-hand side.

assumptions: None beyond the explicit choice $d=7$, $s=t=2$, $\rho$ as above, $C=\sqrt2$.

boundaries: Endpoints $\ell=0$ and $\ell=1$ included. In fact $\delta_q[\rho]=\sqrt2$ exactly, so $C=\sqrt2$ is the equality endpoint of $\delta_q\le C$.

nonvacuity: The statement concerns one explicit state; the note verifies $2^2+2^2=8=1$ in $\mathbb F_7$, so the parameters are admissible, and computes $\rho\boxtimes\rho=\frac14|0\rangle\langle0|+\frac12|2\rangle\langle2|+\frac14|4\rangle\langle4|$, $\mathcal M(\rho)=I_7/7$, $R=7$, $\lambda=\cos^2(\pi/7)$, all denominators positive.

prerequisites: Definitions of BGJ (Defs. 6–8, 10); characteristic-function inversion; elementary entropy computations and $\cos$ evaluation of $|\Xi_\rho(p,0)|=|\cos(\pi p/7)|$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

# Lean4Human Proof Workspace

**English** · [简体中文](#简体中文)

Use this template to host one mathematical proposition `P`. The target registry starts empty. A maintainer registers the source, its exact location and the Lean statement. Contributors can then submit a proof of either `P` or `¬ P`. To see which versions of the Books template and the Mathesis layer are installed, run `./tbook template status` from the repository root.

Browse the Lean4Human problem catalog. [English catalog](https://lean4human.org/en/problems) · [简体中文题库](https://lean4human.org/zh/problems)

## Set up a workspace

The template already contains the proof workflows and pinned Lean environment. If you used **Use this template** to create a repository, bind the empty registry and both tool configuration files to its repository name before registering a target. Then check the installed layout from the repository root. [Instance setup](PROJECT.md#merge-rules-for-proof-prs) · [How to register a proposition](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

The layout check reads `lean/targets.json`. With an empty registry, it reports `workspace-installed` and `research_ready: false`. Proof submissions open once the maintainer registers the target and marks it ready. The proposition is undecided while there is no verified solution, including after a failed build. A verified proof of the proposition gives `proved`. A verified proof of its negation gives `disproved`.

A proof can opt into the official trureturing library. The proof workflow resolves the version requested in the solution. [Choose an upstream version](lean/PROOF_SUBMISSION.md#use-a-theorem-from-trureturing)

## Try the examples

- Copy the Mathesis LaTeX manuscript to your writing directory and supply your authors, statement and references. [Sample manuscript](docs/layer-mathesis/manuscript/note.tex)
- With Lean installed, run `lake exe cache get && lake build Solution` inside `lean/demo/` to compile a proof of the binomial square identity for all integers. The demo is a standalone practice exercise. [Demo statement](lean/demo/Target.lean) · [Worked proof](lean/demo/Solution.lean)

## Submit a proof

1. Find the ready target ID and source location in `lean/targets.json`. Read the exact proposition in `lean/targets/<id>/Target.lean`.
2. To prepare a local editor workspace, run `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` from the repository root, using the registered ID.
3. Import `Target` in `lean/proofs/<id>/Solution.lean`. To prove the proposition, declare `wishpool_solution : wishpool_target_prop`. To disprove it, declare `wishpool_disproof : ¬ wishpool_target_prop`. If you have a counterexample, use it to derive the negation in Lean. Place any helper modules under `lean/proofs/<id>/Modules/`.
4. Enable Actions in your fork and push the branch containing your solution and helpers. In your fork’s Actions tab, open the **Paper target contribution** run for the commit you pushed and check the **Fork proof precheck** job. Once it passes for your latest commit, open a pull request against `main`. If you opened one early, close it and open a new PR from the same branch. You can also reopen the original PR to keep its discussion. Read **Mathesis paper proof** on the current PR commit. Open the linked run to see the original proof receipt. In a Lean4Human topic, the portal records whether Lean verified the proposition or its negation.

For a worked submission and the repository's branch and PR conventions, see the [proof submission guide](lean/PROOF_SUBMISSION.md) and [contributing guide](PROJECT.md#contributing). Contributors confirm CC BY 4.0 for original proof contributions in the PR body. [Content contribution terms](PROJECT.md#content-contribution-terms)

In a Lean4Human topic repository, the first verified proof or disproof merged into protected `main` settles the proposition. Lean4Human permanently records the author's GitHub identity in its ledger using the account's immutable numeric ID, and the author becomes the topic maintainer. After that merge, only the first author or users with write, maintain, or admin access to the topic repository may submit CI-verified updates. Lean4Human automatically closes PRs targeting `main` from other authors. [Attribution and merge rules](https://github.com/the-omega-institute/lean4human/issues/133)

Learn how Lean4Human verifies and credits proofs, and see who contributed the first accepted solutions. [Lean4Human Story](https://lean4human.org/en/story) · [Community Honors Leaderboard](https://lean4human.org/en/leaderboard)

Link the GitHub account you use to submit proofs to see your first accepted solutions and later verified PRs under **My verified solutions**. [Account](https://lean4human.org/en/account)

To correct credit for a proof or disproof, select **Report an attribution error on GitHub (public)** on its problem page.

In the A008365 example, the maintainer registered Detlefs's conjecture and a contributor used 17 as a counterexample. The solution-only PR received a `disproved` receipt. GitHub blocked a separate PR that also changed the target. [Registered proposition](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [Verified disproof](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [Rejected target change](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)

## 简体中文

[English](#lean4human-proof-workspace) · **简体中文**

这个模板为每个下游项目接收一个命题 `P`。模板自带空的目标登记表。创建项目后，维护者提交命题原文、出处和 Lean 陈述，贡献者可以用 Lean 证明 `P` 或 `¬ P`。克隆后，在仓库根目录用 `./tbook template status` 查看书库和 Mathesis 两层的安装状态。

可在 Lean4Human 题库浏览命题。[简体中文题库](https://lean4human.org/zh/problems) · [English catalog](https://lean4human.org/en/problems)

### 初始化与本地检查

模板已包含证明工作流和固定版本的 Lean 环境。手动从模板建仓后，先将空的命题登记表和两份工具配置绑定到新仓，再从仓库根目录检查布局。[实例初始化](PROJECT.md#命题-pr-的合并规则) · [命题准备指南](lean/PROPOSITION.md)

```sh
bash docs/layer-mathesis/mathesis check --layout-only
```

布局检查读取 `lean/targets.json`。登记表为空时，安装报告为 `workspace-installed`、`research_ready: false`。维护者登记并开放唯一命题后才接受证明。登记后，解答可以暂空，结论为待定。Lean 验证原命题后记为成立（`proved`），验证同一命题的否定后记为不成立（`disproved`）。编译失败时仍为待定。

解答可以按需启用 trureturing 官方库。证明工作流在验证本次提交时解析解答指定的版本。[选择上游版本](lean/PROOF_SUBMISSION.md#使用-trureturing-定理)

### 本地样稿与 Lean demo

- `docs/layer-mathesis/manuscript/note.tex` 是 Mathesis 的 LaTeX 样稿。复制到自己的写作目录，填写实际作者、陈述和参考文献。
- `lean/demo/` 是初始化安装的独立 Lean 练习。已安装 Lean 的贡献者可以在该目录运行 `lake exe cache get && lake build Solution`，编译对任意整数成立的完全平方公式。这个练习的命题与解答只用于演示。[命题](lean/demo/Target.lean) · [解答](lean/demo/Solution.lean)

### 提交证明

1. 从 `lean/targets.json` 找到已开放的命题 ID 与原文定位，并阅读 `lean/targets/<id>/Target.lean`。
2. 可在仓库根目录运行 `bash docs/layer-mathesis/mathesis harness paper-prepare . <id>` 生成供编辑器使用的 Lake 工作区。将 `<id>` 换成登记表中的 ID。
3. 在 `lean/proofs/<id>/Solution.lean` 导入 `Target`，选择一个方向。证明原命题时声明 `wishpool_solution : wishpool_target_prop`，否证时声明 `wishpool_disproof : ¬ wishpool_target_prop`。给出反例时，用它推出原命题的否定。需要辅助模块时放在 `lean/proofs/<id>/Modules/`。
4. 在自己的 fork 启用 Actions，推送只包含解答及辅助模块的分支。在 fork 的 Actions 页面打开本次提交的 **Paper target contribution** 运行，确认最新提交的 **Fork proof precheck** 通过后，向题仓的 `main` 发起 PR。如果已经提前开了 PR，关闭后从同一分支新开一个即可。想保留讨论，也可以重新打开原 PR。查看当前提交的 **Mathesis paper proof** 检查结果。打开对应运行可查看原始回执。在 Lean4Human 题仓中，门户记录 Lean 验证的是原命题还是其否定。

具体示例见 [Mathesis 解答提交指南](lean/PROOF_SUBMISSION.md)。提交人在 PR 正文确认对原创证明贡献采用 CC BY 4.0。[内容共创协议](PROJECT.md#内容共创协议) · [贡献与协作规范](CONTRIBUTING.md)

在 Lean4Human 题仓中，首个通过验证并合入受保护 `main` 分支的证明或否证确定命题的结论。Lean4Human 用作者 GitHub 账号不可变的数字 ID 将其身份永久记入账本，作者成为题仓维护者。此后，只有首证作者或拥有该题仓 `write`、`maintain` 或 `admin` 权限的用户可以提交经 CI 验证的更新。Lean4Human 会自动关闭其他作者发往 `main` 的 PR。[署名与合并规则](https://github.com/the-omega-institute/lean4human/issues/133)

了解 Lean4Human 如何核验证明和记录署名，也可以查看首证贡献者。[Lean4Human 的故事](https://lean4human.org/zh/story) · [社区荣誉榜](https://lean4human.org/zh/leaderboard)

绑定提交证明时使用的 GitHub 账户，即可在「我的已验证解答」中查看获接纳的首解和后续通过验证的 PR。[用户中心](https://lean4human.org/zh/account)

如需更正证明或否证的署名，请在对应题页选择「向 GitHub 公开反馈署名错误」。

A008365 示例先固定 Detlefs 猜想，再用 17 构造反例。只提交解答的 PR 得到了 `disproved` 回执；另一条 PR 同时改动了目标文件，GitHub 阻止了合并。[登记命题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/2) · [提交否证](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/4) · [拒绝改题](https://github.com/the-omega-institute/lean4human-prover-example-a008365/pull/5)
