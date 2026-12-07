# Goldbach 源码核验

本版本的 CI 使用 Leck v0.3.6 核验已编译的投稿，可以从含局部 `let rec` 的冻结题面签发参考命题。需要对照裁决时，Leck 和 CheckLemma 可以读取同一份 `.olean`，比较裁决、依赖源码摘要、有序子题和双语描述。

```mermaid
flowchart LR
  G["授权票据与官方题面"] --> C["隔离编译和产物所有权检查"]
  O["现有 .olean 缓存"] --> C
  C --> A["封存目标和获准依赖"]
  A --> R["CheckLemma"]
  A --> L["Leck 内核与 Goldbach 规则"]
  K["节点共享的 Leck 缓存"] <--> L
  R --> V["控制器核对回执"]
  L --> V
  V --> P["原投递队列及发布校对"]
```

Leck 根据产物的实际导入图核验依赖，每次重新重放投稿目标。证明须匹配官方命题，反驳须匹配其否定。拆题先从已验定理读出有序前提，再在同一份定理上见证由这些前提和官方父题构成的完整命题。平台规则复用 CheckLemma 的拆题和公理检查规则。自动组装走同一个源码入口。私有票据、KProof 初验与导出、提交者归属和发布队列仍由 Goldbach 管理。

反驳任务只签发一次官方命题 `P`。Leck 内核用同一份已冻结的表达式构造并核对 `Not P`。控制器从回执中核对运算符 `Not`、原题身份及题面来源。已缓存的原题可以直接使用，重启判题进程后也无需为核对否定式重新载入 Mathlib 的语法扩展。

## 选择运行方式

仓库提供的 `goldbach-ci-site-runner.service` 已设置 `GOLDBACH_SOURCE_JUDGE=leck`。如需切换，可在本机服务的环境配置中覆盖该值。直接调用核验脚本的进程未设置该变量时使用 CheckLemma。

| 值 | 裁决方 | 用途 |
| --- | --- | --- |
| `checklemma` | CheckLemma | 回切原有源码核验入口。 |
| `shadow` | CheckLemma | 封存编译产物后抽样。每节点最多一个影子任务，忙时跳过。运行影子任务的进程没有 Desk 回调。 |
| `compare` | 两方须一致 | 离线验收。接受时比较完整业务清单，拒绝时比较拒绝类别，差异或执行故障终止本次对照。 |
| `leck` | Leck | CI 主机服务的默认值。接受回执携带引擎版本、判据摘要、目标产物摘要及原命题和见证命题的身份。 |

显式选用新后端的正式任务由当前节点执行。首次遇到新题面时，Leck 在本会话独立的受信题面环境中解析。后续题面共享同一环境，目录切换后仍按原有身份核对已签发的题面。

Jenkins 的源码守卫、Lean 编译、KProof、CheckLemma 和 Leck 均使用 `runc`，容器进程共享宿主机内核。Leck 的单次和常驻核验容器都禁网，以非 root 用户运行。编译器看不到 Leck 的可写缓存。Docker 通过 cgroup 执行各阶段的资源配额。Leck 默认最多并行核验 4 个模块，每模块 1 个线程，CPU 配额最多相当于 4 核。普通核验的内存上限为 16 GiB，GRH 为 48 GiB，均禁用 swap。核验沿用任务的源码复核时限。超时、进程异常或回执不完整均作为执行故障处理。

使用 16 线程编译投稿或社区依赖时，如果 Docker 确认编译容器耗尽内存，控制器会在新容器里用 1 个 Lean 线程重新编译当前文件一次。重试沿用相同的内存限额。两次尝试共用该文件的编译时限，投稿为 60 分钟，每个依赖为 30 分钟。只有成功编译并通过产物检查的文件才进入后续核验。

## 准备受信版本

先按仓库的 Jenkins 受信快照流程准备**尚未切换**的候选快照。以下命令在 Linux x86_64 的受信构建环境运行。从同一份已审阅的 Goldbach 提交安装控制器和发布器模块，其中包括 `leck_authority.py`、`leck_source.py`、`leck_resident.py`、`leck_shadow.py` 和旁边的 `leck/` 目录。候选快照也要包含同一份规则源码，供发布器与 Git 树核对。执行节点预先加载固定摘要的运行镜像。固定的 Leck 提交、Lean 提交和运行镜像见 [engine.json](engine.json)。

```sh
# LECK_SRC 是本机 Leck 仓库，SNAPSHOT 是已建好基础库并已有最终目录名的候选快照。
# BUNDLE 是新的版本目录，TOOLCHAIN 是该快照所用的 Lean 工具链目录。
bash deploy/jenkins/leck/build.sh "$LECK_SRC" "$BUNDLE"
python3 deploy/jenkins/leck_authority.py admit \
  "$SNAPSHOT/lean" "$TOOLCHAIN" "$BUNDLE" "$SNAPSHOT/lean/.leck-authority.json"
python3 deploy/jenkins/leck_authority.py check "$SNAPSHOT/lean" "$BUNDLE"
```

修改 `lean/CheckLemma.lean` 时，先按受信快照流程在候选工程构建 `lake build checklemma`，同一版本将用于 KProof 和源码对照。用候选控制器执行上面的 `check`，核对控制器源码、快照内的发布规则、准入身份及四个可执行文件的实际摘要。准备期间让旧控制器继续从原版本目录运行。切换前暂停新的正式核验派发，等旧核验和所有旧 Leck 待发布回执处理完，再一起切换 runner、发布器、程序包与快照。新版 runner 在开放套接字前也会执行准入核对。核对通过后恢复派发。

拆题检查从内核已重放的投稿定理中读取两到四个有序子题。父题的结论必须与冻结题面结构相同，允许重命名 universe 参数。遇到 `match`、策略子证明或 `let rec` 产生的局部声明时，检查器在受信基础库单独展开官方父题，逐一核对这些声明的类型和定义体。用户添加的普通辅助定义仍受拆题的单定理规则约束。最后，Leck 用原定理见证完整的 `子题₁ → 子题₂ → 父题`，发布器核对有序子题和官方题面的摘要。

构建脚本按固定 Git 对象编译 Rust 驱动和原生 Lean 规则。准入步骤核对构建物、源码和工具链，独立检查定义根，对基础库、包搜索顺序及工具链里的编译产物计算摘要。在同一基础库上发布证明或目录时，按受信流程继承准入文件。重建基础库或更换判题程序时，在候选目录移除继承的准入文件再重新准入。准入文件采用独占创建，已选中的快照保持只读。

控制器和发布器均设置 `GOLDBACH_LECK_BUNDLE` 指向这份只读程序目录。跨节点安装时，分发一次构建得到的完整目录，包括 `bundle.json`。准入绑定每个可执行文件的实际 SHA-256，独立重建同一提交可能会产生不同的二进制摘要。按下表配置源码核验控制器。

| 变量 | 内容 |
| --- | --- |
| `GOLDBACH_LECK_STORE` | 专用 Leck 产物库。创建在控制器私有父目录内，产物库目录可由容器 UID 65534 写入。多个判题容器使用同一目录。 |
| `GOLDBACH_LECK_SHADOW_DIR` | 影子模式使用的控制器私有目录，权限 0700。与正式任务工作目录位于同一文件系统，以便短时间硬链接已封存产物。 |
| `GOLDBACH_LECK_JOBS` | 每个核验容器可同时处理的独立模块数，1–4，默认 4。容器 CPU 配额同步设置；离线回放可以使用更小的上限。 |
| `GOLDBACH_LECK_GOAL_MAX_HEARTBEATS`、`GOLDBACH_LECK_GOAL_MAX_REC_DEPTH` | 官方题面解析的 heartbeat 和递归深度上限，缺省沿用 Lean 默认值。每个请求将配置传给题面签发、拆题检查和见证，并核对回执里的实际限制。 |
| `GOLDBACH_LECK_IMPORTS` | 可选的公开 GRH 只读快照，路径末尾是发布器给出的 SHA-256。目录独立于可写内核缓存，由控制器发布，判题容器只读挂载。 |
| `GOLDBACH_LECK_SOCKET` | 可选的节点本地常驻服务套接字。未设置时，每份投稿启用一个独立核验容器。 |

保留现有 `GOLDBACH_LEAN_DEP_CACHE`。社区编译键和读取位置沿用原实现。Leck 自己的内核产物写入 `GOLDBACH_LECK_STORE`，首次遇到某组依赖时生成。该目录可能含有未公开的投稿，只在受信核验进程间共享。软件补丁升级能否复用这些产物取决于 Leck 的内核缓存格式、工具链、架构、基础库、编译产物及其依赖身份。新投稿目标每次接受前均须有新的内核见证。[Leck 缓存格式](https://github.com/Goldbach-Proofs/leck/blob/v0.3.6/docs/artifact-cache.md)

同一台 CI 主机已有受信核验器写入的完整回放缓存时，等写入结束，把 `records/`、`objects/`、`queries/records/` 和 `queries/objects/` 按原结构复制到新的私有持久目录。校验记录引用的对象及其 SHA-256，给容器 UID 65534 写权限，再把 `GOLDBACH_LECK_STORE` 指向该目录。兼容的社区模块、GRH 依赖、题面和公理审计记录可以一起复用。

如果只保存了公开 GRH 依赖，可以用该副本初始化新库。以下命令在首次启动核验器前执行，`SEED` 包含 `store/records` 和 `store/objects`，`NEW_STORE` 是尚不存在的新路径。保留原始副本供以后复查。

```sh
test ! -e "$NEW_STORE" && cp -R -- "$SEED/store" "$NEW_STORE" && chown -R 65534:65534 "$NEW_STORE"
```

如果另外保存了经核对的公开模块公理审计记录，可以在启动前把该副本的 `queries/` 复制到新库。这样首次处理新投稿时就能复用这些模块的审计结果。仅使用由受信核验器签发、与所选基础库匹配的公开模块记录。

```sh
test ! -e "$NEW_STORE/queries" && cp -R -- "$PUBLIC_AUDITS/queries" "$NEW_STORE/queries" && chown -R 65534:65534 "$NEW_STORE/queries"
```

## 发布共享的 GRH 依赖快照

选定不可变源码快照并完成 Leck 准入后，可以准备一份只读的依赖快照。主机上的每个新核验进程都能直接打开它。首次构建可以读取上一步导入的内核缓存。以下命令只读取获准的公开模块，最后输出可设为 `GOLDBACH_LECK_IMPORTS` 的完整目录。

```sh
python3 deploy/jenkins/publish_leck_imports.py --snapshot "$SNAPSHOT" --toolchain "$TOOLCHAIN" \
  --bundle "$BUNDLE" --store "$NEW_STORE" --output "$READONLY_SNAPSHOTS" --jobs 4
```

离线验收时可以用 `--admission "$ADMISSION"` 指向另存的准入文件。跨机器复制后，先用 `"$BUNDLE/leck" imports validate "$DESTINATION" --expected "$TRUSTED_ID"` 核对每个文件，再以只读方式提供给核验节点。保持目录由控制器独占写权限。题目引用新的社区依赖时，Leck 仍按实际导入和编译摘要核验。

## 常驻会话

在受信执行节点，用与控制器相同的账户和 Leck 环境变量启动可选服务。选择一个控制器拥有的 0700 私有状态目录。

```sh
python3 deploy/jenkins/leck_resident.py --state "$STATE" \
  --snapshots "$SNAPSHOTS" --toolchain "$TOOLCHAIN"
# 在控制器的环境中设置 GOLDBACH_LECK_SOCKET=$STATE/judge.sock
```

套接字只接受同一系统用户的请求。一个会话串行处理源模块，切换快照、规则、导入预热类型或内存档位时轮换。守卫提供实际导入范围时，服务可以用 `warm_imports` 固定 `Main` 和选中的社区依赖。Leck 逐项比较后续请求的依赖摘要，遇到新增或变化的绑定自动走常规解析。空闲 90 秒或处理 16 个请求后回收或在下次使用时重开。每个请求独占封存目录，使用独立请求标识，前一目标在交还执行权前清理。繁忙或尚未启动时，新请求可以使用独立容器。接收任务后如连接断开或超过时限，关闭该会话并记录执行故障。两种执行方式共用同一份磁盘缓存。

## 在 CI 机器离线复查

### 预热共享缓存

SSH 到主 CI 服务器，从已通过发布检查的版本安装 `warm_proof_cache.py`、`warm_leck_cache.py` 和配套的 `verify_proof.py` 到 `/opt/goldbach-ci/controller/`，安装同版本的 `goldbach-cache-warm.service` 到 `/etc/systemd/system/`，然后执行 `systemctl daemon-reload`。预热可单独启动和停止。

```sh
# 只预热指定的受信模块及其依赖
python3 -Bu /opt/goldbach-ci/controller/warm_proof_cache.py Conjectures.NoThreeInLine.DetSwap

# 完整跑一遍，从 GRH Main 开始。每组占用至多 1 核，默认一次执行一组
systemctl start goldbach-cache-warm.service
journalctl -u goldbach-cache-warm.service -f
systemctl stop goldbach-cache-warm.service
```

脚本从正在接单的主 runner 读取已准入的 Leck 版本、受信快照及两个缓存目录。缺失的社区依赖使用正式编译键生成 `.olean`，Leck 把通过内核重放的模块写入正式共享目录，完成一组即可供后续任务使用。日志中 `replayed` 表示本次重放，`reused` 表示复用。升级 Leck 时，正在运行的预热会等当前组结束，重新读取服务配置及已安装的脚本；不需要手动修改版本号。直接运行脚本可以指定 `--jobs`，内存上限按并发组数累加。预热只处理已登记的依赖，正式核验仍会重新检查投稿本身。

### 重放一份投稿

准备一个私有目录，保存任务原先经过文件守卫的输入，包括 `proof.lean`、`statement.txt`、`pr.module`、`task.kind`、`base-imports.txt`、`outside-build-order.txt` 和当时生成的两个导入 JSON（如有）。选择原不可变快照，用正式回执校对源码与依赖摘要。对正在服务的快照做测试时，把准入文件写到独立测试目录，并通过 `--admission` 指定。

```sh
python3 deploy/jenkins/replay_leck.py --case "$CASE" --snapshot "$SNAPSHOT" \
  --bundle "$BUNDLE" --admission "$ADMISSION" --state "$PRIVATE_REPLAY_DIR" \
  --toolchain "$TOOLCHAIN" --ownership .github/scripts/build-ownership.sh --receipt "$RECEIPT"
```

脚本使用独立编译缓存、独立 Leck 缓存及临时工作目录。默认使用 1 CPU，可加 `--jobs 4` 按候选配置回放，单模块保持 1 线程，普通任务内存上限 16 GiB、GRH 上限 24 GiB。两个核验器消费同一次编译的产物。`archived_match=true` 表示裁决和业务清单与原回执完全一致。私有源码、题面、上传票据和诊断留在受信机器。

## 巡检与切换

需要复查某次正式核验失败时，可以按北京时间和 Jenkins 任务编号在主 CI 服务器查到原始投稿、内部诊断及实际运行参数。参见[查看 CI 的失败投稿](../failure-archive.md)。

判断 GRH 缓存是否命中，可以一起看 `reused`、`target_replays` 和 `lane`。例如，`reused=803`、`target_replays=1` 表示复用了 803 个依赖的核验结果，并重新核验了一次投稿。新进程要把依赖恢复到内存。第一次遇到未缓存的题面时，Leck 直接用启动时读入的基础模块初始化语法扩展。若原题已缓存，反驳任务可以直接使用冻结题面。比较不同题目的延迟时，记录整次 `seconds`、首条请求的 `setup.setup_ms` 和每条请求的 `request_ms.reference_goal`，同时注明题面是否已缓存。只比较 `request_ms.module` 会漏掉题面和平台规则检查。

首次上线先升级能识别两种回执的发布器，准备好受信快照、程序包和持久缓存。等主机 runner 的在途任务结束，按受信快照流程切换 `current`，安装本版本的 `goldbach-ci-site-runner.service`，执行 `systemctl daemon-reload` 后重启该服务。新任务直接使用 Leck。用首条真实投稿的 `run_id` 核对控制器日志、Desk 回执，以及已接受证明的发布结果。

控制器日志中的 `Goldbach source judge` 包含执行方式、耗时、依赖复用数和目标重放数。新进程首条成功回执的 `setup` 记录建立依赖快照、向 Lean 载入依赖的毫秒数及载入模块数。每条成功回执的 `request_ms` 分别记录准备官方命题、模块核验、准备实际待证命题（含拆题检查）、定理与平台规则检查的毫秒数。另行启用 `shadow` 时，用 `journalctl -t goldbach-leck-shadow` 查看裁决匹配、差异、繁忙跳过和执行故障。

发布器核对当前判据、题面、依赖源码以及 GitHub 目标树。判据失配的 Leck 回执需要重新核验。恢复后续任务的原路径时将 `GOLDBACH_SOURCE_JUDGE` 设为 `checklemma`，排空在途任务并保留既有回执及两套缓存，按原受信快照切换流程操作。
