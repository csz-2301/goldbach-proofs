# 查看 CI 的失败投稿

SSH 到主 CI 服务器。正式核验失败的记录放在 `/var/lib/goldbach-ci-failures/YYYY-MM-DD/HH/job-<job_id>/`。日期和小时使用北京时间，以首次观察到任务结束的时间分组。目录只允许 CI 服务账号和 root 读取。

```sh
cd /var/lib/goldbach-ci-failures
ls 2026-12-05/09
cd 2026-12-05/09/job-12345
jq '{job_id,run_id,jenkins_build,verdict,reason,task,source_status}' failure.json
jq -c 'select(.stage == "compile_start" or .stage == "compile_exit")' events.jsonl
sha256sum proof.lean
```

- `proof.lean` 保存 CI 收到的原始字节。用 `failure.json` 的 `source_sha256` 核对；有私有投稿登记时还会记录登记的摘要及比对结果。
- `failure.json` 记录题号、模块、投稿类型、冻结题面、提交和运行编号、Jenkins 结果、最终裁决及内部诊断。已开始的任务还记录受信快照路径、工具链和 Leck 准入信息。已知信息取决于失败发生的阶段。
- `events.jsonl` 按顺序记录到达的阶段，包括 KProof、编译参数、编译退出码、OOM 后的实际重试线程数及剩余时限，以及 Leck 的 jobs、线程、缓存和内存设置。编译错误保留末尾最多 16,000 个字符，便于定位 Lean 报错。任务在执行前就结束时可能没有此文件。

私有投稿在清理收稿目录前暂存，PR 投稿在 CI 取得确切版本的源码后暂存。成功回执会清除暂存。每 30 秒运行的原有回执服务也会对照 Jenkins 终态和活动心跳，归档意外中断的任务。拿不到原稿时会标记 `source_status: unavailable`，并保留能查到的任务信息。分析早于这套机制的失败时，旧系统已经删除的原稿无法从回执还原。

归档和回执沿不同路径保存。上传令牌、服务凭据、整份环境变量、编译产物及 KProof 二进制均不写入归档。记录保存在 CI 主机，后续排查按需访问。归档目录当前没有自动过期策略。

## 部署

从通过正式发布检查的同一提交安装 `failure_archive.py`、`formal_proof.py`、`verify_proof.py`、`site_runner.py` 和 `desk_outbox.py` 到 `/opt/goldbach-ci/controller/`。同步该版本的 `goldbach-ci-site-runner.service` 和 `goldbach-ci-desk-outbox.service`，按受信快照流程排空并切换主 runner。两个服务共用 `GOLDBACH_FAILURE_ARCHIVE=/var/lib/goldbach-ci-failures`，systemd 创建权限为 `0700` 的目录。已部署的独立实例应各自配置与其正式服务相同的归档目录。

用 `journalctl -u goldbach-ci-site-runner -u goldbach-ci-desk-outbox` 查看归档写入错误。临时写不进去时，主机保留暂存和待处理记录；若原始私有稿还未复制，runner 会保留收稿目录的原件。恢复磁盘和目录权限后，回执服务会重试。
