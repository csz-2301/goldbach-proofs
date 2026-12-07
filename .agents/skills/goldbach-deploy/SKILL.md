---
name: goldbach-deploy
description: Deploy or update the Goldbach Open Conjecture Platform, verify the deployed version, or roll back a release. Use for website and task-catalogue updates, Jenkins, GitHub App or webhook changes, and service or nginx configuration updates. Read the deployment plan without changing production when asked only for advice.
---

# Goldbach 项目部署

发布全自动：合并 PR 就上线，不需要登录服务器。

- **网站运行时**（页面、脚本、样式、接口、CLI、参与指南）在 [Goldbach-Proofs/goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web) 发布。改动先开 PR 到 `dev`，合并后预发 https://staging.goldbach.tech 约一分钟内自动切到该提交；确认预发正常后，开 `dev` → `main` 的 PR，合并后生产约一分钟内自动发布。`main` 要求 `web/checks` 和 `staging/health` 通过。
- **研究任务清单**（`research/gaps.json`、`research/problems.json`）在本仓库发布。合并到 `main` 并通过 `Goldbach CI / catalogue release` 后，数据定时器自动同步到各研究台。
- 用公开健康接口的 `site_revision` 核对网站版本，用 `catalogue_revision` 核对清单版本。

从仓库根目录运行命令。发布步骤和按变更类型选择的检查见 [发布与回滚](references/release.md)。生产核验流水线配置在 [deploy/jenkins](deploy/jenkins/)。

- **网站更新**：在 goldbach-web 的 PR 里列出可见效果和测试。上线后确认 `web/checks`、`staging/health` 通过、健康接口显示预期 `site_revision`，并实际打开页面。
- **任务清单**：对照 `research/gaps.json` 和 `research/problems.json`，确认新增 ID 唯一，已发布命题及其哈希按预期保留。合并后等待定时器同步，再逐个核对受影响研究台的公开任务和 health 的 `catalogue_revision`。不要手动把清单拷到服务器。
- **工作流、代理或凭据**：Jenkins 流水线和控制服务使用 `deploy/jenkins/` 的配置。nginx 改动仅涉及项目专属虚拟主机或子路径，配置通过 `nginx -t` 后平滑重载。systemd 单元或 drop-in 修改后执行 `daemon-reload`。这些不在自动发布范围内，由服务器维护者单独更新。

使用有仓库写权限的 GitHub 账号开 PR 和合并；只有获准更新生产时才合并到 `main`。Git、提交描述、日志、截图和命令输出只记录必要的版本与验证结果。部署完成时给出提交 SHA、实际更新文件、线上验证结果和适用的回滚方式。
