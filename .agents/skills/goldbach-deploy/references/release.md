# 发布与回滚

## 网站运行时（Goldbach-Proofs/goldbach-web）

网站页面、脚本、样式、接口、CLI 和参与指南都在 [Goldbach-Proofs/goldbach-web](https://github.com/Goldbach-Proofs/goldbach-web) 发布，全程自动，不需要登录服务器。

1. 在 goldbach-web 开 PR 到 `dev`，`web/checks` 通过后合并。
2. 预发 https://staging.goldbach.tech 约一分钟内自动切到合并提交。核对 `/health` 的 `site_revision` 等于合并提交，并打开页面确认效果。预发激活后会在该提交上回写 `staging/health`。
3. 开 `dev` → `main` 的 PR。`main` 要求 `web/checks` 和 `staging/health` 都通过。
4. 合并后生产约一分钟内自动发布。核对两个入口的 `site_revision`：
   - https://www.goldbach.tech/health
   - https://www.movan.tech/goldbach/health

发布器每 60 秒用 `git ls-remote` 检查一次环境分支，先验证候选版本的健康和确切提交 SHA，再切换新请求；失败时保留上一个健康版本继续服务。

本地检查：改了 `deploy/src/`、`tools/cli/` 或 `deploy/web/prompts.py` 后先运行 `python3 tools/build_assets.py` 重新生成 `deploy/site.js`、`deploy/site.css`、`tools/goldbach.py` 和 `join*.txt`，再用 `python3 tools/build_assets.py --check` 确认没有漂移。完整检查是 `ops/check.sh`。

前端产物（`site.js`、`site.css` 等）变更后，线上仍从源站提供。要改用 CDN 发布，由维护者按 goldbach-web README 的 Staging 和 Production 步骤配置 OSS 凭据并更新 `deploy/web/staging-frontend.sha256`。

## 研究任务清单（本仓库）

| 发布内容 | 来源 | 核验 |
| --- | --- | --- |
| 研究任务 | `research/gaps.json`、`research/problems.json` | health 的 `catalogue_revision`、受影响问题的任务 ID、命题和公开状态 |
| Jenkins、Lean 和 checker | `deploy/jenkins/`、`lean/`、`tools/` 中的 Git 文件 | 目标提交对应的 GitHub Check 与 Jenkins 构建结果 |
| nginx 及 systemd | `deploy/nginx/`、goldbach-web 的 `ops/systemd/` 单元与对应 drop-in | 代理配置先过 `nginx -t`，服务单元变更先执行 `systemctl daemon-reload`；由服务器维护者单独更新 |

清单改动合并到 `main` 并通过 `Goldbach CI / catalogue release` 后，数据定时器自动同步到各研究台，不需要手动拷贝。等待同步后逐个核对受影响研究台的公开任务和 health 的 `catalogue_revision`。

在仓库查看 `git status --short`、`git diff --check` 和目标提交差异。只暂存本次文件，用 `git diff --cached --name-status` 核对范围。研究目录改动的完整检查是 `python3 -B research/build_catalogue.py` 加 `python3 -B -m unittest research.test_route_sources research.test_catalogue deploy.test_landau deploy.test_publish_catalogue tools.migrations.test_catalogue_crosswalk`，对应 `.github/workflows/catalogue.yml`；该工作流还用固定版本 Lean 逐条 elaborate 全部已发布命题。只改认证时仍可单独运行 `python -B -m unittest deploy.test_zhihu deploy.test_github_identity`。Lean 类型检查以本次目标提交对应的 `Goldbach CI / catalogue release` 结果为准。验证生成的命题通过类型检查与证明已获得权威核验是不同结果。

## 公网验收

```sh
curl -fsS --retry 5 --retry-delay 1 https://www.goldbach.tech/health
curl -fsS --retry 5 --retry-delay 1 https://www.movan.tech/goldbach/health
curl -fsS https://www.goldbach.tech/api/overview -o /dev/null
curl -fsS https://www.movan.tech/goldbach/api/overview -o /dev/null
```

再检查这次变更的可见效果。页面用浏览器打开中英文入口及适用分站。任务台对照主站 `/api/catalogue-status` 和分站 `/problems/<slug>/api/catalogue-status` 返回的任务；目录变更时 health 的 `catalogue_revision` 应等于本次目录提交。更换讨论群时对照图片中的截止日期、两种入口的图片以及浮窗是否能展开。OAuth 用已登记的主域名，通过授权测试账号或隔离数据核对权限。裁决回传以确切提交的 `Goldbach CI / formal Lean verdict` 和任务台公开记录为准。

## 回滚

网站：把 revert 或修复提交合入 `main`，发布器自动重新发布；候选版本的健康检查或 SHA 核对失败时，发布器保留上一个健康版本继续服务。清单：同样用新的 revert 或修复提交，等定时器同步。nginx、systemd、凭据等由维护者按原步骤恢复。已发布的修正使用新的 revert 或修复提交，不要改写历史。生产 SQLite 有新写入时，恢复旧数据库前先确认数据影响和恢复方案。
