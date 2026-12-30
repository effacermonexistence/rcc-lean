# RCC · When can a changing system still be stopped?

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[Download the complete research handoff](RCC-Research-Handoff.zip?raw=true) · [SHA-256](RCC-Research-Handoff.zip.sha256) · [한국어 보고서](RCC-Five-Rate-Frontier/REPORT.ko.md) · [Moving 인계 대조](review/READING.ko.md)

Two installations have the same list of possible workloads and the same list of observation instabilities. One can clear every case in **four** physical actions. The other needs **six**. The only change is whether the heavier work can coincide with unstable readings. [See the checked construction](RCC-Five-Rate-Frontier/proof/Separation.lean#L16-L48).

## Choose a starting point

| Goal | Open |
|---|---|
| Read the mathematical argument | [Paper](RCC-Five-Rate-Frontier/MATHEMATICS.md) · [Prior-art reductions](RCC-Five-Rate-Frontier/ORIGINALITY.md) |
| Reproduce the 744-theorem build | [Original 503,488-byte ZIP](RCC-Five-Rate-Frontier.zip?raw=true) · [SHA-256](RCC-Five-Rate-Frontier.zip.sha256) · [Expanded files](RCC-Five-Rate-Frontier/) |
| Find a theorem or inspect its dependencies | [Theorem index](RCC-Five-Rate-Frontier/INDEX.md) · [All declarations](RCC-Five-Rate-Frontier/logs/lean/INDEX.json) · [Axioms](RCC-Five-Rate-Frontier/logs/lean/AxCheck.log) |
| Challenge the claims | [Independent reviewer brief](RCC-Five-Rate-Frontier/HANDOFF.md) · [Finite contrasts](review/contrast.py) · [Scope and counterexamples](review/READING.ko.md) |
| Revisit the earlier work | [22-study catalog](https://github.com/effacermonexistence/rcc-lean/blob/df4c0da5035649acfb2648811b7a47f00e516343/research/review-handoff/CATALOG.md) · [Control Integration](../control-integration/) · [Local Audit](../local-audit/) · [Moving](../rcc-moving/) |

### What the two questions measure

**Sustainable pace.** In a two-lane, single-active-workload model, the [uniform threshold](RCC-Five-Rate-Frontier/proof/Thresholds.lean#L62) combines issuance, faults, observation, repair and physical service. The [general window test](RCC-Five-Rate-Frontier/proof/UnifiedRates.lean#L53) keeps correlations between admissible histories. Improvement units have a specified cost. The result is not a measurement of real AI capability growth.

**How large must a counterexample be?** In a particular binary channel with one address, a singleton local value and two old labels, the worst-case minimal failure certificate has size 16 with exactly three queries and 30 with up to three. More policy choices can make impossibility harder to certify. This counts hidden initial scenarios, not the number of queries or the cost of finding the certificate. [Fixed length](RCC-Five-Rate-Frontier/proof/Length.lean#L71) · [Early stopping](RCC-Five-Rate-Frontier/proof/LiveSharp.lean#L141).

## Reproduce

From this directory on a checkout of this research branch, with Lean 4.19.0 (Std only) and Python 3.12:

```sh
python3 -B review/contrast.py
python3 -B RCC-Five-Rate-Frontier/verify.py --parents parents
```

For a portable copy use [the complete handoff](RCC-Research-Handoff.zip?raw=true) and [its offline instructions](review/START.md). The outer file preserves the previous review pack of 22 studies, Control Integration, Local Audit, Moving and Five-Rate Frontier as distinct ZIPs, plus this review's portable notes and checks. No hidden credential, product repository or original session is required. The smaller original ZIP alone suffices for the main proof replay.

## Evidence and boundaries

- [Build and axiom summary](RCC-Five-Rate-Frontier/logs/lean/SUMMARY.json): 103 compiled modules, 1,418 explicit declarations, 744 distinct theorems and lemmas, 96 deliberate rejections. [Finite checks](RCC-Five-Rate-Frontier/logs/finite.json): 62,481 comparisons, no mismatches. This is a Mac arm64 replay, not a new Linux CI run.
- [Publication replay](review/five-rate-replay.log) · [Moving driver output](review/moving/driver.log) · [Independent finite checks](review/contrast.log) · [Earlier collection integrity](review/historical.log) · [Publication manifest](PUBLICATION.sha256).
- Count shared sources once. The merged build is 627 earlier declarations of theorem/lemma kind (including 12 Local), 19 additional Moving theorems, and 98 Five-Rate additions. The 535-theorem control package overlaps the earlier layers. The 22-study pack is an archive collection, not one combined build.
- The original source tree, handoff and ZIP keep their historical local-status wording. This branch publishes the checked snapshot as a research supplement. Earlier tags, releases and production code are unchanged. It is not a certification of deployed hardware or a claim of mathematical priority.
