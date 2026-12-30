# RCC · When do short verification trials add up?

Ben Bae · Lua (AI collaborator) · Omar AGI

[Download one self-contained handoff](RCC-Clock-Handoff.zip?raw=true) · [ZIP SHA-256](RCC-Clock-Handoff.zip.sha256) · [한국어 요약](OVERVIEW.ko.md) · [Review instructions](REVIEW.md) · [Prior-source map](PUBLIC-SOURCES.json)

A budget of **2 + 1 + 2** extra observations can work as well as **5** in one trial when the reference state is fixed. If the same report admits multiple reference states, the two schedules can differ even for **the same sensor and the same five replacements**. In the controlled example, one uninterrupted test works; no number of independent two-read tests can rule out the last bad replacement. This comparison counts extra observations after each trial's initial reading, not seconds or tokens.

| Study | Expanded sources | Standalone ZIP | Modules | Added named theorems incl. helpers | Rejected controls |
|---|---|---|---:|---:|---:|
| Contingent Authority | [Clock words and safe transfer](RCC-Contingent-Authority/) | [Public copy](archives/RCC-Contingent-Authority-Public.zip) | 85 | 48 | 11 |
| Clock Resolution | [Reset, depth, memory](RCC-Clock-Resolution/) | [Original](archives/RCC-Clock-Resolution.zip) | 109 | 120 | 25 |
| Clock Alphabet | [Zero-harm obstruction](RCC-Clock-Alphabet/) | [Original](archives/RCC-Clock-Alphabet.zip) | 112 | 19 | 30 |

**Counting rule.** The snapshots are nested, not three independent totals. The last two add 139 declarations over Contingent Authority, or 187 including that study over its 77-module parent. The last build includes 722 named theorem declarations and 1,330 scanned explicit names across the entire 112-module closure. Do not add historical or negative-control counts across snapshots.

## Claims to check

1. [Matched comparison](RCC-Clock-Resolution/lean/MatchedClock.lean#L59) and [same instance](RCC-Clock-Resolution/lean/SameInstance.lean#L43). For a nonempty schedule and maximum reference time n+1, the universal fixed-row criterion is sum ≥ n. For arbitrary pools of positive times attaining that maximum, the worst-case criterion is peak ≥ n. Each trial starts fresh and rejection is disjunctive. The test suite can be tailored to the target family, not to which target is actually present.
2. [Sharp finite cutoff](RCC-Clock-Resolution/lean/ClockTight.lean#L61). The number of distinct old timers and the replacement time jointly constrain the necessary depth.
3. [Carried observations](RCC-Clock-Resolution/lean/Carry.lean#L32). On the blackout instance, exact deterministic monitoring with arbitrary order and repeats requires and attains n bits. This is a different interface: stable underlying instance and trusted observations, not just test verdicts. [Residual equivalence](RCC-Clock-Resolution/lean/CutMemory.lean) uses a classical right-language argument.
4. [Failure of the naive zero-harm change](RCC-Clock-Alphabet/lean/Collision.lean#L7) and [sharp three-output theorem](RCC-Clock-Alphabet/lean/BinaryEdge.lean#L97). The binary construction needs its harm distinction. With all reference harms zero and the specified timers, three distinct outputs are necessary and sufficient for the **joint extremal property** defined by Binary.hard, n ≥ 2. This is not a general requirement for any separation.

These are conditional mathematical results. No general safety claim about deployed AI, algorithmic efficiency of classical witnesses, or historical priority follows from compilation.

## Offline verification

Verify the outer hash before extracting. From the directory containing this README, with a real Lean 4.19.0 bin directory on PATH and Python 3.12, inspect the scripts and run:

```sh
python3 -B verify_handoff.py
lean --version
set -eu
for p in RCC-Contingent-Authority RCC-Clock-Resolution RCC-Clock-Alphabet; do
  tmp=$(mktemp -d)
  python3 -Bu "$p/verify.py" "$tmp/build"
  cmp "$tmp/build/logs/INDEX.json" "$p/evidence/logs/INDEX.json"
  cmp "$tmp/build/logs/Reject.log" "$p/evidence/logs/Reject.log"
done
python3 -B RCC-Contingent-Authority/audit.py
python3 -B RCC-Clock-Resolution/finite.py
python3 -B RCC-Clock-Resolution/memory.py
python3 -B RCC-Clock-Alphabet/faces.py
```

The first command checks integrity, not proofs. [Recheck logs](recheck/) record new local macOS arm64 builds for this handoff. The three generated logs directories matched the archived ones byte for byte (92, 117, 120 files). Four finite checks also matched. The stale 13/15 labels in the predecessor's historical raw log are not its actual module/control counts. The corrected driver produced 8 extensions and 11 rejections. Its historical Results helper writes in the disposable build directory only. The two later drivers use distinct helper names.

## Distribution scope

[Five-Rate handoff](history/RCC-Research-Handoff.zip) includes its own 22-study predecessor, Moving, Local Audit and Control Integration. [Autonomy](history/RCC-Autonomy.zip) is a parallel archive. These retain their historical evidence and were not all recompiled in this recheck. The source map covers 4,330 Lean paths, 447 distinct Lean blobs and 47 distinct ZIP blobs in 18 pre-publication branch-tip trees. Ten release tags are indexed by commit; this is not an archive of every historical Git object. Nested paths use !/ to enter a ZIP. Use separate extraction directories for historical archives.

The two Clock archives retain their exact original bytes. The public Contingent Authority copy removes two occurrences of a local absolute path from evidence/first.log and updates that file's digest. The other 186 files, including every Lean source, are unchanged. The original is preserved separately. No private working copies or product components are part of this handoff. See [reuse notices](notices/REUSE.md). Upstream material retains its existing terms.
