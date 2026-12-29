# RCC Control Lab v0.1

Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어 사용법](README.ko.md) · [Standalone HTML](RCC-Control-Lab.html) · [Original ZIP](archives/RCC-Control-Lab.zip) · [Lean theory](theory/Info.lean)

Download the HTML and open it locally. The analyzer computes the smallest fixed signal alphabet for indefinite safety in a supplied finite game. The model controls which outcomes are possible. An omitted physical effect cannot be certified. The JavaScript implementation has been tested against a separate brute-force search on small games. Its equivalence to the Lean specification remains an open audit task.

## Independent Codex audit

Work in a clean copy of this directory. Preserve the input archives and release history. Use Node 20+, Python 3.10+ and Lean 4.19.0.

```sh
sha256sum -c SHA256SUMS
node test.js
node smoke.js
python3 adapter.py | node cli.js > replay.json
cmp replay.json result.json
python3 theory/verify.py
python3 build.py
sha256sum -c SHA256SUMS
```

On macOS use `shasum -a 256`. For the browser check use Playwright with Chromium and run `python3 ui_test.py`. The simulated DOM test does not establish browser compatibility.

1. Compare engine.js against Info.dynamic and Info.dynamicPrice, including the timing of public observations, private sensor equivalence, nonblocking, and permitted history dependence. Check the zero-bit and impossible cases separately.
2. Independently enumerate small games. Validate upper policies and lower certificates without calling the engine to judge its own output. Check every budget below the optimum. Test missing transitions, noisy observations, delayed stop, unauthorized restart, self-modification and correlated failures. Return minimal counterexamples.
3. Reproduce all six examples. Check whether a change of sensor names or ordering changes the answer when the observation partition is unchanged. Confirm that resource limits never become impossibility verdicts.
4. Compare the Cross-Authority study at commit 8291b2abdd26785c4a97a128ded64ba364b7ebc4. Keep installation deadlines and minimum channel widths distinct. Build a small adapter for a real OS-1 path only if its semantics are available. Otherwise label the simulation explicitly. Report every abstraction assumption.
5. Return a Korean report, commands, evidence, discrepancies and fixes on a separate branch. Distinguish reproduced results from untested claims. Do not modify the originals.

The two companion archives in archives/ retain their original proofs and logs. Their theorem counts overlap the theory/ directory.
