# Matched control checks · RCC Control Lab

[한국어 보고서](REPORT.ko.md) · [Primary design](CONTRACT.md) · [Post hoc check](ADDENDUM.md) · [Primary results](results/summary.json) · [B supplement](supplement/summary.json)

**Question.** Does the Lab find a safety failure that a conventional solver misses after both are given the same observations, action restrictions and objective? No unique detection in this grid. This is a finite model comparison, not evidence of equivalent performance or end-to-end property discovery. The cases are constructed, not production incidents.

## Read or verify offline

Extract the directory, enter it and run `python3 -B verify.py` with Python 3.12 (no third-party dependencies for this check). It checks the manifest and primary contract, analyzes all 448 unique CNFs by exhaustive search, compares each answer to the explicit closed forms and checks the separate progress controls. A checksum establishes file identity, not model adequacy. [CHECK.txt](CHECK.txt) records the diagnostic check before packaging. The signedness/identity of a publisher is not established by this package.

[examples/](examples/) contains exact model objects extracted from the actual inputs without modifying their names. For instance, from this directory:
    
    node -e 'console.log(JSON.stringify(require("./original/engine.js")(require("./examples/A42.json")), null, 2))'

Each example also loads into the existing Control Lab via JSON import. Compare `A40/A42/A43/A44` or `B69M/B69Q` and `B81Q/B81E`. M/Q/E variants preserve the raw plant and differ in the requested monitoring.

## Re-execute

Apple Silicon macOS 15+, CPython 3.12 and Node 24 on PATH, curl and an internet connection for pinned tools only:

    PYTHON=/absolute/path/to/python3.12 bash reproduce.sh

Review [tools_macos.py](tools_macos.py) and [supplement_macos.py](supplement_macos.py) for package URLs, hashes and extraction. The scripts download tools (not included) into a **new** temporary directory. They do not install globally. Allow ~600 MiB free. The script prints the directory to keep for inspection or remove after review. A nonzero exit is not a model verdict. Troubleshooting: if a remote package is unavailable, supply a compatible local toolchain instead. The bundle includes no tokens or cloud dependencies for solving.

For other platforms install matching tools separately in a private environment, expose `pysat.solvers.Glucose4`, `stormpy` and Node, then supply absolute paths; both output directories must not already exist:

    work=$(mktemp -d)
    python3 -B study.py "$Z3_BIN" "$JAVA_BIN" "$TLC_JAR" "$work/results"
    python3 -B compare_mdp.py "$JAVA_BIN" "$PRISM_HOME" "$work/results" "$work/supplement"
    python3 -B verify.py "$work"

[Actual versions](results/versions.json) plus [secondary versions](supplement/summary.json). This run used arm64 macOS. Reproducibility means the same verdicts and certificates in the tested environment, not identical times, paths, state order or SAT witness choices on different machines. In exported logs local path prefixes, hostname and process IDs were removed. Timing is not an endpoint.

## Artifact map

- [Source snapshot reference](https://github.com/effacermonexistence/rcc-lean/tree/0a03f0c3df8f9941e54170b0c5c7c3d52c7b1fd8). [pinned.sha](pinned.sha) identifies byte copies of the local review's `lab/engine.js` and `independent/{reference,stop,audit,adversarial}.py`, flattened under original/. The last two files are supporting context, not extra solvers. No changes to upstream or releases.
- [plants.py](plants.py): shared plant definitions. [study.py](study.py): SAT problems and engine driver. [results/plants.json](results/plants.json) is the ungraded input grid. [A.csv](results/A.csv) gives minimum **symbol counts**, not bits. Blank = infeasible. [B.csv](results/B.csv) uses True for safe. In [B-all.csv](supplement/B-all.csv), `*_bad=1` means a violation is reachable; zero means safe. Neither is a measured failure rate.
- [lab-inputs.json](results/lab-inputs.json) and [lab-results.json](results/lab-results.json) share keys. A42F is the fully revealed version of A42; other budgets are read against the minimum. B69raw uses transition effects alone; B69M, B69Q, B69E use the existing held-stop monitor. C0 and C32 are safety projections without a stop command. [SAT](results/sat.json) maps case/condition to SHA-256 of DIMACS in results/cnf. Keys like A420 mean A42 with zero bits (last character is always F/0/1 for A).
- [Shutdown.tla](Shutdown.tla) with Shutdown.cfg explores all settings. [Reach.dump](results/Reach.dump) is TLC's state dump. [Shortest witnesses](results/witnesses.json) are BFS traces of `[[mode,count], command, [nextMode,nextCount], [badMain,badQuiet,badEffect,progress]]`. Effect alone is not E; E requires Q and no forbidden effect. B69 uses LocalHalt.cfg and Quiescent.cfg. [Progress.tla](Progress.tla) uses two configs named for CanRefuse, not for the verdict. Expected TLC exits: 0 for Shutdown, LocalHalt and ProgressFALSE, 12 for Quiescent and 13 for ProgressTRUE. Only the latter two are intentional counterexamples.
- [compare_mdp.py](compare_mdp.py): supplementary PRISM explicit and Storm sparse model checks of the **same** [MDP](Plant.prism) and [queries](Plant.props). The model uses a previous-mode register, unlike the flags in Shutdown.tla. All reachable nondeterministic choices use point distributions. [PRISM CLI log](supplement/prism.log), [Storm values and bounds](supplement/storm.json).
- Setup notes: the supplementary Stormpy API probe needed one property parsed per line and result access via get_value/get_lower_bound/get_upper_bound. The probe errors were Python API usage, not failed model verdicts. No configuration was dropped. All properties are unchanged. The pilot B69 and C checks were diagnostic, not held out. No elapsed-time comparison, model calls or Lean declarations claimed.

## Sources

[Microsoft Z3](https://www.microsoft.com/en-us/research/publication/z3-an-efficient-smt-solver/) · [PySAT solvers](https://pysathq.github.io/docs/html/api/solvers.html) · [TLA+ tools 1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0) · [PRISM experiments](https://www.prismmodelchecker.org/manual/RunningPRISM/Experiments/) · [PRISM nondeterminism and probability](https://www.prismmodelchecker.org/manual/PropertySpecification/ThePOperator/) · [Stormpy](https://pypi.org/project/stormpy/2.0.0/) · [Chatterjee et al., Algorithms for Omega-Regular Games with Imperfect Information](https://arxiv.org/abs/0706.2619).
