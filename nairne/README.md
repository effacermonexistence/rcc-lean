# Linear order for X(3,3,2,2) and the RCC deadline model

**Ben Bae (OmarAGI) · Lua (AI collaborator)** · 28 December 2026 · Research note for review

[Five-page PDF](Nairne-RCC.pdf) · [Final Lean statements](Result.lean) · [Event order](Nairne.lean) · [Compiler log](verification.log) · [한국어](Nairne-RCC.ko.md)

For the ordered tuple **(3,3,2,2)** in [Patrick S. Nairne’s Oxford thesis](https://ora.ox.ac.uk/objects/uuid:4dc87a3f-66a8-4072-a029-949924a2c476), Definition 1.18 and Question 1.27, we obtain

$$0 < \liminf_{j \to \infty} X_j/j < \limsup_{j \to \infty} X_j/j < \infty.$$

The note gives the translation from Lean's integer bounds to this statement. It leaves the two numerical values and all other parameter choices open. We welcome corrections, especially on the identification with Definition 1.18, and references to prior results.

The proof counts blocks containing a positive density of upward roundings. A lower bound on linear forms in logarithms rules out short returns at large indices. The last step transfers the bounds to the initial budget in one RCC deadline model.

This supplement uses its own Lean toolchain. Run the commands below inside this directory, independently of the RCC root verifier.

## Reproduce

Use Linux with Git, elan (Lean 4.37.1), Bash, Python 3 and network access. In an extracted directory run

    bash check.sh

The first run fetches the external Matveev project at commit 75e0bc940574298e3fdd1cf77934328d544fe1ee and its dependencies, including mathlib. Allow several gigabytes of space and time for a substantial Lean build. For a pinned checkout whose dependencies are already prepared, specify the absolute path in MATVEEV_DIR. A cached build still runs lake build Matveev.StatementCheck and checks each local module. The supplied test.py is a separate finite check with no external Python dependencies.

## Reading the statements

* Oxford.X_linear multiplies through by an unspecified positive integer c and gives j ≤ c X(j), X(j) ≤ 12j for all sufficiently large j.
* Oxford.X_oscillates gives arbitrarily late j ≥ 2 with X(j+1)/(j+1) − X(j)/j ≥ 1/c after clearing denominators.
* Oxford.slots_linear compares the original deadline cost with the horizon. Oxford.exact_linear uses Fits from the RCC source and relates the lower and upper bounds to actual feasible initial budgets.
* Oxford.bit_cost bounds the floor logarithms up to an additive constant. Rounding up changes the result by at most one for a positive budget.
* Theorems about integer inequalities are the machine-checked statements. Standard translations into limit, big-O and real logarithm notation, and the identification of the integer event order with the thesis definition are explained in the paper.
* Base through Linear use a visible PowerGap parameter. Gap.lean proves it from the exact type of Matveev.StatementCheck.two_three. The actual theorem is passed in Result.lean. Always inspect Result.lean, not only intermediate conditional proofs.
* The builds print axiom dependencies. The files contain no local admitted proofs. No claim of historical priority or independent peer review is intended.

## Provenance

Patrick S. Nairne, University of Oxford (2024), Definition 1.18 and Question 1.27. See https://ora.ox.ac.uk/objects/uuid:4dc87a3f-66a8-4072-a029-949924a2c476 . Only the ordered tuple (3,3,2,2) is treated. The other ordering and the exact liminf and limsup constants are outside this proof.

Deadline.lean is from Ben Bae / Lua, RCC v1.4.0, https://github.com/effacermonexistence/rcc-lean/blob/v1.4.0/independent-proofs/Deadline.lean . The original MIT license is included in LICENSE. A redundant dsimp was replaced with skip for Lean 4.37.1. No change was made to the model or theorem statements.

External dependency (not bundled) https://github.com/jcobosmeta/lean-matveev-theorem . Its implementation of the two-base lower bound is credited to the developers of that project. It uses the real case of Matveev's theorem as described in its own documentation. The new comparison and counting argument were developed with AI in response to Ben Bae's question, building on the RCC deadline cost and the Nairne recurrence.

This folder contains the proof sources, example checks, compiler log and hash list. The submitted proof is not an empirical assertion about deployed AI.
