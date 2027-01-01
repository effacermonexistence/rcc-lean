# The constant was known. What changes when tests cannot be repeated?

**Updated priority ruling and two non-repetition results**  
Ben Bae · Lua (AI collaborator) · Omar AGI  
[한국어](REPORT.ko.md) · [Lean additions](INDEX.md) · [Rebuild](VERIFY.md) · [Frozen design paper](https://github.com/effacermonexistence/rcc-lean/blob/4412220623395f123de04a8f6a8f8bce23d858f5/research/rcc-observer-design/packages/RCC-Observer-Design/README.md)

This addendum supersedes the **priority interpretation** of the earlier review, not its proofs. It includes the 40 base modules unchanged and adds two modules. Do not count the 307 base statements twice.

## 1. Direct prior art

Ramita Maharjan and Thomas Watson, [Complexity of Fault Tolerant Query Complexity, FSTTCS 2022, §2, Lemma 2 and Observation 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol250-fsttcs2022/LIPIcs.FSTTCS.2022.26/LIPIcs.FSTTCS.2022.26.pdf#page=3), consider Boolean queries that **can be asked again**, with a global fault budget $E$. Write $D$ for clean decision depth. Their upper bound is $D_E\le D(E+1)+E$ and they give equality for AND on $D$ bits. For two bits and $E=b$ this already gives $3b+2$.

**Withdraw the number itself and the basic lower-bound mechanism from novelty consideration.** A marked-erasure overhead of $h$ is elementary when retests are free: re-ask after an erasure, and for a lower bound erase the first $h$ queries. The general repeatable-query upper argument also works for arbitrary symbols, by confirming a symbol sufficiently many times and debiting spent faults. The paper's original model is Boolean; this alphabet observation is a direct extension of its proof, not a quotation.

### Exact lower reduction

Restrict the zero-slack fork to worlds $x,y,z$, with $x$ the central answer and $y,z$ the opposite answer. Since $y$ and $z$ cannot agree at a coordinate, every test pairs $x$ with exactly one of them and separates the other. Relabel the two honest values at each coordinate. The response system is the promise AND problem on $(1,1),(0,1),(1,0)$, with the fourth input absent; assign the answer of $x$ to 1. An out-of-support lie is not needed for the lower bound. The adversary in Observation 3 needs only these three inputs. Permitting unlimited repeats can only help the reader. Hence their lower argument transfers even with a consumable inventory, and prepending erasures gives the bound with $h$. For positive agreement slack, a fork can also have uninformative columns, which cannot help the reader separate this restriction.

### Why the upper bound needs another argument

A repeated-query strategy does not supply distinct physical columns that can reissue its logical questions. An honest full table can be decoded under damage, yet the literal first query may have no copy anywhere. Full distance by itself is not a depth theorem. [The policy invariant](proof/Policy.lean#L126) instead maintains residual separation and ensures that when an opposite pair has exhausted its slack, there is no third live world. A new separating column must exist but need not repeat any earlier question.

For the ring, $a=0$. The coincidence of the bound with repeatable depth two is exact, but equality of numbers is not a simulation proof. For the general same-label agreement limit $a$, even a clean tree of depth $a+2$ made fault tolerant by generic repetition yields $(a+2)(b+1)+b+h$, which exceeds our sufficient bound by $ab$. This **compares upper expressions only**; it does not assert a speedup against the best possible algorithm or establish that the clean depth always equals $a+2$.

## 2. No repeated raw test, for every budget

Let $d=2b+h+1$. Use a ring of $4d$ cells and install the first $2d$ positions. The [minimumWithoutCopies theorem](proof/NoCopies.lean#L48) shows simultaneous minimum hardware and exact read depth, plus a strict distinction of observation partitions. For every ordered pair of distinct installed sites $i,j$ there are opposite waves agreeing at $i$ but not at $j$. Use one pulse per circuit, align the signs at $i$, and note that $2i$ and $2j$ cannot be equal modulo the circumference.

Thus **no other single installed record determines the raw record at a specified site on all legal worlds**, even allowing arbitrary relabeling. This concerns the full orbit family, not a restricted branch of histories. The earlier fork argument uses just the period-four subclass; it cannot justify the same policy on the full class.

## 3. Not even a common coarsening works as the repeated first test in one example

Take $N=12$, sites $0,\ldots,5$, $b=1,h=0$. [Five reads are necessary and sufficient](proof/NoRepeat.lean#L94). Now allow any type of first statistic $U$ on worlds. Suppose three distinct sites can each recover $U$ independently by site-specific deterministic transformations. Even if $U$ is given perfectly and the next site is chosen from $U$, one more **clean full** record cannot always decide the direction. [Formal obstruction](proof/NoRepeat.lean#L70).

*Proof.* Restrict to regular spacing three. There are three phases in each sign. At site $i$, positive phase $a$ has the identical record to negative phase $a+2i\bmod3$. Every triple of installed sites has at least two different residues modulo three. The corresponding matchings connect all six worlds. A common statistic is constant along every edge, so it is constant on that subfamily. Whichever next site it selects has an opposite pair with the same record. The kernel check includes the transfer from actual ring evolution, not just a graph assertion.

This is the deterministic connected-component idea behind [Gács–Körner common information; see the characteristic-graph discussion here](https://arxiv.org/pdf/1206.1282#page=21). The particular obstruction, not the abstract common-function principle, is under consideration.

The literal repetition compiler for one possible lie must be prepared to ask its first logical test three times when the first two observed answers differ. If this were implemented by three fixed, independently sufficient sites, with only a single further clean logical query on the error-free tree, the theorem rules it out. The actual adaptive policy is not required to reconstruct that common first statistic.

**Exclusions.** This is not a lower bound against all simulations of the 2022 proof. It does not rule out transcript-dependent recoding, multi-site logical tests, a new reduction, common statistics available on fewer sites, or choosing different representations after partial information. No publication-priority claim follows.

## 4. What to submit for review

1. The robust direct-selection theorem for a **fixed single-use inventory** with same-answer agreement at most $a$: static distance $2b+h+1$ suffices for depth at most $a+3b+h+2$. Its zero-slack specialization is a problem on partial matchings. [Upper statement](proof/Policy.lean#L126)
2. The simultaneous realization of the sharp bound with minimum installation, nonredundant observation partitions, and arbitrarily large gaps between fixed and adaptive selection across a family. The minimum-installation and large-gap panels are **different constructions**. [Minimum](proof/NoCopies.lean#L48) · [Critical panels](proof/DesignLaw.lean#L14)
3. The explicit example obstructing the fixed common-query repetition explanation. Seek a general criterion in terms of the common refinements and coarsenings of observation partitions.

These are contributions of this package as derivations and formal results. Whether any was first proved here is unresolved. For the older results and underlying references consult the [prior reduction ledger](https://github.com/effacermonexistence/rcc-lean/blob/4412220623395f123de04a8f6a8f8bce23d858f5/research/rcc-observer-design/packages/RCC-Observer-Design/REDUCTIONS.md) **as amended above**. None of this establishes physical or cognitive emergence beyond the specified decision models.
