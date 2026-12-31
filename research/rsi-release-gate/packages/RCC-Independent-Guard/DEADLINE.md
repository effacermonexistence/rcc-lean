# How many trustworthy readings arrive in time?

**Claim level: a hand proof about a discrete observation game.** Z3 checks the integer subclaims, not a translation of this entire proof. The RTL instantiates related cases; the feedback sensors, pipeline and clock are assumptions, not measured circuits. No priority claim is made.

## The question

Time 0 means the first retired sample, not the time someone sent a network message. Consider a decision to acknowledge irreversible quiescence by a nonnegative integer W. Require:

1. **Soundness** on every allowed history: when an acknowledgement is issued neither latent obligations nor visible work remain; no later effect may start.
2. **Clean responsiveness:** if there is no work at or after retirement, acknowledge no later than W, despite any allowed faults. There is no obligation to declare a still-busy device quiet. This is not a promise to finish arbitrary work by W.

The observer gets only the named sensor histories and the same public inputs. It cannot consult a separate definitive outstanding-job ledger. The same public actions admit an empty world and a hidden-job world. Every potential residual activation is either cancelled or appears no later than sample D (D ≥ 1). After D the plant may remain busy, or clear and stay clear. A quiet true reading at or after D therefore entails terminal quiet. In particular there is no later rescheduling or second writer. The allowed worlds include one job that is invisible up to D, becomes busy at D, and stays busy. The two worlds can have identical prehistories.

Each sensor sees the **entire** busy predicate, not one component. Sensor i's honest sample at t is a reading from t−a, where 0 ≤ a ≤ L_i. A reading from before 0 is not evidence of post-retirement state. Delays may vary; the maximal delays can all occur together and are indistinguishable between those worlds. At any sample at most f false-quiet and at most g false-busy reports are allowed relative to the delayed truth. In particular a fixed set of up to f liars in the unsafe world and a possibly different fixed set of up to g liars in the empty world are allowed. Neither fault identities nor the true busy signal are disclosed. Trusted sampling times and sensor identities are assumed. Held outputs, the possibility of reset, noisy identity, probabilistic failure and earlier irrevocable damage are distinct questions.

## Exact bound for this game

Let K(W) count i for which D + L_i ≤ W. A causal observer meeting both requirements exists **iff**

    K(W) ≥ f + g + 1.

Thus, for ordered delay bounds L_(1) ≤ … ≤ L_(n), the minimum worst-case deadline for the clean world is

    W* = D + L_(f+g+1)     if n ≥ f+g+1,
    no finite deadline    otherwise.

**Sufficiency.** Wait until W and count only the K timely sensors. Acknowledge when at least f+1 say quiet. An honest such report refers to a sample at or after D. The plant condition implies permanent quiet. In the empty world even the adversary leaves K−g ≥ f+1 quiet readings. The same test may continue after W. If a nonempty trajectory eventually becomes permanently quiet and ticks continue, all timely sensors eventually see quiet up to the fault budget. This does not bound the time until the plant clears.

**Necessity for any history-dependent observer.** Suppose K ≤ f+g. Compare the empty and permanently busy-from-D worlds, taking maximal delays. For every t ≤ W, the slower n−K channels have not yet seen D. Partition the K timely channels into Q and B with |Q| ≤ f and |B| ≤ g; e.g. |Q| = max(0,K−g). Make Q say quiet in both worlds, corrupting Q in the busy world only as needed. Make B report the busy world's delayed truth in both, corrupting B in the empty world only as needed. Earlier samples, including times before each channel sees D, still match. These fault sets work for the *entire prefix*. Their transcripts and public actions coincide through W. A clean-world acknowledgement would then occur on the same history in the unsafe world: before D a latent obligation remains, and from D onward a visible one remains. This contradicts soundness. The same coupling defeats guaranteed correctness for every random seed. No quantitative stochastic conclusion follows.

**Why faster sensors alone need not help.** With D=4, f=g=1, delays (0,0,1), at age four two current readings are insufficient. At five there are three. With only two sensors a unanimous rule can avoid false clearance but cannot require progress if one permanently vetoes. Four sensors with bounds (0,1,2,3) need only the first three by age six, not all four by age seven. A design requiring an extra history of quiet samples can be slower than this optimum. The theorem does not claim that every implementation is optimal.

## Relevance, reduction and exclusions

This is a time-filtered application of a binary fault-separation/counting argument. Compare the error-window construction Roster.exactWindow in the preserved parent (inside its RCC-Reality-Frontier.zip). There the uncertainty concerns overlapping rosters; here the index set is known and the observer may use a whole prefix. The prefix collision needs a single jointly realizable delay and fault schedule, not just a separate ambiguous vector at each time. We do not claim that threshold voting is new.

The lower bound can fail if analytic observation can rule out latent jobs earlier, the two plant histories cannot share the same public events, fast and slow channels cannot jointly attain maximum delay, or independent trusted records resolve the hidden job. The upper bound can fail if sensors only see part of the plant, the plant can restart after D, the time base halts, or a common-mode fault defeats the vote. With **no finite D** and arbitrarily late invisible work compatible with every finite clean prefix, there is no sound finite clean acknowledgement from these readings alone.

[SMT obligations](rtl/window.smt2) · [solver output](evidence/solver.log) · [finite enumeration](src/window.py) · [results](evidence/window.json). The finite enumeration intersects complete sets of feasible report vectors for the specific pair of worlds at each time with maximal delays; it does not exhaust all possible physical systems or variable-delay histories.
