# Independent falsification request

Ben Bae · Lua (AI collaborator) · Omar AGI

Check the external hash. Start in a fresh extraction. Use Lean 4.19.0 and CPython 3.12; run `python3 -B verify.py --prior`. No external keys or model experiments. Preserve originals and do not publish on the basis of this note.

Pins: Autonomy 609579a469f4c1cd04c240cc445c500731dc0c8b, parent feeb43bb65f8f343946810109c9017ddaf0369e0; sibling Five-Rate Frontier snapshot 86bd16778b6c789fbebc3248dd279f1bc24f004e. All three supplied artifact hashes are in build.py. The previous 744 and supplied 43 share eight theorem declarations; 108 additions bring the integrated count to 887.

Priority attacks:

1. [Unroll.original](proof/Unroll.lean): does a whole infinite pending chain lift from a single admissible seed, without making independent copies of the initial actual and reference states? Does the deployment see the history proof index?
2. [HistoryLaw.deployIff](proof/Identification.lean): vary actual initialization across reference worlds, remove input-enabledness, or change what the legitimate inputs include. Identify exactly when different protected profiles can coexist. Do not confuse fitting one after-the-fact reference with protection across a prior family.
3. [Rights.synthesize](proof/Rights.lean), [Changing.secure/stale](proof/Changing.lean): can the veto rule preserve mandatory physical effects when the version tag or the source of evidence changes? Does any supposed proof assume the aggregator or a single policy already obeys the desired rule?
4. [Assurance.boundary/earlyBoundary](proof/WidthRate.lean): examine the distinction between varying n with b=n−1 and fixing b. Try to beat the k+1 cap under unchanged premises. Test a different family with overlapping critical sets.
5. [BoundedPoll.contrast](proof/QueryBound.lean): use the same b. Exact selection needs 2b+1 replies in the binary example; the special residual implementation task with k=b needs b+1 preliminary replies. Check which costs these counts exclude.
6. [ReplyDual.policies](proof/Dual.lean): audit the order of the quantifiers. The same mirrored tree must leave a survivor in every impossible pool on every transcript. Can the simultaneous form be reduced to a standard single survivor problem without lifting the sensor menu? Check [prior art](PRIOR.md) before evaluating novelty.
7. [TimeScope.experiment](proof/TimeScope.lean): the uncertainty set is the post-observation image. Action-driven mutation of the latent target may invalidate fixed-world decoding even for a truthful observation.

Return the narrowest counterexample, exact equivalence, strictly weaker assumption or unresolved question. Distinguish a checked theorem from its use as a model of human self-determination.
