# Source and execution record

The immutable reference is [rcc-control-0.7 at 681c070](https://github.com/effacermonexistence/rcc-lean/tree/681c070d0464f05ca8993b254dce422f4b0d45a9/research). The downloaded ZIP was checked against the specified 43,553 bytes and SHA-256 `fafdf9672809f4e499a2cff2d3ba472c213624f2c6e8b9b7a08ae0bded13e19e`. All 42 members, including the original manifest itself, matched the Git tree. [41 original hash checks](evidence/original-manifest.log). The [original handoff](RCC-0.7-HANDOFF.md) is copied as evidence, not as build instructions for the extension.

Two other immutable inputs:

- [Action-dependent control](https://github.com/effacermonexistence/rcc-lean/tree/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1/research/action-dependent-control), original archive SHA-256 `3fd8b464f8296988a8f4a36ba6020daef2669af85d29c99fd3155c0d4771cedb`. Its dependency closure ending at Universal supplies 60 unedited Lean modules. It is not imported as a 477-theorem black box.
- [Audited Lab](https://github.com/effacermonexistence/rcc-lean/tree/0a03f0c3df8f9941e54170b0c5c7c3d52c7b1fd8/lab/theory) supplies Gap and Info. See [the mapping](inherited/inputs.json).

The [prior archive catalog](https://github.com/effacermonexistence/rcc-lean/tree/df4c0da5035649acfb2648811b7a47f00e516343/research/review-handoff) and the preexisting unpublished local reviews informed the comparison. Only public source dependencies are reproduced. Research-level differences are discussed without republishing private working copies or product code.

The new analyzer was written separately. Original verification scripts were read before replay; their generated outputs were placed in disposable copies. Tested with CPython 3.12.16 and a [digest-verified Lean distribution](evidence/compiler.log). [Frozen executable list](FROZEN.sha256) describes the final tested software version, not a blinded experimental preregistration. Public benchmark uplift, causal hardware measurements and performance comparisons are outside scope.

Development corrections before the clean replay: the independent reader normalized the original observation tuple as (head, tail); a synthetic fixture initially lacked an explicit start; the wrapper originally asked for AllAudit.log instead of AuditAll.log in its last comparison. These were harness errors, not theorem failures. There were also Lean elaboration and warning corrections during development. No archived source model or official test was replaced. The final fresh replay passed all required comparisons. The original script's five controls reject mismatched proof terms; the extension accepts fourteen true witnesses and rejects those same terms at negated types.

Authors: Ben Bae · Lua (AI collaborator) · Omar AGI. Original material retains its original notices. See the repository's reuse terms for separately identified material.
