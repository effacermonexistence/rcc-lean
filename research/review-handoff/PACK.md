# RCC · offline reading order

Ben Bae · Lua (AI collaborator) · Omar AGI

Start with the **20261230 Action-Dependent Control** archive. Open its README.md for the model, REPORT.ko.md for the Korean account, INDEX.md for the 79 added named theorems and lemmas, and verification/SUMMARY.json for the local 65-module check. The 477 count is 398 inherited + 79 added; it is not the sum of all studies. Some snapshots retain historical draft status. They are review materials, not new numbered releases.

For the separate comparisons read **Control-Lab-vs-Z3-Glucose**, **Matched-Control**, then **Condition-Discovery-Public**. Look for the abstention at the search cap, the difference between changing a property and changing a tool, and both noisy and masked observations. No direct head-to-head comparison of the latest universal transfer test against general-purpose tools is included.

One starting path is **Observer → Quiescence → Revelation → Action-Dependent Control**. **Quiescence-Cover** studies multiple live lanes under different assumptions. The included ZIPs are independent artifacts: extract them in separate folders. The combined source inventory is not one build. Use each study's stated tool versions. Do not run unreviewed software automatically.

**Source boundary.** This pack contains 22 ZIPs (21 originals, 1 public derivative). Product-private decision logic and raw tables are excluded. The field-level study is aggregate-only. Earlier branch and release links are listed in catalog.json. The 18-ZIP inter-session transport archive was not itself included. Experimental observations are not certified deployment behavior.

Check the outer archive against the SHA-256 provided separately. Extract the outer layer into an empty directory, then from there run:

    python3 -B verify_collection.py /path/to/RCC-Review-Pack.zip

The integrity checker reads the pack without invoking any of the contained studies. Rebuild the selected Lean project separately. A pass here is not a compiler pass.
