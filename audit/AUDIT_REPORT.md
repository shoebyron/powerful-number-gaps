# Verification scope for version 1.1.0

End-to-end replay passed on 15 December 2026. The recorded Lean runs used Windows x86-64. The release packaging checks are separate from these runs.

## Checked locally

The eight core modules were rebuilt without their existing compiled outputs, using the pinned dependency libraries. Each module and the final Check.lean invocation returned zero. This exercise tested the local sources with cached dependencies. The nine Git dependency revisions appear in the [manifest](../lean/lake-manifest.json).

| Paper | Code | Remaining premise |
| --- | --- | --- |
| Lemma 2.1, primitive marks and prime support | [Marks](../lean/PowerGap/Marks.lean) | None for the construction. See `tuple_statement` for the integer estimate |
| Lemma 2.2 | [Refined](../lean/PowerGap/Refined.lean) | None |
| Theorem 1.1, lower bounds | [SharpBridge](../lean/SharpBridge.lean), [Bounds](../lean/PowerGap/Bounds.lean), [Interface](../lean/PowerGap/Interface.lean) | None after [LineReplay](../lean/LineReplay.lean) |
| Proposition 3.1 and exclusion of larger exponents | [Optimal](../lean/PowerGap/Optimal.lean) | None |
| Corollary 3.2 | [PowerGap](../lean/PowerGap.lean) and SharpBridge | None after [LineReplay](../lean/LineReplay.lean) |
| Theorem 4.1 and Sections 4–5 comparisons | [Paper](../paper/PowerGap.pdf) | No Lean proof supplied |

The proof of the strict gap includes the index at which the local prime-factor convention counts zero. The comparison with Formal Conjectures is by statement inspection. This project imports no incomplete catalog declarations.

## Why the bridge matters

A proof of an implication may have only standard Lean axioms and still take a mathematical premise. SharpBridge imports the upstream definition and uses it as such a premise. The [verification record](../lean/VERIFICATION.md) lists the observed axiom reports and commands.

[LineReplay.lean](../lean/LineReplay.lean) supplies the upstream proof to the bridge. End-to-end replay passed on 15 December 2026. [Declaration and axiom reports](../lean/RESULTS.md). The separate [Replay.lean](../lean/Replay.lean) projects a geometric height statement and cannot substitute for this test.

## Release checks

Except for LineReplay.lean, the Lean files, manifest, toolchain, Lake configuration and Windows dependency fetcher retain their original bytes. The paper was compiled separately with pdfLaTeX. SHA256SUMS records each distributed file except itself. A checksum verifies file identity only. The paper and release packaging were prepared without a second Lean installation.
