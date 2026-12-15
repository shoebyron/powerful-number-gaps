# Verification record

**End-to-end replay passed on 15 December 2026.** The final application imports P.M13580 and uses w439130.w705092.v178587 directly. Its four-point estimate, height input, refined bound, LCM bound, diameter and strict polynomial gap have no outstanding mathematical premises. See [the declaration and axiom reports](RESULTS.md) and the explicit [Lean statements](LineReplay.lean).

## Local checks

Tested on Windows x86-64 with Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), Lake 5.0.0-src+5045d00, one or two Lean threads and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The pinned lake-manifest.json has SHA-256 3a85cbfe5f33b1764fede9c70ec50fd059ac70347ab35b73bdc76ccf4629d5db. All nine package revisions matched the manifest. The build used the provisioned Mathlib cache.

| Command in the repository | Exit | Scope |
| --- | --- | --- |
| `lake build PowerGap` | 0 | Core and all local submodules |
| `lake env lean Check.lean` | 0 | Core statements and axioms |
| `lake build P.M02339` | 0 | Upstream integer estimate definitions |
| `lake build SharpBridge` | 0 | Imported proposition, application and axiom reports |
| `lake build P.M13580` | 0 | Upstream tuple theorem, 13,799 Lake jobs including cached jobs |
| `lake env lean LineReplay.lean` | 0 | Application of the compiled proof and linked axiom reports |

The following are the results of `#print axioms`, with the common prefix `PowerGap.` omitted. Logical premises remain visible in the theorem types.

| Declarations | Axioms |
| --- | --- |
| local_budget | propext, Quot.sound |
| radical_budget, refined_budget, weight_dvd, marks, log_of_marks | propext, Classical.choice, Quot.sound |
| pell_examples, no_larger_exponent | propext, Classical.choice, Quot.sound |
| height_of_four_points, log_lcm, refined_bound, lcm_bound, diameter, polynomial_gap | propext, Classical.choice, Quot.sound |
| extract_heights, four_points, from_lines | propext, Classical.choice, Quot.sound |
| refined_from_lines, lcm_from_lines, diameter_from_lines, polynomial_gap_from_lines | propext, Classical.choice, Quot.sound |
| w439130.w705092.v178587 | propext, Classical.choice, Quot.sound |
| tuple_statement, combined_statement, unfolded_catalog | propext, Classical.choice, Quot.sound |
| linked_four_points, linked_height, linked_refined, linked_lcm, linked_diameter, linked_polynomial_gap | propext, Classical.choice, Quot.sound |

The primitive-tuple construction, divisibilities and Pell obstruction are unconditional. The logarithmic transfer takes an integer inequality explicitly. The conditional bridge checks

```lean
PowerGap.four_points (h : w439130.w705092.v531393) : PowerGap.FourPointEstimate
```

It selects `(h s 4 hs).2.2.1` directly. The application first takes a logarithm of the multiplicative constant. The generic conversion in Interface.lean then chooses an integer precision and makes the additive constant nonnegative. The four results ending in `_from_lines` require only this same external proposition before their ordinary numerical parameters. Their types are inferred from the core conclusions with `type_of%`.

The original geometric route is independent. `extract_heights` checks the projection from `SharpMordellConjecture.Statement` to `HeightAckermannBounds`. This edition uses the integer estimate directly. It does not supply a Lean derivation of the four-point estimate from the geometric projection. The integer estimate is an internal result used upstream, **not a projection of Statement**. In P.M08516, w670620 applies w721169 to v178587 and two other inputs. The proof of the geometric line clause uses the polynomial component via P.M03589.w602500. That module also contains w659473 in the reverse direction with auxiliary geometric packages and a finiteness hypothesis. Neither geometric translation is needed in the local application.

### Catalog comparison

The definition of [Nat.Full](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Data/Nat/Full.lean) at 2 unfolds to the local predicate. [Erdos364.erdos_364.variants.strong](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/364.lean) binds a single positive real exponent before every natural index. In both statements the two nth terms are cast to reals before subtraction. The local proof rewrites to natural subtraction using monotonicity. The sequence is infinite since it contains every square. Zero belongs to it and is handled separately. Lean additionally checked `unfolded_catalog` using the expanded predicate and explicit real subtraction. The comparison to the external file is by source inspection. No catalog file or unfinished declaration is imported.

## External sources

Stage a fresh copy of Arithmetic/project-02 under Vendor/ using the [MIT archives and SHA-256 list](https://math.mit.edu/~drew/alpoge-anon-claude/source/tarballs.sha256). On Windows use `Fetch.cmd` in a fresh tree. Existing extracted trees may skip download and extraction. Elsewhere verify the three archives listed in Fetch.cmd and extract only Arithmetic/project-02/ with two path components stripped. The resulting path must include `Vendor/src/P/M02339.lean`. Keep Vendor and .lake out of version control.

The three local archive digests matched the published list. All 11,459 project 02 Lean sources matched the archived bytes by SHA-256. The 4,876 compiled upstream modules for the short route and the separately compiled Sharp Mordell statement contained no occurrences of the words sorry, admit, axiom or native_decide. The decisive dependency check is the linked axiom report. Key SHA-256 values for the local files are

| Source | SHA-256 |
| --- | --- |
| P/M02339.lean | 009d00fff11633e26db52d5bea73c49ccf6321c5ff1e8fa4a4a81e27673c7055 |
| P/M84763.lean | f31687f93ceeaefbe7c6cf39a2a0292cc3de3e0da635e328ee7d8e86c97869fb |
| P/M13580.lean | 2e778651b91e7d4cb15f05fa753fed3de83fba64ec56fbeb1c0b2ce7faea590c |

[MIT's project 02 report](https://math.mit.edu/~drew/alpoge-anon-claude/project-02/index.html#SharpMordellConjectureProved) records statement comparisons and Lean default and paranoid kernel passes for w256726.w765667. Some auxiliary checkers reached limits, including a nanoda stack overflow. MIT's advertised target is SharpMordellConjecture.Statement. It does not separately certify our interpretation of the internal integer clause or our application.

## Reproduction and trust

The command sequence in [README.md](../README.md#reproduce) should exit successfully and give the results above. The six `linked_` declarations discharge the analytic input and give the bounds. `combined_statement` proves both sides of the displayed inequality in Theorem 1.1 with a single constant. `tuple_statement` checks the integer clause for every dimension up to the precision parameter. The standalone `LineReplay.lean` file must be checked explicitly. Plain `lake build` covers the core only. The full `Replay` target would check a separate geometric projection through the 7,575-module solution. It was not run and is unnecessary for these conclusions.

The incremental build ran on a four-processor Windows VM with 12 GiB RAM and about 51 GiB free disk at the start. One parallel Lean worker encountered a memory allocation failure compiling P.M28769. Repeating `lake build P.M13580` with `LEAN_NUM_THREADS=1` retained completed artifacts and succeeded, including that module. Allow substantial disk space and hours of build time. If memory is limited, set `$env:LEAN_NUM_THREADS='1'` in PowerShell or `export LEAN_NUM_THREADS=1` in a POSIX shell before running Lake. Keep the build directory between attempts.

A second build started with an empty local output tree. We copied the local Lean sources, set the Lean search path to the new tree followed by the pinned package libraries and rebuilt Local, Arithmetic, Bounds, Interface, Marks, Refined, Optimal, PowerGap and Check in dependency order with `lean -o`. We then added the compiled external library directory last and rebuilt SharpBridge and LineReplay. The dependency listings from `lean --deps` confirmed imports of the freshly rebuilt PowerGap and SharpBridge. The isolated build exited 0 and the core and linked reports agreed with the Lake runs. This tests the local source reconstruction while sharing package and upstream outputs. A fresh installation and full rebuild of all third-party artifacts on a separate machine remain untested.

The trust base includes the Lean toolchain and kernel, standard logic and the integrity of the pinned libraries and compiled dependencies. Axiom inspection finds no placeholder or additional mathematical axiom. It does not independently recheck every cached library with a second kernel, prove that definitions express the intended mathematics, or establish priority. The in-repository statement checks and paper address the interpretation separately.

## Attribution and licensing

Lean and Mathlib include Apache-2.0 licenses. The pinned aesop, batteries, importGraph, LeanSearchClient, plausible, proofwidgets and Qq packages include Apache-2.0 licenses. Cli includes an MIT license. Consult the distributions for third-party notices. The Formal Conjectures references carry Apache-2.0 notices. Project 02 is attributed to Alpöge–Anonymous–Claude. The staged project and its three source archive parts did not supply a project-level redistribution license that we could identify. MIT hosts the verification record. Hosting alone supplies no licensing conclusion. The source repository excludes the vendor tree and dependency caches. See [sources and credits](../audit/UPSTREAM.md).