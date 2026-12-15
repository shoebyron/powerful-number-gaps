# Verification record

## Local checks

Tested on Windows x86-64 with Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), Lake 5.0.0-src+5045d00, two Lean threads and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. The pinned lake-manifest.json has SHA-256 3a85cbfe5f33b1764fede9c70ec50fd059ac70347ab35b73bdc76ccf4629d5db. Checks used the existing dependency cache. The eight core modules and Check.lean were also rebuilt in isolation against the pinned dependency libraries. A network-fresh dependency rebuild remains untested. See [audit scope](../audit/AUDIT_REPORT.md).

| Command in the repository | Exit | Scope |
| --- | --- | --- |
| `lake build PowerGap` | 0 | Core and all local submodules |
| `lake env lean Check.lean` | 0 | Core statements and axioms |
| `lake build P.M02339` | 0 | Upstream integer estimate definitions |
| `lake build SharpBridge` | 0 | Imported proposition, application and axiom reports |

The following are the results of `#print axioms`, with the common prefix `PowerGap.` omitted. Logical premises remain visible in the theorem types.

| Declarations | Axioms |
| --- | --- |
| local_budget | propext, Quot.sound |
| radical_budget, refined_budget, weight_dvd, marks, log_of_marks | propext, Classical.choice, Quot.sound |
| pell_examples, no_larger_exponent | propext, Classical.choice, Quot.sound |
| height_of_four_points, refined_bound, lcm_bound, diameter, polynomial_gap | propext, Classical.choice, Quot.sound |
| extract_heights, four_points, from_lines | propext, Classical.choice, Quot.sound |
| refined_from_lines, lcm_from_lines, diameter_from_lines, polynomial_gap_from_lines | propext, Classical.choice, Quot.sound |

The primitive-tuple construction, divisibilities and Pell obstruction are unconditional. The logarithmic transfer takes an integer inequality explicitly. The final bridge checks

```lean
PowerGap.four_points (h : w439130.w705092.v531393) : PowerGap.FourPointEstimate
```

It selects `(h s 4 hs).2.2.1` directly. The application first takes a logarithm of the multiplicative constant. The generic conversion in Interface.lean then chooses an integer precision and makes the additive constant nonnegative. The four results ending in `_from_lines` require only this same external proposition before their ordinary numerical parameters. Their types are inferred from the core conclusions with `type_of%`.

The original geometric route is independent. `extract_heights` checks the projection from `SharpMordellConjecture.Statement` to `HeightAckermannBounds`. This edition uses the integer estimate directly. It does not supply a Lean derivation of the four-point estimate from the geometric projection. The integer estimate is an internal result used upstream, **not a projection of Statement**. In P.M08516, w670620 applies w721169 to v178587 and two other inputs. The proof of the geometric line clause uses the polynomial component via P.M03589.w602500. That module also contains w659473 in the reverse direction with auxiliary geometric packages and a finiteness hypothesis. Neither geometric translation is needed in the local application.

### Catalog comparison

The definition of [Nat.Full](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Data/Nat/Full.lean) at 2 unfolds to the local predicate. [Erdos364.erdos_364.variants.strong](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/364.lean) binds a single positive real exponent before every natural index. In both statements the two nth terms are cast to reals before subtraction. The local proof rewrites to natural subtraction using monotonicity. The sequence is infinite since it contains every square. Zero belongs to it and is handled separately. This is a source comparison, without importing the catalog or using its unfinished declarations.

## External sources

Stage a fresh copy of Arithmetic/project-02 under Vendor/ using the [MIT archives and SHA-256 list](https://math.mit.edu/~drew/alpoge-anon-claude/source/tarballs.sha256). On Windows use `Fetch.cmd` in a fresh tree. Existing extracted trees may skip download and extraction. Elsewhere verify the three archives listed in Fetch.cmd and extract only Arithmetic/project-02/ with two path components stripped. The resulting path must include `Vendor/src/P/M02339.lean`. Keep Vendor and .lake out of version control.

The three local archive digests matched the published list. The text of M02339, M08516, M13580, M84763, M94074, SharpMordellConjecture and SharpMordellConjectureProved matched the archived files line by line. Key SHA-256 values for the local files are

| Source | SHA-256 |
| --- | --- |
| P/M02339.lean | 009d00fff11633e26db52d5bea73c49ccf6321c5ff1e8fa4a4a81e27673c7055 |
| P/M84763.lean | f31687f93ceeaefbe7c6cf39a2a0292cc3de3e0da635e328ee7d8e86c97869fb |
| P/M13580.lean | 2e778651b91e7d4cb15f05fa753fed3de83fba64ec56fbeb1c0b2ce7faea590c |

[MIT's project 02 report](https://math.mit.edu/~drew/alpoge-anon-claude/project-02/index.html#SharpMordellConjectureProved) records statement comparisons and Lean default and paranoid kernel passes for w256726.w765667. Some auxiliary checkers reached limits, including a nanoda stack overflow. MIT's advertised target is SharpMordellConjecture.Statement. It does not separately certify our interpretation of the internal integer clause or our application.

## Pending replay

The P.M13580 build was in progress at the verification cutoff. The separate full geometric replay was unrun. No exit codes or axiom reports for the linked declarations are available. After building SharpBridge, the shorter end-to-end check is

```sh
lake build P.M13580
lake env lean LineReplay.lean
```

This should check v178587 followed by linked_four_points, linked_refined, linked_lcm, linked_diameter and linked_polynomial_gap. Separately, `lake build Replay` imports the external Sharp Mordell solution and checks its projection to checked_heights. It does not perform the integer application. A static import count including public imports and import-all edges gives about 4,876 vendor modules for P.M13580 and 7,575 for the full solution. The full solution has over a million source lines. Plan a separate long build with disk and memory monitoring. Check each printed axiom list and reject any unexpected dependencies before claiming local end-to-end verification.