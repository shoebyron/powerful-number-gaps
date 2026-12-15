# Radicals and optimal LCM bounds for gaps between powerful integers

**[Excession](https://exsn.org) · December 2026**

[Paper (PDF)](paper/PowerGap.pdf) · [LaTeX source](paper/PowerGap.tex) · [Lean project](lean/) · [Verification record](lean/VERIFICATION.md)

A positive integer is powerful if every prime dividing it occurs at least twice. Given three such integers $x<y<z$, how small can the least common multiple of their differences be?

## Main result

Write $D=(y-x)(z-y)(z-x)$ and $Q=\operatorname{lcm}(y-x,z-y,z-x)$. Using the integer tuple estimate in [Alpöge–Anonymous–Claude, project 02](https://math.mit.edu/~drew/alpoge-anon-claude/project-02/index.html), we obtain, for every $\varepsilon>0$,

$$
(yz/x)^{1-\varepsilon}\ll_{\varepsilon}
\gcd(x,y,z)\operatorname{rad}(D)^2\le Q^2.
$$

In particular,

$$
Q\gg_{\varepsilon} x^{1/2-\varepsilon},
\qquad z-x\gg_{\varepsilon}x^{1/6-\varepsilon}.
$$

The constants are uniform over all gap ratios. [Van Doorn’s construction](https://arxiv.org/abs/2605.06697) gives arbitrarily large examples with $Q=4\sqrt{x}+2$. Thus the supremum of uniform LCM exponents is $1/2$. Whether the endpoint holds without the epsilon loss remains open here.

The paper also treats arbitrary fixed tuple lengths. Its polynomial two-step gap consequence concerns a [variant of Erdős problem 364](https://www.erdosproblems.com/364). It leaves open whether three consecutive positive integers can all be powerful.

## What Lean checks

| Result | Verification in this edition |
| --- | --- |
| Prime valuations, primitive tuple, radical divisibilities | Checked independently of the external estimate |
| Pell construction and exclusion of every larger LCM exponent | Checked independently of the external estimate |
| Triple bounds and strict polynomial gap | [Checked end-to-end](lean/RESULTS.md) via `v178587 : v531393` |
| Link to upstream proof `v178587` | End-to-end replay passed on 15 December 2026. |
| Longer tuples and literature comparisons | Paper arguments |

The [audit report](audit/AUDIT_REPORT.md) explains the scope. No claim of priority or complete formal certification is made.

## Reproduce

With Lean 4.34.1 available through the pinned toolchain, run from the repository root in a shell with network access to the pinned dependencies.

```sh
cd lean
lake exe cache get
lake build PowerGap
lake env lean Check.lean
```

`lake exe cache get` retrieves the Mathlib cache for a fresh environment. The core requires no project 02 sources. To check the complete proof, stage the sources under `lean/Vendor/` as described in [VERIFICATION.md](lean/VERIFICATION.md), then run from `lean/`

```sh
lake build SharpBridge
lake build P.M13580
lake env lean LineReplay.lean
```

Expect exit code 0 and only the standard axioms listed in [RESULTS.md](lean/RESULTS.md). For limited-memory machines use one Lean thread. See [verification details](lean/VERIFICATION.md) for the tested environment, integrity checks, licenses and reproduction limits.

The external project and build caches are excluded.

To typeset the paper, run `pdflatex PowerGap.tex` three times inside `paper/`. To check the distributed files on Linux, run `sha256sum -c SHA256SUMS` from the root before rebuilding.

## Attribution

See [sources and credits](audit/UPSTREAM.md), [release notes](audit/CHANGES.txt) and [citation metadata](CITATION.cff). AI systems assisted with the mathematics, formalization, review and preparation of the paper. Original material is distributed under the [MIT License](LICENSE). Third-party work retains its own terms.
