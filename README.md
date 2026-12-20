# Steklov products distinguish polygons from smooth planar domains

**Preprint:** [PAPER.pdf](PAPER.pdf) ([PAPER.tex](PAPER.tex)) · **DOI:** [10.5281/zenodo.25440412](https://doi.org/10.5281/zenodo.25440412) · **Web:** [aliuyar.dev](https://aliuyar.dev/math/steklov-polygons-vs-smooth-domains/)

[Theorem 1](PAPER.pdf) proves
[Dryden et al., Conjecture 6.18](https://doi.org/10.1007/s12220-026-02597-5)
for every number of genuine vertices \(q\ge3\). Lean proves the separation
from the two domain hypotheses in the weak Steklov problem. For a statement
check, start with [Audit.lean](Audit.lean) and Appendix D of the paper.

## The spectral test

Use the whole boundary with Euclidean arclength. List the positive eigenvalues
in nondecreasing order with repetitions, starting at index 1. For perimeter
\(L\), set

\[
R_n=\frac{1}{(n!)^2}\prod_{j=1}^{2n}\frac{L\sigma_j}{2\pi}.
\]

On a bounded simply connected smooth planar domain, \(R_n\to1\). On a bounded
convex polygon, \(R_n\le 1-\varepsilon\) infinitely often for some fixed
\(\varepsilon>0\) depending on the polygon. Here \(n\) is a Fourier cutoff,
independent of \(q\). Weyl's law recovers \(L\) from the unscaled spectrum.

The determinant in §4 bounds the Dirichlet energy pairing of a low mode
combination and a high frequency remainder by \(\sqrt{1-R_n^2}\) times their
energy norms. If the product tended to one, moving the Fourier cutoff from
one argument to the other would have vanishing cost, uniformly on bounded
energy balls. In §5 two rational functions with poles approaching one vertex
give a strictly positive rescaled increment in the low frequency regime.
Summing over a band contradicts uniform decay. Only one angle in
\((0,\pi)\) is needed, with no conditions on the side lengths.

Dryden et al., Theorem 6.1, cover triangles and quadrilaterals.
[Badalov's preprint](https://doi.org/10.6084/m9.figshare.35204509) claims the
pentagon case. This proof uses neither result. The product includes even the
lowest positive eigenvalues, so the question about characteristic polynomials
alone remains separate.

## What Lean proves

`Audit.Statement` spells out the geometry and both integrals using mathlib
alone. At some positive parameter, each domain admits exactly one finite
multiplicity and the two numbers differ. `Audit.dryden` derives that statement
from [`Steklov.Plane.dryden_6_18_h1`](Steklov.lean) and the two characterizations
of distributional gradients. The library does not import the audit.

The [domain predicates](Steklov/Plane.lean) use the nonempty interior of a
finite convex hull with exactly \(q\) extreme points, and a bounded open
simply connected set locally defined by smooth regular sublevel sets.
The measures are area on the domain and one-dimensional Hausdorff measure
on its entire frontier. No parametrization, trace, spectral sequence, Weyl
law, determinant formula or corner identity is an input to either domain theorem.

* [Distribution](Steklov/Distribution.lean) identifies the area completion
  `H1` with the graph of the distributional gradient and proves uniqueness of
  that gradient. [Sobolev](Steklov/Sobolev.lean) constructs the unique continuous
  trace extending smooth restriction and identifies the all-tests eigenspaces
  with those in the gradient/trace completion, at **every** real parameter.
  `dryden_6_18_h1` gives a positive parameter where both spaces have finite
  dimension and the dimensions differ. `dryden_6_18` gives the same conclusion
  in the gradient/trace completion.
* [Seams](Steklov/Seams.lean) and [Crossing](Steklov/Crossing.lean) prove the
  two boundary collar constructions. [Length](Steklov/Length.lean),
  [Stokes](Steklov/Stokes.lean) and [Mollify](Steklov/Mollify.lean) supply
  arclength, the boundary identity and rotation of harmonic gradients.
  [Compact](Steklov/Compact.lean), [Eigenbasis](Steklov/Eigenbasis.lean) and
  [Multiplicity](Steklov/Multiplicity.lean) pass to ordered eigenvalues.
* [Trace](Steklov/Trace.lean) proves the determinant estimate `low_high`.
  [Band](Steklov/Band.lean), [Moments](Steklov/Moments.lean) and
  [Rational](Steklov/Rational.lean) implement the two-pole test. In particular,
  the frequency and pole distance can vary together in the moment limits.
* The two `spectral_law` theorems in [Laws](Steklov/Laws.lean) produce
  nondecreasing divergent lists with simple zero and the correct multiplicity
  at every real number. They give the Weyl limits and the two product laws.
  Lean follows Appendix A, deriving the [Weyl law](Steklov/Weyl.lean) and
  [smooth product](Steklov/Product.lean) directly. It also proves order-four
  pairing and zero derivative at zero of the [relative zeta series](Steklov/Smooth.lean).
  The absolute determinant theorem and all-orders asymptotics cited in §2
  are unnecessary for this route.

Appendices B and C give a **separate, partly formalized** Poisson-kernel
argument. `Steklov.different_spectra` is conditional. [Green](Steklov/Green.lean)
derives the kernel from a transported Green identity, and [Sector](Steklov/Sector.lean)
checks the rescaled limit, including the zero offset. The conformal map and
transport of Green's formula in this alternative are justified on paper only.
Neither is used by `dryden_6_18` or `dryden_6_18_h1`.

## Reproduce the checks

Run from this directory with Elan and Git. `lean-toolchain` and
`lake-manifest.json` pin Lean 4.37.0 and mathlib. The first `leanchecker`
command replays all 75 local modules, including the audit. The slower
`--fresh` replay checks the library with all its imports starting from an
empty kernel environment. Run the checks sequentially.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get Steklov
lake build
lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
lake env leanchecker -v Steklov Audit
lake env leanchecker --fresh -v Steklov
```

The independent Nanoda kernel also accepted the export of `Audit.dryden`,
both product laws and gradient uniqueness with their transitive dependencies.
To reproduce this check with the Linux toolchain, run the following in Bash
after the build above. The checker reads the export, not the Lean source.

```bash
set -eo pipefail
cat > .lake/build/nanoda.json <<'JSON'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "num_threads": 1,
  "nat_extension": true,
  "string_extension": true
}
JSON
lake env leanexport Audit -- Audit.dryden \
  Steklov.Plane.Polygon.spectral_law Steklov.Plane.Smooth.spectral_law \
  Steklov.Plane.HasWeakGradient.unique | gzip -3 > .lake/build/dryden.ndjson.gz
gzip -dc .lake/build/dryden.ndjson.gz | \
  "$(lean --print-prefix)/bin/nanoda_bin" .lake/build/nanoda.json
```

Inspect the statements as well as the axiom lists. This makes the quantifiers,
the two measures, all test functions and the multiplicity convention visible.

```sh
lake env lean --stdin <<'LEAN'
import Steklov
open Steklov Steklov.Plane
#print Conjecture
#print Polygon
#print Smooth
#print Different
#print area
#print edge
#print tests
#print pairs
#print weak
#print eigenspace
#print functions
#print H1
#print HasWeakGradient
#check Polygon.mem_H1_iff
#check Smooth.mem_H1_iff
#check HasWeakGradient.unique
#print IsTrace
#print H1weak
#check H1Bounds.trace
#check dryden_6_18
#check dryden_6_18_h1
#print IsSpectrum
#print perimeter
#print Weyl
#print normalized
#print ratio
#print Paired
#print zetaGap
#print relativeZeta
#check Polygon.spectral_law
#check Smooth.spectral_law
#print axioms dryden_6_18
#print axioms dryden_6_18_h1
#print axioms Polygon.mem_H1_iff
#print axioms Smooth.mem_H1_iff
#print axioms HasWeakGradient.unique
#print axioms H1Bounds.trace
#print axioms Polygon.h1_bounds
#print axioms Smooth.h1_bounds
#print axioms Polygon.spectral_law
#print axioms Smooth.spectral_law
#print axioms Green.corner
#print axioms different_spectra
LEAN
```

Each audit should list only `propext`, `Classical.choice` and `Quot.sound`.

For the manuscript, run `pdflatex -halt-on-error PAPER.tex` three times in
this directory with a standard TeX Live installation. The bibliography is inline.
