# Steklov Products Distinguish Polygons from Smooth Planar Domains (Lean 4)

**Version 2.0.0** — [Theorem 1](PAPER.pdf) proves [Dryden et al., Conjecture 6.18](https://doi.org/10.1007/s12220-026-02597-5) for every number of genuine vertices $q \ge 3$: no bounded convex planar polygon is Steklov isospectral to any bounded simply connected smoothly bounded planar domain. Lean 4.37.0 (**86 files, 12,400 lines**) proves the spectral separation directly from the domain hypotheses for **both** the published Dirichlet-to-Neumann operator $D : H^{1/2} \to H^{-1/2}$ and the distributional $H^1$ integral problem, together with full multiplicity correspondence at every real parameter.

- **Preprint (PDF, v2.0.0):** [PAPER.pdf](PAPER.pdf) · [doi:10.5281/zenodo.25442123](https://doi.org/10.5281/zenodo.25442123) (supersedes [v1.0.0](https://github.com/aliuyar1234/steklov-polygons-vs-smooth-domains-lean4/releases/tag/v1.0.0) / [doi:10.5281/zenodo.25440412](https://doi.org/10.5281/zenodo.25440412))
- **Archive Page:** [aliuyar.dev/math/steklov-polygons-vs-smooth-domains/](https://aliuyar.dev/math/steklov-polygons-vs-smooth-domains/)
- **Author:** Ali Uyar ([ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446))

For a standalone statement check using only Mathlib concepts, start with [Audit.lean](Audit.lean) and Appendix D of [PAPER.pdf](PAPER.pdf).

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
[Badalov's preprint](https://doi.org/10.6084/m9.figshare.35204509) and
[He's abstract](https://api.datacite.org/dois/10.5281/zenodo.24665919) claim
the pentagon case. Only DataCite metadata was available for the latter on
20 December 2026. This argument uses none of these results. The product includes
even the lowest positive eigenvalues, so the question about characteristic
polynomials alone remains separate.

## The published definition requires a comparison

In the [published article, §1, p. 2](https://research.chalmers.se/publication/553901/file/553901_Fulltext.pdf#page=3),
the authors state \(\Delta u=0\) inside and \(\partial_\nu u=\sigma u\) on
the boundary, with the exterior normal. They explicitly give the equivalent
map \(D:H^{1/2}\to H^{-1/2}\), the normal derivative of harmonic extension,
and use \(H^s=W^{s,2}\). Their zero eigenvalue has index 1, ours index 0.
The integral equation is a different presentation of that problem.
[Conjecture 6.18, p. 40](https://research.chalmers.se/publication/553901/file/553901_Fulltext.pdf#page=41)
concerns the full spectrum.

The [audit](Audit.lean) states both versions using only mathlib concepts.
The library does not import the audit.

| Theorem | Checked conclusion |
| --- | --- |
| `Audit.dryden_dtn` | At some positive parameter the two Dirichlet-to-Neumann eigenspaces have different finite dimensions. |
| `Audit.dryden` | The same separation for the integral equation with every distributional H¹ test. |
| `Audit.transfer` | For each domain one nondecreasing divergent list, starting with a simple zero, counts both multiplicities at **every** real parameter. Each count is unique, including zero for a missing value. |

The [domain predicates](Steklov/Plane.lean) use the nonempty interior of a
finite convex hull with exactly \(q\) extreme points, and a bounded open
simply connected set locally defined by smooth regular sublevel sets.
The measures are area on the domain and one-dimensional Hausdorff measure
on its entire frontier. No parametrization, trace, spectral sequence, Weyl
law, determinant formula or corner identity is an input to either domain theorem.

## How the two problems agree

All library names below are in `Steklov.Plane` unless otherwise indicated.

* [Distribution](Steklov/Distribution.lean) identifies the area completion
  `H1` with the graph of the distributional gradient and proves uniqueness of
  that gradient. [Sobolev](Steklov/Sobolev.lean) constructs the unique continuous
  trace extending smooth restriction and identifies the all-tests eigenspaces
  with those in the gradient/trace completion at every real parameter.
* [Half](Steklov/Gagliardo.lean) defines the full \(W^{1/2,2}\) independently
  of the trace, using the \(L^2(ds\otimes ds)\) difference quotient with
  Euclidean chord distance. [Half.fourier](Steklov/HalfFourier.lean) gives
  its Fourier criterion. [Polygon.trace_range and Smooth.trace_range](Steklov/TraceRange.lean)
  show that precisely these data admit lifts. [H1Bounds.half_trace and
  IsHalfTrace.extension](Steklov/Dirichlet.lean) give the bounded trace
  \(T\) and bounded harmonic right inverse \(K\), constants included.
* `Tube.zero_trace` gives density of interior tests in the kernel of the trace.
  [WeaklyHarmonic.representative](Steklov/Harmonic.lean) proves interior
  regularity. [Polygon.dirichlet_classical and Smooth.dirichlet_classical](Steklov/Laplacian.lean)
  identify the lift by its trace and an interior C² representative satisfying
  the pointwise Laplace equation.
* [Polygon.dtn and Smooth.dtn](Steklov/Neumann.lean) construct the unique maps
  to the continuous dual of `Half`. Green's identity specifies the exterior
  normal derivative against every H¹ lift. [Polygon.dtn_iff_flux and Smooth.dtn_iff_flux](Steklov/Normal.lean)
  prove the equivalent specification by limits of outward flux through inner
  curves, averaged in depth. No pointwise normal at a vertex is required.
* `pivot_apply` pairs the right hand side with **unweighted arclength**.
  `RealizesDtN.equivalence` identifies the integral and boundary eigenspaces
  by the actual inverse maps \(T,K\) with no rescaling. `IsDtN.no_chain`
  excludes generalized eigenvectors of length two. `IsSpectrum.dtn` transfers
  all multiplicities. The [domain theorems](Steklov.lean) are `dryden_6_18`
  (gradient/trace completion), `dryden_6_18_h1` (integral) and
  `dryden_6_18_dtn` (Dirichlet-to-Neumann).

## Why the spectra differ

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
None of the three domain theorems uses that argument. The formal proof uses
real eigenspaces; the elementary complexification observation in §1 is on paper.

## Reproduce the checks

Run from this directory with Elan and Git. `lean-toolchain` and
`lake-manifest.json` pin Lean 4.37.0 and mathlib. The first `leanchecker`
command replays all 86 local modules, including the audit. The slower
`--fresh` replay checks the audit with all its imports starting from an
empty kernel environment. Run the checks sequentially.

```sh
export LEAN_NUM_THREADS=1
lake exe cache get Steklov
lake build
lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
lake env leanchecker -v Steklov Audit
lake env leanchecker --fresh -v Audit
```

For an independent check with the Linux toolchain, run the following in Bash
after the build above. Nanoda reads the exported proofs and their transitive
dependencies. It rejects axioms outside the three listed here.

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
lake env leanexport Audit -- Audit.dryden Audit.dryden_dtn Audit.transfer \
  Steklov.Plane.Polygon.spectral_law Steklov.Plane.Smooth.spectral_law \
  Steklov.Plane.HasWeakGradient.unique Steklov.Plane.IsDtN.no_chain \
  Steklov.Plane.Polygon.dtn_iff_flux Steklov.Plane.Smooth.dtn_iff_flux | \
  gzip -3 > .lake/build/dryden.ndjson.gz
gzip -dc .lake/build/dryden.ndjson.gz | \
  "$(lean --print-prefix)/bin/nanoda_bin" .lake/build/nanoda.json
```

Inspect the statements as well as the axiom lists. This makes the quantifiers,
the two measures, all test functions and the multiplicity convention visible.

```sh
lake env lean --stdin <<'LEAN'
import Audit
open Steklov Steklov.Plane
#print Audit.OnDomains
#print Audit.State
#print Audit.Boundary
#print Audit.IsH1
#print Audit.Restriction
#print Audit.Solves
#print Audit.Multiplicity
#print Audit.ds₂
#print Audit.TraceState
#print Audit.IsHalf
#print Audit.DtNMultiplicity
#print Audit.Separation
#print Audit.Statement
#print Audit.DtNStatement
#print Audit.Ordered
#check Audit.dryden
#check Audit.dryden_dtn
#check Audit.transfer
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
#print GradientTests
#print HasWeakGradient
#check Polygon.mem_H1_iff
#check Smooth.mem_H1_iff
#check HasWeakGradient.unique
#print IsTrace
#print H1weak
#check H1Bounds.trace
#print differenceQuotient
#print Half
#print MinusHalf
#print IsHalfTrace
#check Polygon.trace_range
#check Smooth.trace_range
#check H1Bounds.half_trace
#check IsHalfTrace.extension
#print ClassicallyHarmonic
#check Polygon.dirichlet_classical
#check Smooth.dirichlet_classical
#print ExteriorDerivative
#print RealizesDtN
#print IsDtN
#check Polygon.dtn
#check Smooth.dtn
#print NormalLimit
#print IsFluxDtN
#print DtNSpace
#check pivot_apply
#check Polygon.dtn_iff_flux
#check Smooth.dtn_iff_flux
#check RealizesDtN.equivalence
#check IsDtN.no_chain
#check IsSpectrum.dtn
#check dryden_6_18
#check dryden_6_18_h1
#check dryden_6_18_dtn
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
#print axioms dryden_6_18_dtn
#print axioms Audit.dryden
#print axioms Audit.dryden_dtn
#print axioms Audit.transfer
#print axioms RealizesDtN.equivalence
#print axioms IsSpectrum.dtn
#print axioms IsDtN.no_chain
#print axioms Polygon.dtn_iff_flux
#print axioms Smooth.dtn_iff_flux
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

For the manuscript, run `tectonic PAPER.tex (or pdflatex -halt-on-error PAPER.tex)` three times in
this directory with a standard TeX Live installation. The bibliography is inline.

## Disclosure & License

An AI coding agent operated by Ali Uyar assisted with the mathematical argument, Lean 4 formalization, testing, and exposition. Independent human peer review is pending. Code is released under the [MIT License](LICENSE); the preprint text is licensed under CC BY 4.0.
