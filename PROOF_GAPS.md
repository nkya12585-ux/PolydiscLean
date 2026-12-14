# Scope of the formalization

Read the [index](FINAL_MAP.md) together with the Lean statements. The audit checks dependencies of formal declarations. The correspondence with the manuscript is a separate mathematical question.

## Boundary values

The theorem `polydisc_radial_ae_subsequence` produces a common sequence of radii tending to one with almost everywhere convergence. The results `cofinal_boundary_trace_ae_unique` and `boundaryLaw_unique` give uniqueness of the trace up to null sets and of its distribution. The theorem `boundaryLaw_radial` identifies that law with the distribution of full radial limits when they exist. A general Fatou theorem for convergence through all real radii is outside this development.

## Function spaces

For positive p, `polyHardy` measures the supremum of radial integrals at the p-th power. Analytic inputs satisfy `AnalyticOnNhd` on the open polydisc. Outputs use `DifferentiableOn`. Compactness is expressed by convergent subsequences of images of sequences in the unit ball. The infimum in `analyticHardyEssentialPower` ranges over linear actions with the stated compactness and holomorphic output properties. There is no separate isometric identification with an abstract quotient construction for every p.

For p = 2 the domain `schHardy` uses square-summable multi-index coefficients. The target `schHardyBoundary` is the closed span in boundary L² of traces of continuous functions on the closed polydisc holomorphic in its interior. The extension is specified on the monomial basis. The classes `SchClass` and `SchWeakClass` use compact operators and orthonormal eigenbases of the positive operator T* T, including its kernel. Ordered pairs of coordinates are used in comparisons up to multiplicative factors.

## Geometry and proof choices

General rectangles use closed arcs and the dyadic partition uses half-open arcs. The example uses strict tents and compactly supported cutoffs. The appendix proves the factor 2 directly under the scale conditions stated in `tree_rectangle`.

The finite construction uses frequency separation and a recursion for survival weights. The analytic disc construction uses envelopes and separation in finite dimensions. For the all-p consequences, product Poisson estimates and cell sums give the required embedding and tail estimates directly. The more general intermediate estimate labelled `eq:opentail` for an arbitrary measure with finite open-set testing bound is not separately formalized. The final corollaries do not assume that estimate.

The development does not attempt a line-by-line translation of historical discussion or all intermediate steps of alternative proofs.
