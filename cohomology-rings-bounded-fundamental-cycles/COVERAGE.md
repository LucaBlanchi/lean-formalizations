# Statement map

The ten public targets belong to the ProductRigidity namespace.
Numbering refers to the 15-page [snapshot](paper/main.tex).

| Manuscript | Lean target | Scope |
|---|---|---|
| Lemmas 3.2 and 6.1, ODE argument | `inner_variations` | On a real parameter line, integrates simultaneous variations of a bilinear product and a linear map over the real or complex numbers. |
| Lemma 3.2, path argument | `piecewise_orbit` | A finite chain of arcs of triples with a fixed ambient algebra and nondegenerate complementary pairings gives a unit-preserving graded isomorphism. |
| Lemma 3.2, Euclidean orbit loci | `component_orbits` | Given finite components and arc connectivity inside them, there are finitely many distinct orbit loci and each is clopen in the given topology. |
| Lemma 6.1, generator induction | `generator_lift` | Exactness in the middle of the derivation complex given the two sets of generator coordinates, triangular differential and degreewise cohomological conditions. |
| Lemma 6.1, continuous choice | `continuous_primitives` | Constructs continuous primitives in an exact family by inverting its Laplacian. |
| Lemma 6.1, conjugacy along a path | `rigid_differential` | Differentiates the chain identities, lifts the resulting derivation pair continuously and integrates to an automorphism preserving the product, grading, unit and kernel of a fixed projection. |
| §4, torus bundles | `Torus.characteristic` | Constant characteristic polynomial and unimodularity of A and A − I. |
| §4, torus bundles | `Torus.split` | Integral normal form of the second exterior pullback minus identity and pairing on its kernel. |
| §4, torus bundles | `Torus.values_eq` | The kernel pairing has image exactly the multiples of 10 · 11^k. |
| §4, torus bundles | `Torus.distinct` | Different indices give different sets of pairing values. |

## Inputs and exclusions

In §3, the grading is encoded by finite families of operators A and D
whose sums are identities. Complementary degrees are specified by an
involution. Orthogonality of noncomplementary degrees, the graded
commutation formula, and nondegeneracy in each degree are assumed.
The conclusion commutes with every A. In the intended application A
is the family of homogeneous projections. No choice of a retraction or
infinitesimal change of basis is assumed.

In §6, E parametrizes pairs (h,l) and F parametrizes (δ,k). The two maps
L and R are continuous families of matrices. Coordinates requires that
generator values detect F and that prescribed homogeneous corrections
can be extended in E with earlier generator values zero. ComplexData
spells out the coordinate equations for L and the kernel equations for
R, the chain map identities and the lower-weight condition. Compatible
is the injectivity and surjectivity input for the indicated degrees.
The path supplies the continuous coordinates of (d',rf'). Every h acts
by a degree-preserving derivation annihilating the unit and preserving
the distinguished subspace. The operator p can be any projection with
that subspace as kernel. The assumptions do not include solvability of
the derivation equations, continuous solutions or conjugacy.

The project does not build the algebraic parameter space, prove
semialgebraic triangulation, pass to Zariski closures, construct the
free model or identify its derivation spaces with the stated coordinates.
The passage to integral forms and the topological applications remain
outside the scope, except for the explicit integer calculations above.
