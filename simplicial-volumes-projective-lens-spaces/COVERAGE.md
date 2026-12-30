# Coverage

The statement numbers follow [paper/main.tex](paper/main.tex), an eleven-page
manuscript. The targets in module Solution all use the namespace CyclicBar.
Theorems 1, 2 and 9, Proposition 7 and Corollary 8 are covered in full. The first 26
rows concern the spaces and coefficient norms in the statement.
Subsequent rows record the bar calculations used in their proof.

| Paper | Target | Scope |
|---|---|---|
| Theorem 1, orientation input | `lens_orientation` | Free rank-one singular homology in top degree for every odd-dimensional lens space over every commutative ring. |
| Theorem 1, projective formula mod two | `projective_weightless` | Minimal support of actual singular fundamental cycles in both parities, including degree one. |
| Theorem 1, projective norm formulas | `projective_volumes` | Exact minima over singular generators in odd dimensions for the ordinary integer norm and the 2-adic integer norm. |
| Theorem 1, lens formula mod two | `lens_weightless` | Exact singular support minimum for all orders divisible by four in dimensions 2k+3. |
| Theorem 1, 2-adic lower bound | `lens_integral_adic` | The stronger lower bound holds for every singular generator over the 2-adic integers when eight divides the order. |
| Theorem 1, rational 2-adic formula | `lens_rational_adic` | Exact rational 2-adic volume for every integral orientation when the order is a power of two and the half-dimension index is at least its exponent. |
| Theorem 1, strict comparisons | `lens_separation` | Simultaneous strict comparisons in all stated dimensions and orders, including the seven-dimensional lens space of order eight. |
| Proposition 4 | `lens_field_bounds` | Both field estimates for every prime divisor of the order, in both integral orientations. |
| Lemma 5 | `lens_slicing` | The support and p-adic norm lower bounds in dimension 2k+3 are 2^k times the respective three-dimensional volumes. |
| Lemma 6 | `lens_torsion` | The support obstruction for every finite-precision and p-adic integral fundamental cycle in dimension three. |
| Section 5, two-precision estimate | `lens_reductions` | The cost comparison between precision one and precision b+1 on every lens space considered here. |
| Section 4, divided shuffle estimates | `lens_shuffle` | Explicit upper bounds using binary addition chains and the odd double factorial. |
| Theorem 2 | `lens_growth` | The uniform bounds as stated, and the p-adic lower bound obtained by reduction. |
| Theorem 2, dimension three | `lens_dimension_three` | The two growth rates with absolute comparison constants 1/2 and 15. |
| Theorem 2, eventual gap | `lens_eventual_gap` | For each prime and fixed dimension at least three, the integral p-adic volume eventually exceeds the weightless mod-p volume by a fixed positive number. |
| Proposition 7, quotient norm | `lens_quotient_norm` | The normalized integer cost of each residue is the least p-adic norm of its lifts. |
| Proposition 7, stabilization | `lens_stabilization` | Both volumes eventually stabilize for each fixed positive precision. |
| Proposition 7, distinct levels | `lens_precisions` | One strictly increasing sequence of precisions gives simultaneous strict growth along every finite prefix for all sufficiently large orders. |
| Corollary 8, product estimates | `lens_products` | The minimum support lies between the larger factor minimum and the binomial coefficient times their product for any two nontrivial odd lens spaces and any commutative ring. |
| Corollary 8 | `lens_product_separation` | For each prime a single closed connected product with an integral orientation realizes both strict inequalities. |
| Theorem 2, three-dimensional refinement | `lens_three_binary` | The two estimates with a single word for the zero pair and a binary chain length satisfying 2+3ℓ < 6 log₂ p. |
| Section 5, explicit precision | `lens_precision_six` | For a ≥ 6, precision six detects strictly more support than precision one. The gap in integral p-adic volume is at least p⁻⁵. |
| Theorem 9, bundle model | `disc_clutching` | The hemispheres have explicit product charts with transition the r-th power on the equator. |
| Theorem 9, relative homology | `disc_orientation` | Relative fundamental cycles exist over every commutative ring and are detected exactly by their boundary. |
| Theorem 9, upper estimate | `disc_uniform_support` | The support bound works for every positive multiple of p as Euler number. |
| Theorem 9 | `disc_eventual_gap` | A uniform positive gap between relative volumes over the p-adic integers and the prime field for all sufficiently large a. |
| Theorem 1, projective formula mod two | `even_minimum`, `odd_minimum` | Exact minimum list lengths for the group of order two in every positive degree, tested by carry and parity. |
| Theorem 1, lens formula mod two and Section 3 | `lens_minimum` | Exact minimum for each positive multiple m of four in degree 2k+3, including explicit cycles. |
| Theorem 1, projective integral formula | `integral_minimum` | Minimum sum of absolute integer coefficients for cycles of odd detection, with integral representatives in every odd degree. |
| Theorem 1, projective 2-adic formula | `two_adic_minimum` | Minimum sum of 2-adic norms with coefficients in the 2-adic integers, in every odd degree. |
| Theorem 1, 2-adic lower bound | `two_adic_lens_bound` | Every detected cycle with 2-adic integer coefficients has mass at least 2^(k+2) in degree 2k+3 when eight divides m. |
| Lemma 5 and Appendix, precision four | `precision_bound` | The mod-four cost with weights 0,2,1,2 on residues 0,1,2,3 is at least 8·2^k in degree 2k+3. This includes the weighted cap argument. |
| Lemma 11 | `three_word_classification` | Three detected mod-two words have, up to order, the specified pattern with a common nonzero element of order two. |

## Index and coefficient conventions

`Geo.Odd r k` has dimension 2k+1 and order r. The group of order two
acts antipodally. `Geo.EvenRP k` has dimension 2k. Lens comparisons in
degree 2k+3 use the paper's index k+1, as does the even projective formula
in degree 2k+2. The rational formula uses exponent a+1 and dimension 2k+1.
The simultaneous comparison uses the paper's exponent a.

`Geo.Basis Set.univ z` says that z is a cycle, each cycle differs from
a scalar multiple of z by a boundary, and no nonzero multiple of z is
a boundary. `Geo.LeastBasis` gives attainment and a lower bound for all
such generators. Multiplication by a unit preserves the integer and
2-adic integral norms and support. Over the field of 2-adic numbers,
`Geo.RationalVolume` fixes the images of **integral** generators.
It asserts attainment and a lower bound for every representative of
each orientation. The 2-adic integral lower bound on lens spaces is
universal and `lens_orientation` supplies existence.

The older bar targets count list terms before collection, allowing
repetitions. The geometric targets count actual nonzero coefficients or
sum their norms after collection.

For the growth estimates `sv A r k` is the minimum support over
generators and `nv D r k` is the infimum of their masses. In Theorem 2,
the main bounds and the gap are indexed by k+1, in degree 2k+3.
The same constant (2j+1)!!·5^j works for both upper estimates in degree
2j+1. The p-adic lower bound proved here holds for every prime divisor
of any lens order. No existence of a minimizing p-adic integral cycle
is needed for these comparisons.

For Proposition 7, `quotientVolume` minimizes the integer cost before
dividing by p^(b−1). The minimum exists and `lens_quotient_norm` identifies
the resulting per-coefficient cost. Stabilization also covers degree one.
The separated levels use dimension 2k+3, where the lower bounds grow
with the precision. The first n+1 levels are separated whenever the order
exponent is at least the last of those levels.

For Theorem 9 the model `Disc r` is the mapping cylinder of the Hopf
projection from the three-dimensional lens of order r. Its two closed
hemisphere charts identify the boundary with the circle in each fibre
and have transition function z ↦ z^r for the complex equatorial
coordinate z. This is the clutching convention for Euler number r.
No separate theory of characteristic classes is used. A relative cycle
has boundary in the image of the inclusion of the lens. A relative
boundary is a boundary up to a chain in that image. Relative volumes
minimize support or take the infimum of mass over generators.

For Corollary 8, `ClosedPair` specifies compactness, connectedness,
the Hausdorff property and a neighbourhood chart to an open subset
of real coordinate space of dimension 2k+2j+2 at each point.
`PairGap` requires an integral top homology generator and the two
comparisons for every such generator. The rational volume is the
infimum in the scalar extension of the specified integral class.
The other two volumes use all generators.

The general auxiliary Lemma 10 is bypassed.

## Relative chains in Theorem 9

The paper ignores terms supported in the boundary. The definitions `discSupport` and `discMass` take the infimum of the full cost over representatives. The two infima agree. Deleting all boundary terms preserves the relative class and realizes the quotient cost, since the boundary subcomplex is spanned by a subset of the singular basis. In the other direction the quotient cost of every representative is bounded by its full cost. This identification is made here, outside Lean.

The general rank and filling lemmas (3 and 10) and the illustrative equalities in dimension three for orders four and eight are not separate comparison targets.
