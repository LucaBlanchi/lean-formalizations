# Statement map

Numbering follows [paper/main.tex](paper/main.tex), fixed by [paper/snapshot.json](paper/snapshot.json). Each target in the namespace `EhrhartCaps` has a separate statement in [Challenge.lean](Challenge.lean) and proof in [Solution.lean](Solution.lean).

| Source | Target | Content |
| --- | --- | --- |
| Theorem 1 | `classification` | Equivalence in every positive dimension for ordinary or centrally symmetric polytopes. Uses least positive periods and scales, including the leading period. |
| Corollary 6 | `simultaneous_lower` | The lcm of all periods from k to d divides the index of the k-faces for each k. |
| Theorem 1 | `period_and_index_sequences` | Sufficiency of all stated conditions, with exact least periods, McMullen indices and the two lattice-count formulas. |
| Proposition 5 | `period_cap` | Caps of maximum degree i isolating the prescribed fractional-part term. |
| Proposition 5 | `cancelled_cap` | Caps of maximum degree i with polynomial total count in codimension at least two. |
| §1 | `rational_ehrhart` | For a generating set on the 1/D grid, the count at nD+r is polynomial in n. No dimension or nonemptiness assumption. |
| Corollary 6 | `optimal_denominator` | Full-dimensional convex realizations of every period sequence with all suffix lcms as indices. |
| Corollary 6 | `denominator_bound` | For any given period profile, every positive denominator is divisible by the lcm of all the periods. |
| Corollary 6 | `all_multiples` | In dimension at least two, every positive multiple of that lcm occurs as the exact denominator, keeping all higher indices at the suffix lcms. |

## Conventions

- The ambient space is the real coordinate space indexed by Fin d. Full dimension is nonempty interior. A polytope on the 1/D grid is the convex hull of a finite set with D times every generator integral. All denominator conclusions use D positive.
- L counts actual integer points in a real dilation, including at n=0. Finiteness for compact sets is proved in Grid. The polynomial and the periodic coefficients have rational values. The last period is fixed to 1 by constancy of the top coefficient. The construction targets using Profile read only p(0) through p(d−1). The classification and simultaneous_lower statements also read p(d). Profile specifies all periods of every lower coefficient by divisibility.
- Faces are nonempty convex extreme subsets. Dimension is the real dimension of the direction of their affine hull. Meets tests for a point x in that affine hull with nx integral. For n positive this is exactly the affine-hull test for the dilated face. Indices specifies all admissible positive dilations, not just the first one.
- The Boolean flag requests either the ordinary count formula or the doubled correction with symmetry under negation. The first alternative imposes no asymmetry requirement.
- A cap in Proposition 5 is encoded by its degree and transverse cone, with a=q−1. Its discrete count is defined by the exact sum over depths. Raw, Slices, RawTip and Placement show that the caps used in the theorem are geometric objects with these counts and the requisite faces.

## Proof and limits

Lex, Cells and Integral derive polynomiality on each progression by a half-open decomposition using lexicographically maximal barycentric coordinates. Each difference bounds another coordinate by D. This avoids importing Ehrhart theory. The cancellation in §§3–4 uses formal series and congruence sums in place of complex evaluations. In the geometry argument two integral shears and an integral box replace the generic direction and auxiliary point. Faces avoiding integral generators must lie on a cap top. Conversely each top is itself a face, so it suffices to arrange an exact witness in every degree requiring a nontrivial index. No enumeration of all subfaces is needed.

## Necessity

The paper cites McMullen and Beck–Sam–Woods. The modules in Proofs/Necessity give direct proofs. First and Leading convert the least positive periods and common face scales to divisibility conditions. The leading coefficient is proved constant. The existence of a periodic expansion with the specified least periods is part of the input on the necessity side of `classification`. The construction supplies such an expansion in the other direction.

* Facet, Subface and Event show that every face of dimension at least j contains a grid point at every sufficiently large height congruent to the j-index modulo a denominator D.
* Priority orders these grid points before all other generators. An active cell can contain at most j later generators. Otherwise the barycentre of the later generators could be re-expressed with positive mass on an earlier one. Clamp bounds the remaining barycentric coordinates one at a time. Read extracts periodicity from the resulting finite differences, giving McMullen divisibility.
* For codimension one, take a height h congruent to the next-to-leading period and enlarge the common denominator to a multiple of h greater than h. Balance compares the residue counts at h and zero. On each full cell Fold injects the weights at h into those at zero, reducing the nondistinguished coordinates to (0,D]. Equality forces a weight at h with distinguished coordinate zero. Cell gives a full cell over any facet missing the distinguished point. Endpoint converts this weight into an affine grid witness for the facet. Codim then proves the reverse divisibility.

The numerical polygon and the Python computations in the last section are outside scope.
