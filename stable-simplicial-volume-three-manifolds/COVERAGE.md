# Statement map

The labels refer to the eight-page PDF built from paper/main.tex. All target names are in JSJLocal and all comparison declarations are in Solution. The source and solution agree on the following scope.

| Source | Targets | Scope |
|---|---|---|
| Lemma 3.2 | `tree_bound` | At most one affinely independent tetrahedron under the separation property of projections at cuts. |
| Lemmas 2.2, 3.1 and Theorem 1.2 | `Transport.lifted_count` | Derives the large-term bound without assuming straightened degrees. Takes compatible homogeneous lifts, cut and hull estimates, a relative cycle and local chart data for the original maps. |
| Theorem 1.2 | `large_simplices` | The sharp counting estimate for a normalized non-Archimedean ring seminorm. Straight supplies local degree, incidence, degeneracy and individual volume data. |
| Theorem 1.1, zero case | `vanishing` | General coefficient lists, assuming the integral infimum is zero and coefficient change preserves admissibility. |
| Theorem 1.1, spherical case | `sphere_cover` | Maximal degree, a one-simplex representative and integral orientation tests for the admissible lists are inputs. |
| Theorem 1.1, positive case | `positive_volume` | Stable infimum from the integral approximation, coefficient change, scaling and local straightening data for the covers. |
| Section 1, cofinal towers | `cofinal_limit` | Convergence of normalized costs assuming transfer monotonicity and cofinal comparison. |
| Lemma 2.1 | `horoball_basis`, `ideal_points` | The cusp neighbourhood filter at infinity has the stated basis. Convex hulls add no ideal points, also for infinite sets. |
| Lemma 2.1 | `convex_homotopy`, `cusp_homotopy` | Contractibility of every nonempty convex subset of the closed Klein ball with its cusp topology, and of the open ball with any ideal points adjoined. |
| Lemma 2.2, straightening before projection | `straightening`, `natural_faces`, `linear_transport`, `relative_prism` | For simplices with continuous positive homogeneous lifts the prism is continuous, fixes vertices, is natural under every simplex map and linear transport, and preserves constant projections. The comparison with the projected maps is in Transport. |
| Lemma 4.2 | `fixed_tower` | For any finite group A in free product with the integers, with simultaneous strict fixed fraction and transitivity of the shift. |
| Section 4.1 | `cofinal_tower` | A cofinal descending normal chain of finite index with trivial intersection for the same free products. |
| Theorem 4.1 | `tower_separation` | Both normalized limits with the printed constants under CoverCosts. The topological transfer, handle and lens data are inputs. The towers work independently of dimension. |
| Section 4.2, simultaneous support estimate | `support_estimate` | Strict exponential form for any simplicial set and arbitrary positive number of diagonal pairings, including p equal to two. The diagonal cohomology evaluations and integral torsion representatives are given. |

For the last two rows the Lean index k is one less than the paper index k. Thus n = 2k + 3. The lower bound for the second tower is θ·2^k·log(p)/log(2), with θ = 1/2 in the paper. PairData takes the common class first and then the two paired classes, using graded commutativity at the input stage. The number of terms in a representative is allowed to be at most the cost. No hypothesis in PairData bounds the support from below.

The prime-manifold formula and the contrasting cover example have **partial** coverage. In particular this archive does not verify the JSJ decomposition, the topology of covering spaces, Soma or integral approximation, the local homology or volume theorems, the cohomology of lens spaces, or the topology and triangulation of connected sums.
