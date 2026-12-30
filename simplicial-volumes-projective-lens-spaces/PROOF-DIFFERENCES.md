# Model and proof differences

A word of length n records n consecutive edges. Its faces drop the first
letter, merge successive pairs by addition, and drop the last letter in
that order. Empty, constant and repeated words are retained. The cycle
condition tests the alternating boundary against all functions on words.
This includes the indicator of each individual face, so it checks every
coefficient. With integer or 2-adic integer coefficients the tests are
integer-valued and evaluated by scalar extension.

* Defs, Arithmetic, Cap, Slice and Triples prove that the two complementary
  cuts produce detected cycles from disjoint sets of terms. The dimension
  three calculation uses explicit homotopies to switch the order of the
  tests and to eliminate the parity cube.
* Tape, Toggle, Alternating, Detection and Exact build the two alternating
  families with prescribed parity and verify all face cancellations.
  In odd degree the test is carry powers followed by parity.
* Faces, One, Two and Classify split on the parity of the first and last
  letters and test matching face pairs. Matches specifies the half-turn
  intrinsically as a nonzero element b with b+b=0. The order of the words
  with odd ends need not be fixed. The disjunction selects which word has
  even ends. The last two disjunctions say s lies in both pairs {a,a+b}
  and {c,c+b}.
* Signs and Impossible work directly modulo four. An indicator on faces
  of type 11 forces equality of the first two signed coefficients after
  checking the mixed and 00 counts. With equal coefficients a correction
  has odd ends and must have an impossible middle letter. An absent
  correction can be represented by the null-boundary word [0,0,0].
* Reduce, Base, WeightedCap and Precision extract the odd terms
  and at most one correction from a hypothetical cheap cycle. They work
  with the complementary cut 1−carry, reversing the sign of one entire
  cut from the paper. The integral cocycle equation controls both cuts.
* Transport, Projective and Padic use the standard bar cycle
  with all fixed letters equal to one, and intermediate letters varying
  independently. For 2-adic coefficients the mod-four cost is proved to
  be at most twice the mass using the genuine 2-adic integer norm.

## Geometric comparison

* Geo.Basic through Geo.Stage implement augmented singular chains on the
  real simplex with n vertices in degree n−1. They include contraction,
  barycentric subdivision, its chain homotopy, the small-chain theorem
  and the Mayer–Vietoris argument. This adapts the binary machinery of
  cap-products-simplicial-volume/Proofs/Top to general commutative rings.
  The two-face involution adapts product-inequalities-simplicial-volume/Proofs/Faces.
* Geo.Sphere through Geo.Fundamental pair real coordinates into complex
  coordinates, with zero padding and a real final entry in odd ambient
  dimension. Rotation by 2π/r generates the action of order r. For r other than
  two, pairs of sectors from the action of order 2r give the resolution
  for its subgroup of index two. A join
  of circular sectors gives the sphere generator. The construction
  verifies each suspension via two open contractible sets. Transfer and
  the two periodic differentials on the free simplex orbits establish
  rank one on the quotient and identify the projected generators.
* Geo.Levels through Geo.Least use successive differences of labels of
  lifted vertices. For the inverse construction, on each face take the
  positive part of the gap between its least barycentric weight and the
  largest weight outside it. Only one face per cardinality can contribute.
  Pair consecutive levels in a complex coordinate, tilting alternate
  levels by a half-step to avoid cancellation. Normalization gives
  face-compatible singular simplices directly. Nonzero evaluations on
  realized cycles and rank one prove the required mod-two detection.
* Geo.Coeffs through Geo.Volume prove naturality of the geometric
  generators under coefficient changes and compare actual masses to
  the earlier lists. Integral upper bounds come from the sector joins.
* Geo.PacketsTest through Geo.Heavy use signed carry products with
  disjoint supports. Their coboundaries are divisible by the group
  order. Scaling and injectivity in top homology force a separate
  coefficient of norm at least one for each test in any putative
  rational cycle below the covering cost.
* Geo.Cylinder through Geo.Equality compress the antipodal join by a
  deformation of the sphere. The region with all imaginary coordinates
  negative meets just one top simplex. The other simplices become
  constant and their odd-dimensional chains bound. Projection and
  division by the degree give the field upper bound. The integral sign
  ambiguity is handled explicitly.

## General primes and growth

* Geo.Universal through Geo.SliceBounds realize the standard bar cycle
  and test all signed carry products directly. The evaluation is one
  in every characteristic dividing the order. The change to a local
  coefficient ring uses its residue map. Each complementary cut yields
  a singular generator after realization, with costs on disjoint sets.
* Geo.Minor through Geo.Torsion avoid the universal coefficient theorem
  on a finite realization. A matrix for the four faces of each word has
  one extra row giving the degree test. A nontrivial rational kernel
  vector would eliminate a term after denominators and common p-factors
  are removed. A maximal minor of the triangle relation matrix gives,
  by Cramer's rule, an explicit integer primitive of a multiple of the
  carry. Pairing its product with the edge cochain forces divisibility of
  the determinant. The row expansion gives the required power of two.
* Geo.Insert through Geo.Extend work dually with signed insertion.
  At each stage the first block starts in position one. Its second
  letter is inserted in every remaining position. This counts each
  interleaving modulo block permutation once. The full shuffle with one
  more block equals k+1 copies of the next divided power. All cancellations
  take place in the integers before changing coefficients.
* Geo.Addition through Geo.Growth use repeated doubling and optional
  addition of one. Each step changes integer multiplicities without
  duplicating terms. The cost of the same family is bounded for the
  two choices of norm, including repeated terms. Geo.Gap proves the
  two-precision inequality coefficient by coefficient.

## Precision levels

* Geo.Tariff through Geo.Precisions use integral weights for both costs.
  A nonzero residue of valuation j costs p^(b−1−j) before normalization.
  Reduction cannot increase normalized mass, and equality preserves
  every term. The torsion growth bound therefore produces one sequence
  of precisions at which both minima strictly increase.
* Geo.Relabel through Geo.Stability prove eventual stabilization by
  recording finitely many relations on the labels of bounded chains.
  The table records equalities among letters and pair sums, and the
  carry for each pair of letters. Suppose the same table occurs at
  exponents a < b. At any d ≥ b, replace each label with representatives
  x and y by (p^(d−a) − p^(b−a))x + y. This lies in the standard range
  modulo p^d, preserves residues modulo p and respects the sums and
  carries of the second labelling. The same replacement on pair sums
  makes this a well-defined map on all the needed labels. Thus closure
  and unit detection persist with unchanged coefficients. Realization
  can only decrease the cost. The least bound attained arbitrarily late
  is consequently the eventual value. This argument avoids any need to
  classify the torsion of auxiliary spaces.

## Disc bundles

* Disc.Hopf through Disc.Lower construct the mapping cylinder, the
  radial deformation retraction and the relative boundary isomorphism
  in top degree. The boundary of each 4-simplex has five faces, so
  support growth on the lens forces support growth at high precision.
* Disc.Lift through Disc.Upper give a uniform mod-p cycle and filling
  without the auxiliary general filling lemma. Paint the triangles
  labelled [1,i] for i in the group of order p. For r = ps, spin each
  triangle through angle 2π/r while projecting to the lens of order r.
  The two ends coincide. The prism gives three tetrahedra with words
  [s,si,1], [s,1,si], [1,s,si] and signs +,−,+. The side faces cancel
  modulo p. Two contributions to the degree test cancel by symmetry
  of the carry and the first words contribute one in total. The Hopf
  projection forgets the spin, so all these cycles project to exactly
  the same singular chain. It bounds on the base sphere. Transport
  that one filling along the zero section and add the radial prism.
* Disc.Weights through Disc.Clutching identify the bundle by its
  transition function. In each hemisphere the fibre coordinate is
  the radial parameter times the r-th power of the phase of a nonzero
  coordinate of the lifted point in the three-sphere. Compactness
  upgrades the continuous bijections to homeomorphisms.

## Products of lens spaces

* Cross.Sector through Cross.Windows give a cover of each lens by two
  open sets per complex coordinate. Choose a lift maximizing the real
  component in a given direction, with strict inequalities against all
  other deck translates. Two suitably rotated directions avoid ties at
  every nonzero coordinate. The lifted intersections split into disjoint
  pieces contracted by normalized straight lines. Mayer–Vietoris gives
  the required vanishing above the dimension.
* Cross.Central, Cross.Closed and Cross.Charts supply the topological
  properties of the witnesses. Central projection gives open charts
  upstairs. The covering map transports these to the quotients. The
  diagonal is closed because its preimage is a finite union of graphs.
  Reduced homology in degree zero gives connectedness.
* On singular chains, evaluate the front face in one factor against an
  integral top cocycle, then project the back face to the other factor.
  Cross.Degree constructs the cocycle by splitting the boundary map
  onto its free image. The resulting operation uses at most one term
  per simplex. Cross.ProbeStep proves injectivity in top homology by
  induction over the cover.
* The signed staircase construction satisfies the Leibniz rule.
  Attaching a fixed fundamental cycle by this product and then applying
  the face operation induces the identity on homology. The proof
  constructs a chain homotopy on the standard simplices, starting with
  the augmentation calculation. This proves generation and the support
  estimates without a general Künneth theorem.
* Cross.RationalPair bounds the rational p-adic volume by
  p(15 log₂ p + 1) times the binomial coefficient (2k+4 choose 3).
  Exponential growth gives k for which this is less than 2^k.
  Cross.PairBounds then chooses a high enough precision a for the
  second factor to force a strict increase by the reduction estimate.

## Precision six in dimension three

* Geo.BinaryStep proves 2 + 3ℓ < 6 log₂ p directly by induction on the
  binary construction. A doubled entry costs one extra step, a doubled
  entry plus one costs two. In the latter case the margin follows from
  that of the preceding entry, starting at three by 3³ > 2⁴.
* Geo.SingleZero replaces the three shuffles of the zero pair with
  [1,0,1] and checks the boundary and carry evaluation separately.
  Geo.Six applies the resulting estimate at precision one and the
  determinant lower bound at precision six.
