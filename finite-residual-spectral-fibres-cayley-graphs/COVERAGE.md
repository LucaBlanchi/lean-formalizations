# Corollary 6.2

The target `nikolovSegal` proves both sentences by a different construction. The group family is indexed by all binary sequences after passage to pairwise noncommensurable witnesses. See Family for the assembly.

## A central coordinate on each grid

Let P be free on X and Y, with a = [X,Y]. Write (i,j) for the displacement of a word in the abelianization. For a binary sequence r put

    m(n) = (2^(n+2))!
    u(r,n) = sum over k < n of r(k) m(k).

On the square grid modulo m(n+1), use the semidirect product of translations with an integral Heisenberg group. Its two vector coordinates are functions on the grid. The cross term is the dot product, so the central coordinate is a **single integer**, invariant under translation. Mark Y by the vertical translation. Mark X by the horizontal translation with unit pulses in the two coordinates at 0 and d = (m(n), m(n) u(r,n+1)). See Layers, Area, Axis and Response.

Each mark sends P″ to the central axis. Divide P by the subgroup of P″ whose readings vanish on every grid. The quotient G(r) consequently maps onto P/P″ with central kernel and has derived length at most three. For w in P, the test [a, w a w⁻¹] has nonzero reading only if m(n) divides i(w) and m(n+1) does not. Thus at most one layer responds. At displacement d the reading is −2. For two sequences differing first at k take n = k+1, so their partial sums differ modulo m(n). The corresponding test at the first sequence's displacement gives zero in the other marking. The divisibility of m(n+1) by m(n)² and the strict inequality 2m(n) < m(n+1) prevent aliasing. This proves injectivity of marked kernels and nontriviality of the second derived subgroup. See Clopen, Kernels and Distinguish.

## Residual finiteness and order

If all marks are trivial, displacement vanishes. Modulo P″ a word of P′ is a product of conjugates of a with multiplicities recorded on the integer lattice. Its first vector coordinate stabilizes pointwise on growing grids to the vertical first difference of this finitely supported record. Vanishing forces the record to be zero, hence the word lies in P″. Reduction of integer coordinates modulo arbitrarily large periods now separates the quotient by finite groups. See Metabelian, Flow, Readout and Separation.

Order first by displacement, next by the first nonzero coefficient of that vertical difference in lexicographic lattice order, finally by the first nonzero central reading in increasing grid order. The middle layer has finite support and conjugation translates it. The last layer is central. Cone and Biorder check closure under multiplication and conjugation, exclusion of the identity and the sign alternative before constructing the strict order. The predicate Bi spells out irreflexivity, transitivity, comparability of distinct elements and both translation laws.

## Profinite isomorphisms

Shear X to X Y^k and fix Y. This fixes a. With k = u(s,N) − u(r,N), the readings on P″ for r agree with those of the sheared words for s on every layer below N. In a finite quotient of G(s), choose N at least the order of the image of X. A test active at n ≥ N has horizontal displacement divisible by that order. Changing it to zero leaves the finite image unchanged and kills all readings. Since the tests normally generate P″, the finite image only depends on the first N readings there. See FreeLayers, Twist and Cut.

Take a common ultrafilter refining the tails of the natural numbers. The limit of these shears into the profinite completion of G(s) kills the kernel defining G(r), coordinate by coordinate. Extend the resulting homomorphism by the universal property of the completion. Reversing r and s negates the exponents. Continuity and cancellation on the two generators show that the extensions are inverse on a dense subgroup and hence everywhere. See Completions and Profinite.

## Noncommensurability

A finite-index subgroup of a marked group embedding into a fixed countable group yields a finite coset table with labels in that countable group. Reading a reduced word in this table decides membership in the marked kernel. Thus only countably many parameters can be commensurable with a fixed one. A maximal pairwise noncommensurable subfamily has cardinality continuum since countably many choices per member cover all parameters. See CosetCode, Continuum and Family.

# Theorem A, positive construction

The second target `shift_classification` uses normal subgroups of the free group on Bool, identified with their characteristic functions in the product of discrete two-point spaces. This is the marked-group topology. All quotients have the two distinguished generators by construction. The shift relation is written as agreement of all coordinates after a left translation. No freeness assumption on a binary configuration is needed.

* **Shift/Second through Quot.** Extract a finitely supported skew record on the second derived subgroup from the periodic grid readings. Pair it against an integer colouring of the plane and reduce modulo n. The commutator test at v reads the difference of the colours at −v and v. Lean takes ZMod 0 to be the integers.
* **Line through Comparison.** Commutators of zero-displacement words compute finite sums of translated colour differences. A common binary tail indexed by lattice content allows a finite scan to isolate a coefficient by congruences. View detects zero displacement intrinsically, also in the presence of abelian factors. Comparing the scans in both directions recovers an additive automorphism of the whole plane preserving the difference modulo two. This avoids extending an isomorphism of sublattices by scalars.
* **Ping through Forward.** A free action on a distinguished orbit of unoriented lines encodes binary configurations. Three marker layers restrict possible symmetries; the fourth records the bits. Explicit free group automorphisms give the forward implication. The tail is common to all configurations.
* **Above through Final.** All groups are marked quotients of the same residually finite group of derived length at most three. The two displayed quotient maps in the target are automatically surjective because their composites with the marking maps are the full quotient maps. The cyclic target is realized by a unit reading; all finite images kill the second derived subgroup. The integral variant uses a bi-invariant cone. Continuity follows from finite dependence of each word, injectivity from individual commutator tests.

This verifies the concrete shift reduction. It does not formalize the universal shift theorem, the negative part of Theorem A, Theorem B, or the remaining classification results in the paper.
