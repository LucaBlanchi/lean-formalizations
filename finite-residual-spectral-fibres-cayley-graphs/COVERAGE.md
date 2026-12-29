# Corollary 6.2

The single target proves both sentences by a different construction. It makes no claim about the Borel reductions elsewhere in the paper. The group family is indexed by all binary sequences after passage to pairwise noncommensurable witnesses. See Family for the assembly.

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
