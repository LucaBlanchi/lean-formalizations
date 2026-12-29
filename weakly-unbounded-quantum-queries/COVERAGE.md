# Statement map

The manuscript in paper/main.tex is the reference for statement numbers. The formalized results are in the namespace WeakQueries.

| Manuscript | Comparison target | Scope |
| --- | --- | --- |
| Section 1 | measurement_equivalence | Projective measurement and two-branch interference are equivalent at the same query depth. |
| Section 1 | attainable | All functions admit finite protocols. Both quantum costs are positive on nonconstant functions. |
| Section 2 | classical_upper | Both finite classical simulation inequalities. |
| Section 3 | finite_family | A single total Boolean function with the required cost bounds for each d ≥ 2 and n ≥ 4d² 2ᵈ. |
| Theorem 1 | joint_separation | Simultaneous lower bounds for every n ≥ 3200. |
| Theorem 1 | sharp_ratios | Classical-to-quantum ratios divided by log₂ n converge to 1 and 1/2. |
| Section 1 | classical_obstruction | No constant can bound the classical cost by that multiple of adaptive quantum cost. |
| Section 2 | parallel_simulation | Simulation at equal depth with bias penalty q log₂(n+1). |
| Theorem 2 | adaptive_gap | Upper and lower asymptotic bounds on P/Q without a space restriction. |
| Section 5 | bounded_simulation | A circuit with q+1 queries has a parallel simulation with bias divided by (√D)ᵠ. |
| Section 1 | register_attainable | Even the pure register model can realize any Boolean function when n ≥ 1. |
| Theorem 2 | sharp_space | Both the bounded-space and pure-register limits are 1/2. |
| Theorem 3 | tradeoffs | Explicit finite bounds for every d ≥ 10 and every split into r free pairs and s remaining pairs with r + s = d². |

## Model

The bias parameter is twice the advantage. Costs are infima over budgets q + log₂(1/b) for protocols with a positive lower bound b on the signed expectation at every input. The maximum in Theorem 1 is written as a supremum over nonconstant total functions on a finite Boolean cube.

The project uses the real phase-oracle formulation. A free gate preserves inner products on a finite real coordinate space. Each query assigns an active address or inactivity to each coordinate. A batch assigns a whole tuple of addresses. The final observable is an orthogonal involution. Classical trees and both quantum models allow finite probability mixtures with the same depth budget. These models place no restriction on workspace dimension.

Changing from a bit oracle to its answer eigenbasis, appending an address register for a prescribed coordinate-dependent address, and representing complex amplitudes by real and imaginary parts are standard model conventions, not conversion theorems proved in this project. The conversion from an interference signal to one final projective measurement is proved in Interference.lean using the swap on an extra Boolean register.

## Proof choices

Paths.lean and Simulation.lean use ordered query paths, including repetitions, instead of reducing to subsets of odd multiplicity. Orthogonality in a single batch yields the improved coefficient estimate. Flat.lean proves the classical bound directly by a character sum induction on trees.

The triangular witness uses two independent halves of m = d² pairs of truth tables. In each half the left labels update the running sum, and the right labels contribute a phase. The dot product of the two final sums contributes one additional phase. A final Walsh transform on one branch realizes this cross term with bias 2^(-d/2). Prefix recovery and character sums still give flatness. Promise.lean verifies the single randomized linearity check on invalid inputs. Ratios.lean derives both asymptotics by padding.

## Theorem 2

The unrestricted comparison follows from ordered-path sampling in the upper bound. In the lower bound the right tables are arbitrary. Masks.lean and Compression.lean regroup a batch by parity masks on those tables. Schur.lean bounds the weighted row sum separately in each block using the full query cap q. This loses a logarithmic correction in the cost but leaves the leading coefficient unchanged. The separate proof of Theorem 3 below also gives a sharper bound on its own family.

For the bounded-space upper bound, dimension D permits any coordinate labelling, even if a particular address register layout would rule it out. The upper bound therefore applies to the usual D-dimensional circuits. Folding.lean recursively contracts two batches representing the 2q+1-call chain. Reversal.lean handles the other endpoint and proves the precise simulation factor. The reduction of unrestricted complex amplitudes to real ones may double D. Such a constant factor leaves the asymptotic hypothesis on log D unchanged. No complex finite-D simulation theorem is asserted by the code.

For the lower bound pureRegister uses one projective measurement. Active addresses are distinct in each call and there are at most n inactive coordinates. Such states fit in the active and inactive sectors of the standard bit register. Arbitrary free orthogonal operations allow a different routing before each call. The formal model uses these routing conditions directly. The code does not synthesize register permutations. Angles.lean shows that finite budgets exist even for this pure model by synthesizing arbitrary angles with rotations and input-controlled reflections.

The pure witnesses use a different test from Section 6. For each of d directions compare each derivative at x and at the next point in a cyclic permutation of the table. The four calls are permutations of the active addresses. All comparisons pass precisely when the derivative is constant. A separate call tests each origin. The test subspaces are combined coherently using serial calls and disjoint workspace. Their total width, including the computation, fits in n when n ≥ 16 d³ 2ᵈ. The number of queries is 2d² + 4d + 1 and the cost is at most 2d² + 14d. Changing the padding by a polynomial factor in d preserves the leading constant. Sharp.lean proves the same limit for every model between pureRegister and dimension D.

## Theorem 3

Window.indexed d r s is exactly the total function of Section 4. A sum of finite index sets puts the first r pairs before the last s. Lab indexes the r + s left tables and the s required right tables. The last summand in Addr indexes the r unrestricted right tables. The tuple pref contains the consecutive prefix sums, with the last s starting from the sum of the first r increments. Bit 1 denotes sign −1. The input has exactly 2(r + s) 2ᵈ bits.

The target gives the following bounds for k = d². The constants are independent of r, including at the endpoints.

| Cost | Lower bound | Upper bound |
| --- | --- | --- |
| C | kd | kd + 2k + 8d |
| Q | k − 1 | k + 9d |
| P | 2s + rd/2 − 1 | 2k + rd/2 + 8d |

Guess, Sequential and Simultaneous build the three algorithms. The parallel algorithm interferes two states that both learn the required labels. In the first branch a controlled permutation selects the desired addresses. In the other branch all addresses are queried in superposition. WindowUpper removes the promise.

Frequencies counts sparse frequencies by giving each missing block a factor of four. WindowAdaptive uses orthogonal projection on these frequencies. For the parallel lower bound, WindowRank bounds a compressed correlation by Cauchy–Schwarz on the occupied frequencies of one branch and orthogonality on the other. Pairing masks i and j gives separate bounds with factors 2^(q−|i|) and 2^(q−|j|). WindowCharge takes the smaller before applying the weighted square inequality. In each row the factor 2^(−|i|) cancels the bound on the product of one plus the individual block weights. This avoids a cutoff in mask size.

The fixed-partition example in Section 5 is not a target. Finite constants in the auxiliary results may differ from the paper.
