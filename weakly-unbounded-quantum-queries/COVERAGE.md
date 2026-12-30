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
| Section 2 | parallel_simulation | Cost inequality P ≤ (1 + log₂(n+1))Q. |
| Section 2 | same_depth | Equal-depth simulation of the entire signal with scaling factor (n+1)⁻ᑫ. |
| Theorem 2 | variable_depth | Sharp limit for a mixture of circuits with individual depths at most q. |
| Theorem 2 | adaptive_gap | Upper and lower asymptotic bounds on P/Q without a space restriction. |
| Section 5 | bounded_simulation | A circuit with q+1 queries has a parallel simulation with bias divided by (√D)ᵠ. |
| Section 1 | register_attainable | Even the pure register model can realize any Boolean function when n ≥ 1. |
| Theorem 2 | sharp_space | Both the bounded-space and pure-register limits are 1/2. |
| Theorem 3 | tradeoffs | Explicit finite bounds for every d ≥ 10 and every split into r free pairs and s remaining pairs with r + s = d². |
| Section 1 | answer_basis | One involutory unitary diagonalizes every bit oracle. |
| Section 1 | projective_law | The two eigencomponents sum to the state and have squared norms (1 ± p)/2. |
| Section 1 | complex_models | Identical adaptive and parallel signals over real and complex amplitudes with unrestricted space. Dimension inclusions in both directions. |
| Section 1 | physical_models | Both unrestricted models equal the complex models with explicit register layouts for nonempty address sets. |
| Section 5 | complex_simulation | Exact complex simulation factor (√D)ᵠ for q+1 queries. |
| Sections 5–6 | register_compilation | Routed real protocols compile on a single fixed complex register without ancillary space. |
| Theorem 2 | complex_sharp_space | Limit 1/2 for the bare complex register and every intermediate model up to complex dimension D. |
| Theorem 2 | physical_sharp_space | Limit 1/2 for both pure and mixed complex protocols with explicit work registers and total dimension at most D. |
| Section 5 | fixed_partition | A Walsh-chain witness, its Fourier expansion, the lower bound for separated batches, and the even-length parallel construction. |
| Section 4 | tradeoff_curve | With r = ⌊λd⌋ and λ ≥ 0, P/Q tends to 2 + λ/2 and C/(Q log₂ n) tends to 1. |

## Model

The bias parameter is twice the advantage. Costs are infima over budgets q + log₂(1/b) for protocols with a positive lower bound b on the signed expectation at every input. The maximum in Theorem 1 is written as a supremum over nonconstant total functions on a finite Boolean cube.

The core proofs use finite real phase-query circuits. Each coordinate has an active address or is idle. A batch supplies a tuple of these labels per coordinate. Classical trees and unrestricted quantum models allow finite probability mixtures at a common depth. Interference.lean implements the overlap by a final swap measurement on an extra Boolean register.

ComplexModels.lean uses complex-linear gates preserving the real part of the Hermitian product. This determines the imaginary part by multiplication by i. BitOracle.lean constructs the answer Hadamard, proves its action on the bit oracle, and decomposes a state into the two eigencomponents of a unitary involution. Realification.lean splits real and imaginary parts and transports gates, states and the signed expectation at every input. The inverse inclusion extends real matrices complex-linearly. Equality of models therefore preserves all feasible biases and both unrestricted costs.

The components of a mixture in physical_sharp_space all have depth q. In variable_depth each component may have its own depth k ≤ q. For the upper bound only, pass to complexDimension and pad each component with q−k queries with all addresses inactive. This preserves its entire signal and dimension. The lower bound uses the bare register, which is already allowed.

Layout.lean implements coordinate labels by permutations and zero padding. For adaptive circuits the oracle acts on a fixed answer and address pair, tensored with the identity on the work coordinates. For a batch there are q pairs. Both layout equivalences assume a nonempty address set, so that each idle label can use a dummy address. Circuits are finite pure runs followed by one binary projective measurement, or finite mixtures where specified. The manuscript's convention of counting coherent purification of any internal classical control is built into this choice of runs. No separate model of intermediate measurements is used.

## Proof choices

Paths.lean and Simulation.lean use ordered query paths, including repetitions, instead of reducing to subsets of odd multiplicity. Orthogonality in a single batch yields the improved coefficient estimate. Flat.lean proves the classical bound directly by a character sum induction on trees.

The triangular witness uses two independent halves of m = d² pairs of truth tables. In each half the left labels update the running sum, and the right labels contribute a phase. The dot product of the two final sums contributes one additional phase. A final Walsh transform on one branch realizes this cross term with bias 2^(-d/2). Prefix recovery and character sums still give flatness. Promise.lean verifies the single randomized linearity check on invalid inputs. Ratios.lean derives both asymptotics by padding.

## Theorem 2

The unrestricted comparison follows from ordered-path sampling in the upper bound. In the lower bound the right tables are arbitrary. Masks.lean and Compression.lean regroup a batch by parity masks on those tables. Schur.lean bounds the weighted row sum separately in each block using the full query cap q. This loses a logarithmic correction in the cost but leaves the leading coefficient unchanged. The separate proof of Theorem 3 below also gives a sharper bound on its own family.

For the bounded-space upper bound, dimension D permits arbitrary coordinate labellings. Folding.lean and Reversal.lean prove the real simulation. ComplexTensor.lean, ComplexFolding.lean and ComplexSpace.lean prove the exact complex bound by folding a 2q+1-call chain with a bilinear contraction, then conjugating one tensor factor for the final overlap. Only the resulting unrestricted batches are realified. The separate asymptotic proof in ComplexLimits.lean allows dimension 2D and proves the logarithmic limit is unchanged.

For the lower bound pureRegister uses one projective measurement. Active addresses are distinct in each call and there are at most n inactive coordinates. FixedRegister.lean embeds the active coordinates at their prescribed addresses and injects the idle coordinates into the other sector. Each embedding extends to a permutation after zero padding. The resulting complex circuit uses the same fixed oracle at every step on exactly 2n coordinates. Layout.lean also gives the embedding with a singleton work register. Angles.lean constructs finite budgets even for the pure model by synthesizing arbitrary angles with rotations and input-controlled reflections.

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

TradeoffLimits.lean sets r = ⌊λd⌋, proves r ≤ d² eventually, and squeezes C/d³, Q/d² and P/d² between explicit bounds with errors at most a constant depending on λ divided by d. The input cardinality is 2d² 2ᵈ. Finite constants in the auxiliary results may differ from the paper.

## Fixed partition in Section 5

The model fixedPartition permits mixtures and a complex-linear contraction between two batches, each seeing only its own half of the variables. FixedPartition.lean bounds the pairing with a separable test by one whenever each one-sided test has modulus at most one on query characters. WalshChain.lean constructs the chains for N = 2ᵈ. PartitionLoss.lean shows that the Nᵠ choices of one address per table yield distinct characters, and uses the signs of their coefficients as the test. The resulting lower bound N^(q−1) holds even for separated batches of arbitrary depth. It exceeds (√(2qN))^(q−1) when q ≥ 2 and N > 2q.

ChainAlgorithms.lean realizes the product adaptively with q calls by attaching constant endpoint vectors to the two branches. For q = 2(k+1), splitting each chain at its midpoint and tensoring the two parallel simulations gives loss Nᵏ. Thus the obstruction applies only to the prescribed grouping of inputs.
