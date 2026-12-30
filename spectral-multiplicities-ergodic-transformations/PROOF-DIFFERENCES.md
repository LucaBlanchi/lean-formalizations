# The mixing systems in §3.1

The two existence statements use only a countable additive subgroup of
the circle as input. All files below are in [Proofs/Raj](Proofs/Raj).

## Independent compact sets

The construction proves the needed Rajchman set assertion directly.
At each stage one more integer relation is excluded at a prescribed
separation scale. The points are sampled independently. The density
bound and conditioning on one point control the probability of a near
relation among distinct indices. Simultaneously, concentration controls
all Fourier coefficients up to a polynomial cutoff. Replacing the sample
points by triangular bumps controls the remaining coefficients by a
translation estimate. See Haar through Choice.

Stage through Independent pass to a weak cluster point carried by the
nested compact sets. The summable errors at later stages preserve Fourier
decay in the limit. Approx, Restriction and Pieces prove decay on every
Borel restriction, diffuseness, and the existence of disjoint compact
pieces of positive mass.

## From spectral data to a shift

Law constructs the stationary law on sequences of phases using finite
Gaussian vectors and compactness. Its word moments are exponentials of
minus half the squared norm of the corresponding Fourier polynomial.
The proof works with these phases throughout. It does not need to
identify their shift with the real Gaussian shift in the paper.

The model measure at power q is the sum of the signed convolution powers
pushed forward by multiplication by q, with weights 1/n!, including a
unit atom at zero. Almost surely the underlying points in each tuple
are distinct. Independence excludes coincidences except for permutation.
Charts, Fibers and Descend give measurable functions of the spectral
parameter by taking images of compact exhaustions of closed level sets.

Poisson through Waves identify the Gram matrix of normalized words
with that of the corresponding functions on the spectral side. Density
on both sides yields a unitary, not merely an embedding. Diagonal
intertwines the Koopman action with the character multipliers. Arc and
Atom isolate the constants and prove singularity. Removing the atom
leaves a Rajchman measure. Weighted decay gives mixing on the entire
Hilbert space. Family combines the pieces and proves separation across
systems and positive powers.

The spectral assertions concern actual invariant probabilities and
Koopman operators. The remaining arguments for arbitrary multiplicity
sets still need the group action, density and direct integral steps
listed in the README.

## Uniform partitions

The construction proves the partition estimate directly, without
assuming a product decomposition of a phase shift. Here is the argument
in Triangle, UniformPick and Partitions.

1. Choose a marker set of small positive probability. The negative of
   the waiting time to the next marker, reduced modulo k, gives a phase
   a(x) in {0,…,k−1}. It increments by one modulo k except on a set of
   small measure. Consequently the selected sites −a(x) and n−a(Tⁿx)
   coincide with probability close to max(1−|n|/k,0), uniformly in n.
2. Raise the selected circle coordinate to a large power p. For two
   sites and fixed nontrivial exponents the Fourier moment tends to zero
   uniformly unless the sites coincide and the exponents sum to zero.
   Indeed the real parts of the nonconstant Fourier coefficients of the
   original Rajchman probability stay uniformly away from ±1. The
   resulting lower bound for the norm of the two-letter polynomial
   survives the addition of two fixed words, one translated by n.
   Approximation in L¹ allows the indicators specifying the two sites.
3. Along any sequence of times and powers tending to infinity in the
   power variable, take a subsequence on which the collision probability
   and the joint law converge. The moments identify the limiting law as
   a mixture of the diagonal and independent uniform laws, with diagonal
   weight given by the limiting collision probability. The real part
   of the selected phase has a continuous distribution at each positive
   power. Its quantile intervals give exact equal masses. Changing from
   the limiting cuts to the actual quantiles costs at most the changes
   of the marginal probabilities for the corresponding half-lines.

This proves the partition assertion for the same systems for which the
spectral conjugacies were constructed. It does not show that they are
products of two mixing systems.
