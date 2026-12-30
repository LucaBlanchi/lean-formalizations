# Degree bounds in polynomial calculus

The sixteen comparison targets in Solution are in the RadicalPC namespace.

* `no_bound` proves Theorem 1 in characteristic zero for every d ≥ 2 and every proposed finite bound.
* `sharp` proves Theorem 1 in prime characteristic for every d ≥ 2. A number n bounds the degree after elimination for all finite systems exactly when n ≥ max(d, p⌊d/2⌋).
* `separation` proves both degree statements of Theorem 2 for every m ≥ 3 and every block length in the theorem. Unit indexes a single factor in each squarefree monomial, so the block sums are sums of individual variables.
* `elimination` gives the simulation in §5 for any derivable polynomial, including the final line 1.

* `substitution` and `threshold` prove Theorem 4 including minimality in characteristic zero. The first direction and converse allow arbitrary sets of inputs.
* `square_obstruction` and `square_degree` give Lemma 5 and Proposition 6 for the system of squares and a single affine equation.
* `radical_cost` and `radical_count` prove the degree bounds at the start of §6.

## Proof system

Derives is inductive. Its additive and scalar rules express linear combinations. A variable multiplication checks the actual total degree of the product in Mathlib's ordinary multivariate polynomial ring. A separate flag enables the rule from a square to its root. Bounds on all lines follow in Calculus. Proof trees and finite sequences give the same derivability criterion because repeated uses can be copied without increasing degree. No implicit Boolean reduction is allowed.

Bound quantifies over fields through a parameter K, variable types in Type with a finite instance and finite systems containing every Boolean axiom. Unsatisfiability is redundant once a radical refutation is assumed. The lemma sound proves that a common solution makes all lines vanish. The universal bound formulation avoids extended natural suprema.

## Proof changes

In Frob and Upper, one derives the coefficientwise Frobenius twist from the ordinary p-th power using the Boolean axioms. To go back from the twist of P to P, pick a nonzero coefficient a and set c = a^p/a. The polynomial Q = twist(P) − cP has smaller support and its twist is derivable. Induction recovers Q and then P. This uses no inverse field Frobenius and no perfectness.

For the lower bounds the formal proof uses dual moment functionals instead of choosing a filtered basis. Incidence and Blocks prove the injectivity on each support layer. Columns and Extend solve the transposed system in increasing order of degree. A pair of moments on one block records the scalar and linear coefficients modulo a formal square. Split proves that insertion of one variable in a moment functional decomposes into another such functional plus a shifted one with an extra vanishing condition.

Partition through Variable combine the functionals on disjoint blocks. SquareZero shows that an admissible image has the form (s − 1)q with q supported below the cutoff. The shifted term is admissible by the extra vanishing and the incidence lemma. Family proves the invariant for all ordinary proof lines and rules out the constant 1. Optimum combines the constructions. For the baseline lower bound d one variable raised to degree d suffices. Pairing and Exact give the matching upper bound by descending on the number of unpaired summands.

## Degree-preserving substitution

The type J indexes the summands in one block and T the variables in one monomial. Long is exactly the lower bound of Theorem 4 for positive width. Safe asks that no integer from 1 through ⌊D/t⌋ vanish in the field. The lower degree constraint on D is only needed in the sharpness statement.

BlockDegree specializes a single row to powers and undoes the affine shift to recover the exact degree. Sequence builds a sequence of functionals on Boolean supports. Its k-th term vanishes below degree kt. The transpose of multiplication by the sum of rows sends each term to its predecessor on the allowed supports and kills the first. InsertTower splits insertion of a variable into two sequences. One gains t−1 units of vanishing, enough to pay for one extra original variable. ReadTower through ReadProof combine the sequences across blocks, check the degree at every multiplication, and recover the original polynomial by choosing the initial functional supported on the empty set.

For length below the threshold, Threshold separates the two systems by the input y+1. ShortRows handles singletons by removing pairs for both parities of the number of variables. ShortProducts gives the downward induction on partially occupied blocks. SquareSystem proves the obstruction for the unsubstituted square system by transferring an alleged proof to the hard family. Degree one is handled by evaluation. The converse uses Pairing.

StepCost records the radical conclusions in order. Ordinary derivations between successive steps may use any earlier conclusion repeatedly. Multiplying the last suffix by the last radical conclusion yields an ordinary derivation of that conclusion. Replaying the suffix removes that step. Induction accounts for each listed step once.

## Proof size and static degree

* `pc_size` and `pcr_size` give the exponential lower bounds in Theorem 2. `short_proof` gives the cubic upper bound with an explicit constant.
* `size_simulation` and `size_tradeoff` give the size estimates of §6. The latter is the finite inequality before taking logarithms. For size S and n root inferences it reads 2^⌈m/2⌉ ≤ S (4 + S(2+2S))^n for m ≥ 3. For S ≤ m^a and m ≥ 2^(8a+4), `logarithmic_tradeoff` proves m ≤ 4(2a+3)(⌊log₂ m⌋+1)n. A fixed multiplicative constant in the size bound is absorbed by increasing the integer exponent a by one for sufficiently large m.
* `static_degree` gives the exact degree m+1 of a Nullstellensatz refutation in §6.

Size.Valid uses a list in reverse proof order. Each step may use any earlier lines, including arbitrary linear combinations via the span of those lines. The occurrence of 1 suffices because the proof may end at its first occurrence. Size.cost counts all nonzero monomials with repetitions between lines. Size.Trace records the exact number of radical steps.

Each block of 2m variables is indexed by a pair number and a bit. The last coordinate in Size.Var selects a sign, restricted to positive in PC. PCR includes both signs, their Boolean axioms and the equations identifying negative literals with complements. Choose one free member independently per pair. Fix the partner to zero in PC and to a random bit in PCR. A monomial involving k distinct pairs survives on at most the fraction (1/2)^k or (3/4)^k respectively, by testing one requested literal per pair. Monomials on fewer pairs have reduced degree below k regardless of the number of literals. Reduce proves the Boolean reductions within the degree bound. SizeLower applies the shifted substitution theorem. This also covers odd m.

For size simulation, remove the first root step by treating its conclusion as an additional input for the remaining proof. After recursively converting that proof to PC, multiply it by the added input and then replay it without the multiplier. Expense is bounded by the original support and degree of the root. The PC part before the root is reused to supply its square.

StaticSpace (Lean name `staticSpace`) is the span of input multiples whose multiplier and input degrees sum to at most D. Over a field the sum equals the product degree for nonzero terms. For the upper bound use descending induction on subsets of blocks. For the lower bound the projection onto square-zero coordinates forces the entries of a putative inverse on subsets I to be −|I|!, contradicting vanishing in top degree.
