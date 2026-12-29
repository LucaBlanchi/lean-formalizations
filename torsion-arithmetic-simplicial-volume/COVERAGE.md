# Statement map

All targets belong to the namespace BoundaryMinors in module Solution.
Numbering follows the 14-page [snapshot](paper/main.tex).

| Manuscript | Target | Scope |
|---|---|---|
| Section 4, incidence minors | `unit_bound` | Matrices with at most one positive and one negative unit per row have determinant of absolute value at most one. |
| Proposition 6.1, determinant bound | `minor_bound` | For a compressed minor of positive order r the bound is P^r−J^r. Odd dimension uses J=0 and permits deletion of faces. Even dimension uses J=P−1 and retains all faces by grouping. |
| Proposition 6.1 and subsequent gap, algebraic lifting | `lift_mod_prime` | An integer combination of simplices with every boundary coefficient divisible by p^k lifts modulo p to an exact integer cycle if p^k exceeds the threshold. Faces may form an infinite set. |
| Proposition 6.1, alternating boundary | `alternating_structure` | Arbitrary face maps with n+1 alternating incidences satisfy the algebraic assumptions. No nondegeneracy or distinctness constraint is imposed. |
| Proposition 6.1, both thresholds | `singular_thresholds` | For degree-one singular cycles and dimension at least two the rational minimum bounds all three quantities below for p greater than D(V−1). For p greater than D(N) both p-adic minima are attained at N, at least V. |
| Paragraph following Proposition 6.1 | `singular_gap` | For any k with p^(k+1)>D(N), the mod-p size lifts to p-adic integers or every p-adic integral cycle costs at least N+p^(−k). The latter lower bound also holds over the field if it does not exceed p. |

The formal dimension is n+1, the domain of a simplex has n+2 vertices.
Each chain uses an arbitrary small finite index type with one continuous
map and one coefficient per index. Duplicates and zero coefficients are
allowed. Combining repeated terms does not increase mass or support.
Least requests existence at the stated size and minimality for all such
families. Lower quantifies over each cycle individually, avoiding any choice
of convention about the infimum of an empty set. Optimum adds attainment.

The orientation test is an arbitrary function on top-dimensional singular
simplices with values in the integers, extended by linearity in the ring
of coefficients. On a closed connected oriented manifold one uses a
representative of the integral top cohomology generator evaluating to one
on the fundamental class. The standard identification of degree-one cycles
with representatives of the fundamental class over the indicated rings is
outside this formalization. No closed-manifold or duality theorem is
assumed inside Lean.

The other results of the manuscript, including the geometric realization
of sets of exceptional primes and the auxiliary computations in the
appendix, are outside this project. The snapshot contains the manuscript
alone. Its ancillary Python code is not an input to the formalized proof.
