# Alternative determinant and lifting arguments

The boundary matrix has simplices as rows. This transpose convention
keeps the row expansion and Lean's alternating determinant in the same
order. A color on each face groups coordinates with that color. In odd
dimension a face can also be dropped.

## Determinant

Write each row as a sum of P elementary rows. Match negative incidences
arbitrarily to distinct positive ones before collecting repeated faces.
In even dimension this leaves exactly one positive incidence. After
grouping faces each elementary row still has at most one positive and
one negative unit. Every determinant in the multilinear expansion has
absolute value at most one. Indeed, if all row sums vanish so does the
determinant, and otherwise expansion in a row of nonzero sum removes a
single unit. In even dimension the (P−1)^r terms for which every row chose
a matched pair have zero row sums. This gives the improved bound directly.

## Lifting

Choose a nonsingular grouped minor A of maximal order r. Its grouping
detects the full kernel. To see this, suppose a vector in the grouped
kernel has nonzero original boundary at a face t. Give t its own color.
Adding that new column to the old color of t, when it had one, restores
the old columns without changing the new determinant. Use the vector
as the first row combination, followed by the r chosen rows. Expansion
in the first row now gives its boundary at t times det A. By linearity
one original row would already give a nonsingular grouped minor of order
r+1. This contradicts maximality.

If the original boundary of x is divisible by q=p^k, use the adjugate on
the r chosen rows to correct det(A)·x by a vector divisible by q. The
result lies in the grouped kernel, hence in the full kernel. Since
0<|det A|<q, cancel common powers of p and invert the residual scalar
modulo p by Bézout. The proof includes the empty-support and rank-zero
cases, and restricts an arbitrary face set to the finitely many faces
that actually occur.

## Volume comparisons

Reduction of an integral p-adic cycle retains all unit terms. A
nonintegral p-adic term by itself costs at least p. The algebraic lifting
argument gives a cycle whose evaluation is one modulo p. Scaling by the
inverse evaluation in the rationals and p-adic integers gives both
degree-one cycles. For the gap, a cycle cheaper than N+p^(−k) has N unit
terms and all other terms reduce to zero modulo p^(k+1). The same
argument lifts these N terms. Choosing k equal to the floor of the
base-p logarithm in the manuscript gives its stated result.
