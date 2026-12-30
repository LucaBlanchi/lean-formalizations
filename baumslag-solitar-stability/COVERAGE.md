# Correspondence with the paper

All targets belong to BSStability. The exponent is an integer with absolute value Q at least two.

* Theorem 1. `logarithmic` gives the liminf inequality as eventual lower bounds for every smaller real constant, so it remains meaningful even for an infinite liminf. The supremum is taken over lower bounds valid for all exact corrections of an individual pair. This has the same supremum as the paper's minima, since the finite set of corrections contains the identity pair. `noPolynomial` quantifies over every real positive exponent and every constant for this presentation.
* Section 2. `witness` provides a different finite example for every even n at least four. Clock, Carry, Disagree and Local give the permutations and point counts. Hamming and Correction prove the repair inequality. Scale and Lower choose the size.
* Theorem 2. `comparison` proves W ≤ SR, and `optimal` proves the exact limit of W times log(1/δ). Words are lists on the four generators and inverses, with adjacent inverses excluded. Nullity means evaluating to one in every group satisfying the relation, the universal property formulation. The supremum uses all such nonempty words, all nonempty finite sets, and normalized Hamming distance.

## Alternative proofs

Take q integer of abs Q≥2, n≥4 even, N=Q^n−1. Use (x,s) in ZMod N × (ZMod n → Fin Q → ZMod 3). A increments x. T multiplies x by q and shifts s (read at i+1) adding at i=0 the indicator of the lowest base-Q digit of the NEW x. Since q^n=1 mod N, T is a permutation. T A and A^q T differ only where adding q to qx wraps around N, ≤ Q/N. Negative q allowed. After n iterations x returns, and s(0) gains the indicator of the digit x.val % Q. B=T^n A T^−n increments x and adds at s(0) the difference of consecutive digit indicators. Thus BA and AB always disagree: equality would require three consecutive indicators equal modulo 3 by inspecting the middle digit. No three consecutive cyclic digits are equal even across the seam. No amplification, both signs.

For the upper bound, Walk and Affine rotate a null word at minimum height and parse it by joining excursions and wrapping them in an up and down step. Rational translations and dilations show that the total exponent is zero. Budget bounds each subexpression exponent by m Q^⌊m/2⌋ from inside and by (L−m) Q^⌊(L−m)/2⌋ from outside for total length L and sublength m. Taking the smaller gives at most L Q^⌊L/4⌋. Each wrap costs at most this times the defect. Rate absorbs the polynomial factor in the resulting error bound using exponential decay.

This proof does not establish the sharper filling area lemma. No claim is made for changes of presentation, flexible stability, property testing, or qualitative Hilbert–Schmidt stability.

## Rank and Schatten metrics

* `rankLogarithmic` quantifies over all fields and all exact corrections in the group of units of the matrix algebra. For every b < log(Q)/8 and all sufficiently small positive δ it produces matrices of normalized rank defect at most δ for which every correction has total cost at least b/log(1/δ). The upper bound on rank counts nonzero columns. For the lower bound choose a basis among the columns of the difference of the two permutation matrices. Each moved coordinate occurs in the support of a basis column and each such column covers at most two coordinates.
* `schattenLogarithmic` has the same quantifiers for complex unitaries, with b < log(Q)/(4p) for each real p ≥ 1. The definition uses the p-mean of the square roots of the eigenvalues of the Gram matrix. At most rank-many singular values are nonzero and each is at most two. Apply the permutation example at Hamming defect (δ/2)^p. For the repair estimate, telescope in the supremum of |tr(U(A−B))|/N over unitaries U. This dominates Hamming distance on permutations by taking the inverse permutation as U. In an eigenbasis of the Gram matrix each diagonal entry is bounded by the corresponding column norm. The resulting average of singular values is bounded by the p-mean.

These constants give lower bounds. The optimality assertion of Theorem 2 concerns only the permutation word test.
