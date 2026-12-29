# Coverage

The statement numbers follow [paper/main.tex](paper/main.tex), an eleven-page
manuscript. The targets in module Solution all use the namespace CyclicBar.
Each statement is unconditional in the indicated algebraic model.

| Paper | Target | Scope |
|---|---|---|
| Theorem 1, projective formula mod two | `even_minimum`, `odd_minimum` | Exact minimum list lengths for the group of order two in every positive degree, tested by carry and parity. |
| Theorem 1, lens formula mod two and Section 3 | `lens_minimum` | Exact minimum for each positive multiple m of four in degree 2k+3, including explicit cycles. |
| Theorem 1, projective integral formula | `integral_minimum` | Minimum sum of absolute integer coefficients for cycles of odd detection, with integral representatives in every odd degree. |
| Theorem 1, projective 2-adic formula | `two_adic_minimum` | Minimum sum of 2-adic norms with coefficients in the 2-adic integers, in every odd degree. |
| Theorem 1, 2-adic lower bound | `two_adic_lens_bound` | Every detected cycle with 2-adic integer coefficients has mass at least 2^(k+2) in degree 2k+3 when eight divides m. |
| Lemma 5 and Appendix, precision four | `precision_bound` | The mod-four cost with weights 0,2,1,2 on residues 0,1,2,3 is at least 8·2^k in degree 2k+3. This includes the weighted cap argument. |
| Lemma 11 | `three_word_classification` | Three detected mod-two words have, up to order, the specified pattern with a common nonzero element of order two. |

For the lens-space statements the formal index k starts at zero and the
paper's index equals k+1. For the projective formula in positive even degree
the index is shifted in the same way. All lengths are taken before collection
of terms, allowing repeated words and zero coefficients. Cancellation only
helps a minimizer. The lower bounds apply to every list including collected
lists. The upper bounds exhibit explicit lists.

The project does not define projective space or lens spaces, construct the
map from singular simplices to words, or prove that the carry and parity
test detects the relevant fundamental class. A representative with odd
evaluation in the bar complex need not lift to an integral fundamental
cycle. The paper's geometric construction for the integral upper bound is
separate. Neither the rational 2-adic comparison nor the general prime,
growth and product results are claimed.
