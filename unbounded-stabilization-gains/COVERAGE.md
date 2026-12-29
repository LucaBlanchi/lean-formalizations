# Statement map

The [manuscript](paper/main.tex) fixes the numbering. All seven targets are in the ChainLengths namespace of [Solution.lean](Solution.lean). The convention for logarithms is base two throughout.

| Paper | Target | Scope |
| --- | --- | --- |
| Section 1 | increasing_minimum | Equivalence of the minimum over arbitrary schedules and strictly increasing addition chains. |
| Section 1 | stable_minimum | Every shifted length dominates the stable length plus the shift. Equality holds for some shift. |
| Section 2 | product_schedules | Both upper bounds by explicit chains for every product of the designated factors, including any number of binary binomials. |
| Theorem 8 | shell_counts | Upper bound on the stable count for all positive N and s. Ordinary count bounded by stable count. Matching lower bound with a constant depending on η throughout the stated range. |
| Section 8, before Corollary 10 | logarithmic_asymptotics | Uniform relative bounds for both logarithms for every positive s, including s greater than N. |
| Corollary 10 | typical | Exceptional set of size at most 2^(N − N/(4 log N)). Both length bounds hold outside it for N ≥ 2^513. The constants 228 and 10 can be replaced by a single larger constant. |
| Corollary 10 | exact_distribution | For each length, the support lies in the finite set used for counting. The two logarithmic bounds hold with constants 10 and 229 for r ≥ 2^513. |

A schedule is a sequence starting at 1 whose entries through index r use only previous sums. Its unrestricted tail is irrelevant. Every positive n is reachable. The proof sorts and removes redundant entries when an increasing chain is required. The natural subtraction used in the stable minimum loses nothing at positive n. The exact-length count includes only positive integers, and excludes no positive representative by the support bound.

## How the proofs differ

**Product schedules.** Factors uses the four natural gaps P = p−1, Q = q−1, R = r−p−q+1, T = t−q−r+1. Thus m₀ = 2P+2Q+R+T+1 and the shift r−p equals Q+R. The displayed definition of factor evaluates U in Horner form, with 2^P+1 inserted twice. Expanding gives the eight terms with relative positions 0, p, q, p+q−1, r, q+r−1, t, p+t−1. The second schedule computes the shifted factor through two saved additions A and B. Reaches.product scales the entire second schedule by the first endpoint. The bounds hold with the explicit exponent sum m even without separation. No claim is made that the binary logarithm always has floor m without the paper’s hypotheses.

**Counting upper bound.** Ranks, Profile and Trace separate the doubling clock from the additions. Budget and Windows control the growth classes. Coding through Pack give an injective code with a uniform bit budget. Gaps of the doubling clock are clipped at a fixed width W = 16N. Each bucket is quantized at a resolution determined by occupancy in the bucket and its neighbors. The payload translates possible lags by cumulative mesh errors, separating adjacent source ranks. Slow additions are stored in sorted order by the first source. Comparing two chains directly replaces the paper’s greedy decoder. A prefix pigeonhole argument provides matched additions straddling a given rank. Induction bounds the difference of the two normalized values at rank i by 2^(i+B−W), where B counts additions. The final rounding comparison forces equality of the integer endpoints. Count supplies the upper estimate with C = 2^225 for N ≥ 2^512 and handles smaller N separately.

**Lower bound.** Odd, Families, Phase, Seed, Tree and Lower give a single proof across the full subcritical range. The proof does not assume the external result of De Koninck, Doyon and Verreault. Each phase maintains a dictionary with distinct odd suffixes. Greedy choice of fresh source and gap pairs replaces ordering prescribed multiplicities. An extra shift protects the input at the beginning of each phase. Equality of endpoints forces equality of protected odd prefixes. The final padding is injective on odd parts. The initial dictionary is computed directly using successive odd integers. A geometric reduction of the dictionary size and gap budget charges its cost to the absolute factor per step.

**Consequences.** Digits verifies the base expansion upper bound. Exact counts odd doubling orbits and decomposes the upper count into shells. Scales and Typical make all error constants explicit. Uniform proves the logarithmic assertion using the lower count at a truncated excess. These arguments use no auxiliary finite enumerations.

No further coverage is claimed beyond these targets, in particular the isolated-factor argument, the enumeration, or the main construction of large stabilization gains. This verification also does not target individual intermediate lemmas that the alternate proofs bypass.
