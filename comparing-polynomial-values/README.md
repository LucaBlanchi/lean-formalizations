# Addition–Multiplication Chains for Polynomial Values and Powers

[Hexagon 2612.10533v1](https://hexagonmath.org/abs/2612.10533v1)

Lean 4 proofs for the manuscript in [paper/main.tex](paper/main.tex).
Numbering refers to that file. [paper/snapshot.json](paper/snapshot.json)
records its origin and hash.

## Scope

The chain starts with one at index zero. Each later register is the sum
or product of two earlier registers, with repetition permitted. A joint
chain can use an output at any index up to its last register. Every
positive input has a chain. Only positive inputs are compared, and the asymptotic statements concern eventually positive polynomial values.

The public statements are in [Challenge.lean](Challenge.lean), with proofs
in [Solution.lean](Solution.lean) and [Proofs](Proofs). All names below
are in the namespace `PolyPowers`.

| Manuscript | Lean | Coverage |
| --- | --- | --- |
| Theorem 1.1 | `power_order`, `eventual_power_gaps` | Both assertions. Arbitrary residues, eventual exact gaps and a monic polynomial. Repetitions are allowed. |
| Theorem 1.2 | `polynomial_comparison` | All three statements for nonconstant integer polynomials with positive leading coefficients. |
| Proposition 2.2 | `family_stabilization` | Eventual constant offset for joint chains of monic nonconstant polynomials with nonnegative integral coefficients. |
| Theorem 4.1 | `exponent_semigroup`, `monic_exponent_semigroup` | Every numerical semigroup. Monic with positive linear coefficient if the coefficient modulus is one. |
| Corollary 5.1 | `joint_power_comparison`, `joint_power_rate`, `joint_power_cutoff` | Equivalence and the lower rate, with explicit constant 1/16384 for all sufficiently large real cutoffs. |
| Monic test for Corollary 5.1 | `monic_test_count` | Uniform finite bound on the number of cheap heights for a monic polynomial with a negative coefficient. |
| §5, partial orders | `poset_orders` | One assignment for every ordered sublist. Full enumerations are the usual linear extensions. |
| §5, several bases | `vector_order`, `eventual_vector_gaps` | Both directions, independent residues, and eventual equality on one common tower with a monic polynomial for each base. |
| Theorem 6.1 | `rational_function_comparison`, `monic_comparison` | Both equivalences for every nonconstant rational function with infinitely many positive integer values on positive arguments. Also an independent monic case. |
| Theorem 6.2 | `universal_intervals`, `logarithmic_intervals` | All finite families of rational polynomials. One chain works on the full interval for arbitrary prescribed widths and savings, in particular with both constants equal to one. |
| Theorem 6.2, auxiliary version | `joint_intervals` | For any finite family of integral polynomials of degree at least two with positive leading coefficients, one chain computes the whole family across any prescribed fixed interval width with unbounded saving over every argument. |

The initial segment of length m of a function on naturals represents
a list. Thus the gap at index j compares the cost of the new output
to the joint cost of exactly the j preceding ones. The comparison of
monomials uses the additive closure in the natural coordinate space.
The unrestricted growth in the several-bases result follows from the
explicit lower bound by the tower in `eventual_vector_gaps`.
A polynomial input is cast from integers to naturals using `toNat`.
Its eventual positivity is proved wherever a length bound uses that cast.

For Theorem 1.2, `PrimitivePart` says that no prime divides all
positive-degree coefficients. For Theorem 6.1 the fraction A/B is
represented by two rational polynomials. `Value` excludes every zero
of B and `ManyValues` requires arbitrarily large arguments. The
identity of rational functions is expressed by cross multiplication.
Using a pair with a common factor only removes finitely many arguments
and makes no difference to either equivalence.

The quantitative coefficient estimates, lower rates in
Theorem 6.1 and typical-cost estimates are outside the scope. For
Theorem 6.2, the starts are independent of the family. The index t is
free as in the theorem statement. We do not obtain the location bound
of the manuscript construction, where log log of the start is t + O(1).
The auxiliary integral result instead uses a single monic parametrization
that can depend on the family and width and is independent of the saving.

## Proof map and differences

### Realizing the exponent semigroup

* `Base`, `Test`, `Tensor` and the amplification lemmas use only integer
  weights. To separate a generator a from a forbidden b greater than a,
  truncate the geometric inverse of the a-th power at a negative
  coefficient of the (b−a)-th power. This produces a test polynomial
  whose product with the a-th power is nonnegative up to that degree
  and whose product with the b-th power fails there. For b smaller than
  a the linear term suffices. Extending the test to negative indices
  gives a simultaneous inequality for every translate.
* Center the test for each generator at the weight of the b-th power.
  On an n-fold product the second moment of the sum of the centered
  tests grows only linearly under that weight after normalization.
  Under the corresponding translated generator the squared mean grows
  at least quadratically. The proof sums squares over the generators,
  clears denominators and subtracts a multiple of the indicator of a
  finite box. The finite signed mask can be encoded in one variable
  by spacing the digits far enough apart.
* `Layer` inserts the mask without affecting any earlier failure.
  `Tail` and `Complete` keep the prescribed coefficients below m,
  insert H to the power i at indices m through 2m−1, and set the
  coefficient at 2m to one. In the middle range one summand has full
  weight, while every negative summand loses a factor of H. In the
  remaining high degrees every summand is nonnegative. Choosing m at
  least as large as every generator gives **monic** completion.
  `Semigroup` iterates through all gaps. Scaling the variable by q
  gives the separate assertion on divisibility.

### Preserving gaps across successive scales

The proof changes the construction in §5 to keep each new polynomial
monic. This avoids applying a nonmonic coefficient estimate.

* `Align` gives two cuts in a short chain. The second keeps
  the remaining length bounded in terms of the tested overhead alone.
  `Retain` then recovers the previous constant by reducing the suffix
  modulo a power of two. This qualitative estimate is weaker than
  Proposition 2.3 but suffices for arbitrary fixed gaps. `Pump` and
  `Family` let every output use the same cut, even if it is not the last
  register. Replaying all outputs proves stabilization of joint cost.
* For a previous base x and monic separator W with constant one, the
  new polynomial is **(x + v X^L + X^(2L)) W(X)**. A sufficiently large
  L preserves the required negative coefficient in the low degrees.
  The constant recovers x. The problem is to compute all other terms
  cheaply despite x itself being expensive.
* `Easy` interprets cheap families as a subsemiring using a common
  tower of available registers. `Stock` also tracks cheap expressions
  for x^j−1 at all sufficiently high powers. `Filler` and `Stock`
  construct v so that the mixed terms of the lifted powers are cheap.
  The potentially expensive terms without v are paired with terms
  containing v squared. The resulting bounds hold uniformly before any
  scale is chosen. `Scales` and `Many` use induction with an arbitrary
  function of the previous budget as the required saving.
* `Vector` encodes a finite list of exponent vectors in one integer
  coordinate without introducing additive obstructions. `Residue`,
  `Cargo` and the remaining coordinate modules preserve the desired
  residues using separate monic factors at each stage. The final
  step is common to all targets. `Several` and `Scalar` combine these
  constructions with joint stabilization and prove both converses.
  `Poset` implements the prime assignment of §5.

### Quantitative separation of powers

The proof of Corollary 5.1 uses only elementary real inequalities. Its
finite estimate counts exceptional heights. Unlike Lemma 2.1 of the
manuscript, it does not exclude every single sufficiently large height
at overhead proportional to log t / log log t.

* `Records`, `Skeleton` and `Circuit` sort the chain and retain only
  nonsquaring operations in a finite description. At height t with
  length t+C, there are at most 6(C+1)+1 such operations. A square
  preserves the normalized logarithm xᵢ = log₂(aᵢ)/2ⁱ. An operand from
  register j contributes xⱼ/2^(i−j). For each retained operation record
  its two operand indices in the compressed list, its kind and three
  numerical parameters, the two differences i−j and the index i.
* `Entropy` gives supporting linear functionals for a normalized sum.
  The third coordinate is 2^(−i), and setting this coordinate to zero
  replaces the sum by the maximum. Setting either operand coordinate
  to zero replaces that integer by one. `ReplayMask` checks that all
  projections are still integers.
* `Profiles` and `Counting` group equal descriptions, then repeatedly
  restrict to a large fibre if a numerical parameter takes a popular
  value. Otherwise choose a test in which every unfixed parameter
  exceeds the corresponding parameter of some witness by a specified
  margin. There are at most three witnesses per operation, plus one.
  `Blend` and `CompareCircuit` bound the normalized output of the test
  by the average of its projection and the mean of the witnesses.
  A nonzero normalized operand is bounded below by 2^(−C−1), so a
  single witness absorbs a suppressed coordinate.
* `Separation` and `Coupled` compare against a still earlier profile.
  The projection has the same normalized value at both heights and
  is at most the test. The later errors are smaller than the grid
  spacing between distinct earlier integers on the log scale. Hence the
  projection gives the exact leading power of two. Past the earlier
  height plus C the projected chain uses products and copies alone.
* `Borrow` and `Quantitative` extract a long run ending at a power
  of two. A negative coefficient forces a long block of ones in the
  binary expansion, impossible for the positive suffix with small
  coefficient sum. No common grid is required for these two expansions.
  For weight W equal to the sum of absolute coefficients, at most
  (64(C+2))^(768(C+2)) heights t ≥ 2W+4 can have length at most t+C.
* `Size`, `LogRate` and `PowerRate` use the monic semigroup separator.
  For every sufficiently large B there is an argument at most
  T indexed by (4096B)^(4096B) with excess greater than B. Interpolation
  between adjacent cutoffs yields the claimed rate. The maximum is
  stated by giving a witness at or below each real cutoff.

### Polynomial comparison

* The general substitution test requires nonmonic values, possibly with
  a denominator. The qualitative argument uses the eventual upper bound
  at selected scales. `Mantissa` and `Resonance` sample length budgets
  of the form floor(τ 2^s). Choose τ greater than two outside the
  countable set of scaled differences of normalized logarithms of
  integers. As in the monic proof, pass to limiting register scales
  and project the chain to its integer shadow.
* `Record`, `Tight` and `Early` control the logarithmic error at
  register i, magnified by 2^(r−i) for the remaining budget. A sum
  contributing a bounded error bounded away from zero would force
  the two operand logarithms to differ by r−i up to a bounded
  additive error. The choice of τ excludes this resonance. Products
  propagate small errors. `Anchor` and `Soft` give a quiet cut with
  arbitrarily small magnified error before the end of the chain.
* `Ordinary` and `Rounding` replay the suffix as a polynomial with
  natural coefficients. After clearing the denominator, evaluation at
  the shadow cut rounds to the required leading multiple of the
  tower power. Any increase at the cut would overshoot. In
  `OrdinaryPump`, `recover_denominator` proves that arbitrarily
  late tests succeed in recovering nonnegative coefficients divisible
  by the specified denominator. This works even for a varying integer
  numerator of bounded weight with fixed positive degree and leading
  coefficient, provided **all** sufficiently late values have bounded
  overhead. It does not assert recovery on arbitrary subsequences.
* `Initial`, `Dilation` and `Inverse` construct finite inverse jets
  by coefficient recursion and turn them into admissible polynomial
  substitutions. `Differential`, `Translate` and `Residual` implement
  the derivative test by polynomial congruences. After subtracting
  powers of g to leave a residual of degree not divisible by the
  degree of g, two successive sufficiently high derivatives with
  respect to g have opposite leading signs. This contradicts the
  substitution test. `Descent` and `Comparison` give the integral
  refinement by prime reduction and the positive refinement at zero.
* `Denominator`, `Progression`, `Forward`, `Backward` and
  `RationalValues` prove the rational criteria. An infinite set of
  integer values rules out a nonzero proper remainder. For the forward
  comparison use bounded shifts reaching a fixed residue class, then
  undo the translation. For the reverse comparison a polynomial of
  degree at least two is impossible by Theorem 1.2 on an integral
  progression. Apply the forward criterion to the affine inverse.

### Intervals

`Quartic` checks the coefficients of the square and cube explicitly.
`Dilate` replaces multiplication by a scalar with dilation of the roots,
preserving monicity. In coefficient i of a degree d polynomial composed
with the dilated quartic, the degree d term has scaling exponent 4d−i.
All other nonzero terms have smaller exponent. `Interval` applies this
argument simultaneously to all translates of the finite family, then
uses the negative quadratic coefficient of each shifted argument.
`Evaluation` supplements this with direct Horner evaluation and the
linear case of the reverse comparison.

`RationalInterval` clears one denominator D for the whole family. For
each polynomial f and shift r, if f(Ds+r) is ever a natural number,
translate the integral polynomial obtained on the progression through
that witness back by s. This gives an integral polynomial for f(DX+r).
Empty classes require no output. Apply the same quartic dilation to all
these polynomials. In `Universal`, the shifts of the argument now have
common leading coefficient D and negative quadratic coefficient. If at
every sufficiently late tower height some shift is cheap, choose one
such shift at each height and apply `recover_denominator` to this varying
polynomial. This contradicts the negative coefficient.

Enumerate the rational polynomials and use the first t+1 at stage t.
Take a sufficiently late tower height for the prescribed width, saving
and lower bound on the start. Every fixed finite family is eventually
included. A chain witnessing all positive integral values on the entire
interval also witnesses the pointwise bounds, even if some output sets
are empty. With shifts 0 through t, the interval has t+1 terms. The
binary log ratio is at most t for t ≥ 4, so the same interval also
qualifies as the required subinterval.

## Shared foundations and checks

The proof adapts the local companion development
[`squaring-and-subtraction`](https://github.com/LucaBlanchi/lean-formalizations/tree/12b82d858d56bb791b02099b0ead897123668549/squaring-and-subtraction) by the same
author, based on [Addition–Multiplication Chains for Integers and Their
Squares](https://hexagonmath.org/abs/2612.08738v2). The shared modules
include Definitions, Chain, Bound, Dyadic, Sum, Compression, Projection,
Shadow, Quiet, Thin, Constant, Recover, Align, Positive, Stretch and Pump.
The imports and selected lemmas have been adapted for this standalone
project. No sibling directory is needed to compile it.

Use the toolchain and dependencies pinned here.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

The audit traverses the proof modules and checks every comparison target.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
The deliberate placeholders are confined to the independent challenge.
The local checks are distinct from running Comparator in the Linux
submission environment. No registry status or human review is claimed.
