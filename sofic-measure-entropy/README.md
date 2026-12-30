# The Range of Sofic Measure Entropy

Lean 4 proofs of the matching-marginal lemma, the exact counts, the
colour recovery arguments, permutation expansion, limiting spectral gap
and the passage from exact names to entropy in
[The Range of Sofic Measure Entropy](https://hexagonmath.org/abs/2612.03763v1).
The manuscript and provenance are in [paper/](paper/).

## Statements

The independent comparison targets in [Challenge.lean](Challenge.lean)
are in the namespace `SoficEntropy`. The two existence theorems for
group actions remain outside the scope of this project.

* **matching_marginals (§2).** Given the code parameters in the paper,
  the joint law of coefficients and solutions agrees on sets I,J,K of
  solution, auxiliary and coefficient bits whenever
  max(|I|,|K|) + Δ C |J| < d, where d is the dual distance. The filling
  constant C is rounded up to an integer. The conclusion also gives
  common coordinate sets on which every prescribed record has exactly
  2^r or one completion, according to the coset. Here r is the rank of
  the specified trilinear slice. A linear lower bound on r is needed
  only for a positive limiting rate.
* **completion_count (§3.2).** A single affine system, including the
  second code's checks, records and all copy-layer pairs, has
  2^(r |T|) solutions for any prescribed records. T consists of the
  pairs using type zero. No independence of the given records is needed.
* **class_repair (§§4–5).** Under vertex expansion within each class,
  any proposed labelling is within k times the number of disagreement
  sites of a function of the true colour. k bounds inverse expansion.
* **separated_colours (§4).** With separated frequent class sizes and
  close frequencies, that function fixes every frequent class. There
  is an explicit bound allowing rare classes.
* **coupling_recovery (§5.2).** For colours of common nonatomic law,
  equality of the two limiting endpoint measures forces the colours
  to agree almost surely. The proof allows different coefficients for
  the diffuse terms and uses an integrated square in place of conditional
  expectation. It starts at the equality of measures, after passing
  from clopen rectangles to the product sigma algebra.
* **prefix_entropy (§§4–5).** At a fixed resolution the infima over
  windows of both the upper and lower logarithmic growth rates equal
  d log 2, where d is the limiting density of free bits. This is a
  deterministic implication from explicit finite-stage hypotheses.
  There must be a uniform bound on the alphabet and checks per site.
  For each test window, eventually at least half the exact completions
  are good. For every error tolerance some window forces both colour
  recovery and a small Hamming distance from the prescribed check data.
  The latter bound is on the syndrome, with the true colours substituted.
  The sets of names are indexed by a countable neighbourhood basis.

## Proof map

`Setup` through `Marginals` use rational finite averages, the row
space criterion, a short lift for each frequency, translation of the
coefficient coset and finite Fourier inversion. `Record`, `Radical`
and `Fibres` prove the dimension formula and find recording coordinates.
`Incidence` derives the locality and dual distance properties from the
monomial and support bounds. `Array` and `Blocks` turn these counts into
a full matrix on unrestricted inputs. `Expansion` contains the finite
colour estimates. `Diagonal` and `Recovery` give the measure argument.
`Hamming`, `Count`, `Resolution` and `Models` deduce the rate by a
weighted Hamming ball estimate and a two-parameter squeeze.

## Permutations and entropy

Six further targets are in `SoficEntropy.Permutations`.

* **random_expansion (§3.4).** Among pairs of permutations of n points,
  at most a fraction 9/m fail the exit bound 1/256 if n ≥ m⁴ and m > 0.
  For a j-set with 2j ≤ n, put ℓ = ⌊j/256⌋. Pad its union with a nearby
  image to size j + ℓ, then delete ℓ points. This gives at most
  binom(n,ℓ)² possible images. Packing subsets gives
  binom(n,ℓ)⁸ ≤ binom(n,j). Permutation transport counts each image
  equally often. The proof sums the two-permutation bound over j.
* **fix_permutations (§3.4).** For k uniform pair marginals on one
  finite sample space, sizes ≥ (18k + 1)⁴ and nonnegative loss of mean
  below δ/2, some sample has loss below δ, expands in each coordinate
  and connects every ordered pair by forward edges. The marginals can
  be dependent. The small mean still has to be proved for the model.
* **limit_gap (§3.4).** Equivariant labels on expanding finite models
  converging against continuous functions give a Poincaré inequality
  with constant 1048576 for every real L² function. The proof uses
  finite coarea, a median and density of continuous functions. It assumes
  two continuous measure-preserving maps on a compact normal space
  with weakly regular Borel probability.
* **Names.weak_tests (§1).** For any net of nonempty finite samples,
  convergence of their empirical laws against all real continuous
  functions is equivalent to eventually satisfying each cylinder test.
  The proof approximates a continuous function by constants on a finite
  clopen partition. At a fixed window and depth there are only finitely
  many unions of atoms, so convergence is uniform over these unions.
* **Names.counting_names (§1).** On compact alphabets with nested
  separating clopen prefixes, for genuine finite actions, the entropy
  defined by uniform separation, mean square equivariance and finite
  cylinder tests equals the exact projected name rate in the extended
  reals. Tests control all unions of pattern cylinders on a finite
  window. The upper bound repairs a map from its identity coordinate
  and counts the possible exceptional records by Hamming balls.
  The lower bound uses exactly equivariant maps. We use this cylinder
  definition throughout, without identifying all conventions for entropy.
* **Names.full_rate (§§4–5).** Under `Counts` at each prefix, the full
  entropy is the supremum of the prefix densities times log 2. This
  requires encodings of the stage counts, enough good completions,
  recovery, bounded check costs and convergence of the densities.

The existence of the initial codes in Appendix A, local-law concentration
of the random permutation models, extraction of limiting
actions, verification of the model hypotheses for those actions and
relabeling argument of §6 are not formalized.

## Verification

Run `lake build` and `lake env lean CheckAxioms.lean` from this directory.
Only the independent Challenge statements have proof placeholders.
Solution imports the proofs without importing Challenge. For external
comparison use the repository instructions with this comparator.json.
