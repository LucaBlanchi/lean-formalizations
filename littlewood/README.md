# Irreducibility of random Littlewood polynomials

[Preprint](https://lucablanchi.it/ai-math/irreducibility-random-littlewood-polynomials.html) · [Source revision](https://github.com/LucaBlanchi/lucablanchi.it/blob/a6118fdf9db9d2b44f2d2faed93d311bbc5f5d55/src/content/ai-math/irreducibility-random-littlewood-polynomials.typ) · [Formal statements](Challenge.lean) · [Proofs](Solution.lean) · [Proof map](STATEMENTS.md)

A monic polynomial of degree *n* has *n* independent fair signs below its leading term. All factorizations in the irreducibility statements are over the rationals. The number of coefficients is *N = n + 1*.

## Statements checked by Comparator

The namespace is `Littlewood`. Each declaration is closed, with no supplied mathematical hypotheses. The challenge imports only Mathlib. Its five intentional `sorry` placeholders specify the goals. The solution declares the same statements independently and imports the proofs.

| Declaration | Mathematical content |
| --- | --- |
| `noncyclotomic_part` | Theorem 1.1. Outside an exceptional set of probability at most C exp(−cn/log⁴ n), exactly one noncyclotomic factor remains, counted with multiplicity. The cyclotomic degree has an exponential tail with the same constants. |
| `irreducibility` | The probability of irreducibility tends to one along the full sequence of degrees. |
| `asymptotics` | Corollary 1.2. Two terms in the reducibility probability, the improved error for odd N and the asymptotic equivalent for each fixed odd least prime divisor of N. |
| `reciprocal_products` | Theorem 1.3. An exponentially small fraction has a nontrivial monic integer competitor of the same degree with equal reciprocal product. |
| `autocorrelation` | For N independent signs the probability of a second integer word of length N with the same aperiodic autocorrelations, up to reversal and overall sign, decays exponentially. |

For the tail event, a product of cyclotomic polynomials dividing the sample can have degree at least L exactly when the full cyclotomic part does. Repetitions are permitted. The proof uses the bound for all such divisors directly. Some intermediate arguments differ from the paper. In particular, the proof of the binomial collision estimate uses Fourier analysis and a lattice sum. Comparator checks the selected formal statements. Their interpretation in the manuscript requires a separate mathematical judgment.

The factor estimate starts at degree two and the tail bound uses integer thresholds from one through the degree. Both exponential ambiguity bounds include degree zero. The sequence model uses the polynomial coefficients in increasing order and compares every lag from zero through the degree. No restriction is placed on the size of the competing integer coefficients.

## Reproduce

Install Git, [Elan](https://github.com/leanprover/elan) and Python 3. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The cache supplies Mathlib. Builds use Lean 4.35.0-rc2 and Mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The axiom audit checks the visible declarations in the AiMath and Littlewood namespaces and requires all five targets. It excludes the challenge. Expected permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

On Linux with bubblewrap and user namespaces available, run

```sh
./compare.sh
```

This runs Lake Comparator with the bundled independent checkers. It does not submit anything. The Palomar project path within this repository is `littlewood`. A submission would identify the full Git commit of this repository, with the default configuration and metadata paths relative to this project.

## Provenance

The original code uses the [Apache-2.0 licence](../LICENSE). The project formalizes the cited preprint. The statement of the sequence result extends the binary ambiguity question of [Katz, Rahman and Ward, Problem 1.8](https://arxiv.org/abs/2308.07467) to competitors with arbitrary integer entries. The formalization makes no separate priority claim.

Luca Blanchi directed the research. AI systems developed, wrote and reviewed the mathematics and proof code. No human has reviewed the mathematics.

The [earlier Lean supplement](https://github.com/LucaBlanchi/lucablanchi.it/blob/a6118fdf9db9d2b44f2d2faed93d311bbc5f5d55/public/ai-math/checks/irreducibility-random-littlewood-polynomials-lean.zip) supplies the proof development. This edition ports it to the module system and gives the results a separate Mathlib-only statement file.

The proof adapts the method of [Constantin Kogler](https://arxiv.org/abs/2609.26771v2) to sign coefficients and arbitrary integer competitors. It reuses parts of his [Odlyzko–Poonen library](https://github.com/ckkogler/odlyzko-poonen-lean/tree/e79540e23d591907eed55268f1ada10340d1de69). The [vendored subset](vendor/odlyzko-poonen-lean) contains only imported modules, with public imports and exposed definitions for Lean's module system. That code retains its [0BSD licence](vendor/odlyzko-poonen-lean/LICENSE). Kogler is credited for his work and has no responsibility for this adaptation.
