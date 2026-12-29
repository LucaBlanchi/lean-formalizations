# Statement map

The numbering follows the compiled [snapshot](paper/main.tex), p. 2 and §6. All targets are in the namespace `DenseSpectrum`.

| Source | Target | Scope |
|---|---|---|
| Theorem 3, second assertion | `bounded_class` | Full existence statement in Mathlib H² with trivial real coefficients. Weak boundedness and integrality may be witnessed by different cocycles. |
| Strengthening of Theorem 3, second assertion | `two_generated_family` | Two generators, no nonidentity element of finite order, residual finiteness, and continuum many independent bounded classes modulo the indicated span. |
| §6, integral representatives | `integrality` | An integral class with a weakly bounded real representative has a weakly bounded integral representative. |
| Extension of §6 | `columns_eq_span` | For every finitely generated group, finite-column representatives characterize the span of classes with weakly bounded integral representatives. |
| Auxiliary lattice lemma | `fg_range` | The values of a real two-cocycle with finite columns on a finitely generated group lie in one finitely generated additive subgroup. |
| Theorem 3, second assertion, cochain version | `raw_example` | A uniformly bounded real two-cocycle such that no cohomologous representative has finite columns. |

The full paper also discusses a complex linear group of type F in Theorem 3, first assertion, and simplicial volume spectra in Theorems 1 and 2. None of those conclusions are covered. In particular the group in this project is not asserted to be finitely presented.
