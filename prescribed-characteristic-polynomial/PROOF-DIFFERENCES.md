# Proof routes for Counting Integer Matrices with Prescribed Characteristic Polynomial

See the [pinned manuscript and original snapshots](README.md) for the corresponding text. The following notes describe differences in the proofs.

## Uniform prescribed characteristic polynomial bound

- **Centralizer volumes (§2).** The formal proof of the required uniform upper
  bound uses an additive short-vector cutoff, a normalized one-column unfolding,
  and elementary finite Euler products. It does not import the exact Tamagawa
  volume formula, the analytic class number formula, or the quoted residue bound.
  The logarithmic exponent may be larger, as allowed by the theorem. `AdelicAdditiveMeans.centralizer_unit_uniform` and
  `centralizer_band_uniform` have no auxiliary volume hypothesis.
- **Real orbital integrals (§6).** Maximal-minor Gaussian charts give the required
  archimedean estimate on normalized fibre tests. The paper uses the same charts. The product estimate is applied to normalized fibres in
  `PrescribedTypeOrbital` and `PrescribedTypeChain`. See `PrescribedArchIntegral.arch_gl_integral` and
  `PrescribedLayerOrbital.layer_orbital`.
- **Unequal adjacent columns (§4).** The formal route proves the upper bound needed
  by the main theorem by iterated first-column unfolding and additive torus
  averaging. It does not claim the exact mean identity quoted in the manuscript.
  See `AdelicAdditiveRectangular.rectangular_average` and
  `AdelicAdditiveMeans.rectangular_band_uniform`.
- **Unipotent quotient (§§2–3).** The formal route explicitly constructs the
  coefficient cell from the covolume-one additive adelic cells. Increasing
  separation gives existence and uniqueness; triangular coordinate changes prove
  both left and right Haar invariance. Consequently the coefficient cell has
  volume one and right translation preserves integrals of rational-periodic
  functions. See `AdelicUnipotentIntegration` and `AdelicAdditiveThetaMajorize`.
- **Ambient parabolic integral (§2).** The real parabolic decomposition and the
  finite integral compact give a lower bound for the mass assigned to each
  integral matrix. Rational adaptation of its kernel flag yields the required
  translate of that domain. A uniform overlap bound converts the sum of those
  masses into the integral over admissible rational matrices. Thus the proof
  needs neither a finite Iwasawa decomposition nor strong approximation for the
  ambient group. See `PrescribedWindowLower.window_mass_lower`,
  `PrescribedSmooth.smooth_lower`, and `PrescribedMovedMajorant.moved_majorant`.
  The product orbital estimate and the integral over adjacent layers are joined
  in `PrescribedTypeChain.type_from_chain` and `PrescribedResults.type_bound`.
- **Primary partitions and rational conjugacy (§1).** The formal statement of
  Theorem 1 counts the matrices with a prescribed sequence of kernel increments,
  indexed from zero. `Factors.profile_formula` gives the manuscript's one-based
  formula. The exponent is defined by the displayed sum of squares in Theorem 1.
  `RationalConjugate.profile` proves that conjugation preserves this sequence, so
  `classCount_le` and `class_bound` give the corresponding uniform upper bound
  for a rational conjugacy class. The reverse classification and the geometric
  interpretation of twice the exponent as the orbit dimension are background
  facts in the introduction. Neither is used or proved in this formalization.
- **Finite orbital integrals (§5).** The p-adic lattice count is proved on
  ℤₚ ⊗ℤ O by pulling saturated stable lattices back to integral sublattices
  of p-power index. `LocalOrderComplete` proves finiteness and the claimed
  inequality. `PrescribedFiniteOrbit` obtains the required finite adelic
  bound from the integral model.
- **Repeated roots (Corollary 2).** The counting argument uses semisimplicity
  over ℂ. `SemanticDiagonalizable` relates this to spanning by eigenspaces.
  `PrescribedResults` contains both the semisimple formulation and the
  explicit formulation `corollary_two`.
