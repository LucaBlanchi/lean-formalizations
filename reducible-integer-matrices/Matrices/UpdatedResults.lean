module

public import Matrices.ExceptionalBound
public import Matrices.QuarticSemantic
public import Matrices.PrescribedResults

@[expose] public section

namespace Matrices
open Real Filter


/-- The leading term and error in Theorem 8, for the box and the ball. -/
theorem theorem_eight {n : ℕ} (hn : 3 ≤ n) (b : Body) :
    (fun T => (exceptionalCount n b T : ℝ) - lineConstant n b * T^(n^2-n+1) * log T)
      =O[atTop] (fun T : ℝ => T^(n^2-n+1)) := by
  rcases Nat.eq_or_lt_of_le hn with h|h
  · subst n
    exact cubic_exceptional_asymptotic b (Prescribed.uniform_bound 3)
  rcases Nat.eq_or_lt_of_le (show 4 ≤ n from h) with h'|h'
  · subst n
    exact quartic_exceptional_asymptotic b (Prescribed.uniform_bound 4)
  exact exceptional_matrix_asymptotic h' b (Prescribed.uniform_bound n)

/-- The irreducible contribution in degree three. -/
theorem theorem_eight_cubic (b : Body) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount 3 b T : ℝ) - reducibleCount 3 b T)
      =O[atTop] (fun T : ℝ => T^(6+ε)) :=
  cubic_exceptional_upper b (Prescribed.uniform_bound 3) ε he

/-- The irreducible contribution in degree four and the size of its subset
failing evenness after translation or the dihedral Galois group condition. -/
theorem theorem_eight_quartic (b : Body) (ε : ℝ) (he : 0 < ε) :
    ((fun T => (exceptionalCount 4 b T : ℝ) - reducibleCount 4 b T)
      =Θ[atTop] (fun T : ℝ => T^13)) ∧
    ((fun T => ((quarticExceptions b T).card : ℝ))
      =O[atTop] (fun T : ℝ => T^(12+ε))) :=
  ⟨quartic_exceptional_theta b (Prescribed.uniform_bound 4),quarticExceptions_upper b (Prescribed.uniform_bound 4) ε he⟩

/-- The irreducible contribution in all higher degrees. -/
theorem theorem_eight_higher {n : ℕ} (hn : 5 ≤ n) (b : Body) (ε : ℝ) (he : 0 < ε) :
    (fun T => (exceptionalCount n b T : ℝ) - reducibleCount n b T)
      =O[atTop] (fun T : ℝ => T^(((n^2-n+1:ℕ):ℝ)-1/2+ε)) :=
  exceptional_matrix_bound hn b (Prescribed.uniform_bound n) ε he

end Matrices
