module

public import AiMath.QuantumQuerySimplexClasses

@[expose] public section

namespace AiMath.Quantum

/-- Balancing the two class errors on the common line. The geometric
orthogonal-space decomposition and valid effect construction are separate. -/
theorem simplex_common_line_error (a b d : ℝ) (ha : 0<a) (hb : 0<b) (hd : 0<d) :
    let cA := b/(a*d)
    let cB := a/(b*d)
    let p := cA/(cA+cB)
    0≤p ∧p≤1 ∧
      cA*(1-p)=a*b/(d*(a^2+b^2)) ∧
      cB*p=a*b/(d*(a^2+b^2)) := by
  dsimp
  have hca : 0<b/(a*d) := by positivity
  have hcb : 0<a/(b*d) := by positivity
  have hp0 : 0≤b/(a*d)/(b/(a*d)+a/(b*d)) := by positivity
  have hp1 : b/(a*d)/(b/(a*d)+a/(b*d))≤1 := by
    apply (div_le_one (by positivity)).mpr
    linarith
  refine ⟨hp0,hp1,?_,?_⟩
  all_goals
    field_simp [ha.ne',hb.ne',hd.ne',
      show b/(a*d)+a/(b*d)≠0 by positivity,
      show a^2+b^2≠0 by positivity]
    <;> ring

#print axioms simplex_common_line_error
end AiMath.Quantum
