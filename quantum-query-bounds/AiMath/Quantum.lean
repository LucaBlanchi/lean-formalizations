module

public import Mathlib.Tactic

@[expose] public section
namespace AiMath.Quantum
/-- Rearrangement at the end of the compression lemma. The trace estimates
must still be derived from the query model. -/
theorem compression_rearrangement (e beta t : ℝ)
    (hb : 0 ≤ beta) (hb1 : beta < 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (h : (1-beta)*t*(1-e) ≤ beta*(1-t)*e) :
    (1-beta)*t / ((1-beta)*t + beta*(1-t)) ≤ e := by
  have hd : 0 < (1-beta)*t + beta*(1-t) := by positivity
  apply (div_le_iff₀ hd).mpr
  nlinarith
#print axioms compression_rearrangement
end AiMath.Quantum
