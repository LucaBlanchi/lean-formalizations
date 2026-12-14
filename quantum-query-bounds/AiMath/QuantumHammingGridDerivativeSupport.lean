module

public import AiMath.QuantumHammingGridBound
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace AiMath.Quantum.Hamming
open Filter Topology

/-- Derivatives of every order have the same closed enclosing support
band. No global smoothness is required: outside the band the germ is zero.
This supplies the support input of shifted_grid_square_sum_le for every
actual iterated derivative. -/
theorem iteratedDeriv_support_band {g : ℝ → ℝ} {a b : ℝ}
    (hband : ∀ x, g x ≠ 0 → a≤x ∧ x≤b) (q : ℕ) :
    ∀ x, iteratedDeriv q g x ≠ 0 → a≤x ∧ x≤b := by
  intro x hx
  by_contra hb
  have hout : x<a ∨ b<x := by
    by_cases hax : a≤x
    · exact Or.inr (lt_of_not_ge (fun hxb => hb ⟨hax,hxb⟩))
    · exact Or.inl (lt_of_not_ge hax)
  have hopen : IsOpen {y : ℝ | y<a ∨ b<y} := isOpen_Iio.union isOpen_Ioi
  have hzero : g =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hopen.mem_nhds hout] with y hy
    by_contra hn
    have hinside := hband y hn
    rcases hy with hy|hy <;> linarith
  have he := hzero.iteratedDeriv_eq q
  apply hx
  simpa using he

#print axioms iteratedDeriv_support_band

end AiMath.Quantum.Hamming
