module

public import Proofs.Alternating
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

@[expose] public section
open Matrix Convexity
namespace BoundaryMinors
noncomputable section

/-- All continuous maps with domain the standard n-simplex. -/
abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(StdSimplex ℝ (Fin (n+1)), X)

variable {X : Type*} [TopologicalSpace X] {n p V N k : ℕ} [hp : Fact p.Prime]

def face (σ : Simplex X (n+1)) (i : ℕ) : Simplex X n :=
  let v : Fin (n+2) := if h : i < n+2 then ⟨i,h⟩ else 0
  ⟨fun y => σ (y.map v.succAbove), σ.continuous.comp (StdSimplex.continuous_map ℝ v.succAbove)⟩

open scoped Classical in
def boundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Matrix (Simplex X (n+1)) (Simplex X n) ℤ :=
  alternating (n+1) face

theorem parameters (d : ℕ) (h : 2 ≤ d) : pairs d < slots d ∧ 2 ≤ slots d := by
  unfold pairs slots; split <;> omega

theorem comparison (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (v : Least (boundary X n) w ℚ V) :
    (threshold (n+1) (V-1) < (p:ℤ) →
      V ≤ N ∧ Lower (boundary X n) w ℤ_[p] (V:ℝ) ∧ Lower (boundary X n) w ℚ_[p] (V:ℝ)) ∧
    (threshold (n+1) N < (p:ℤ) →
      V ≤ N ∧ Optimum (boundary X n) w ℤ_[p] (N:ℝ) ∧ Optimum (boundary X n) w ℚ_[p] (N:ℝ)) := by
  classical
  obtain ⟨l,h⟩ := parameters _ dim
  have b : Boundary (slots (n+1)) (pairs (n+1)) (boundary X n) := alternating_bound _ face
  exact ⟨fun t => above_rational l h b e v ((threshold_le _ _).trans_lt t),
    fun t => above_modular l h b e v ((threshold_le _ _).trans_lt t)⟩

theorem gap_singular (dim : 2 ≤ n+1) (w : Simplex X (n+1) → ℤ)
    (e : Least (boundary X n) w (ZMod p) N) (t : threshold (n+1) N < (p:ℤ)^(k+1)) :
    (∃ (I : Type) (_inst : Fintype I) (s : I → Simplex X (n+1)) (x : I → ℤ_[p]),
      Fintype.card I = N ∧ Fundamental (boundary X n) w s x) ∨
    (Lower (boundary X n) w ℤ_[p] (N+(p:ℝ)^(-(k:ℤ))) ∧
      (N+(p:ℝ)^(-(k:ℤ)) ≤ p → Lower (boundary X n) w ℚ_[p] (N+(p:ℝ)^(-(k:ℤ))))) := by
  classical
  obtain ⟨l,h⟩ := parameters _ dim
  have b : Boundary (slots (n+1)) (pairs (n+1)) (boundary X n) := alternating_bound _ face
  rcases gap l h b e ((threshold_le _ _).trans_lt t) with g|g
  · exact .inl g
  exact .inr ⟨g,fun u => rational_lower g u⟩

end
end BoundaryMinors
