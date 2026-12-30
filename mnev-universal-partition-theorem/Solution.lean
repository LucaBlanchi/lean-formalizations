module

public import Proofs

@[expose] public noncomputable section

namespace Mnev

/-- Theorem 1 and quantitative bounds for division-free straight-line inputs.
The same records, labels, basis and sign tables serve all sign vectors. -/
theorem universal_partition {N K : Type} [Fintype N] [Finite K] (f : K → MvPolynomial N ℤ) :
    ∃ (E : Type) (_ : Fintype E) (a b c u : E) (r : N → Fin 4 → E) (t : K → Fin 3 → E)
      (χ : (K → Ordering) → E → E → E → Ordering),
      Partition f a b c u r t χ ∧ (∀ σ, SimpleAcyclic (χ σ)) ∧ Feasible f χ ∧
      Stable f a b c u r χ ∧ StableEquivalence f a b c χ ∧ Nash f a b c χ ∧
      (∃ l, Computes f l) ∧ SizeBound f E ∧ Encoded χ := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨W,hw,c,C,size⟩ := Layout.efficient f
  obtain ⟨χ,enc,part,s⟩ := Layout.stable C
  exact ⟨Layout.Space c,inferInstance,_,_,_,_,_,_,χ,part,part.axioms,part.feasible,
    s,s.explicit,s.nash,available f,size,enc⟩

/-- Section 2. Intersections, projective invariance and the three examples
on the line x₂ = x₁ + 17, where both input differences are fixed. -/
theorem extra_collinearity (s : ℝ) :
    let D (g h : ℝ) := det ⟨-g-1,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩
    (∀ g h, D g h = s * (h-g-g^2)) ∧ D 3 19 = 7*s ∧ D 4 20 = 0 ∧ D 5 21 = -9*s ∧
    (∀ x : ℝ, x - (x+17) = -17 ∧ x+1 - (x+17) = -16) ∧
    (s ≠ 0 → sgn (D 3 19) ≠ .eq ∧ sgn (D 3 19) = (sgn (D 5 21)).swap ∧
      ∀ g h, 0 < g → g < h → Incidences s g h) := by
  intro D
  have formula (g h) : D g h = s * (h-g-g^2) := by dsimp only [D,det]; ring
  have first : D 3 19 = 7*s := by rw [formula]; ring
  have last : D 5 21 = -9*s := by rw [formula]; ring
  refine ⟨formula,first,by rw [formula]; ring,last,fun x => ⟨by ring,by ring⟩,fun hs => ?_⟩
  rw [first,last,sgn_pos (by norm_num : (0 : ℝ) < 7),← sgn_neg,← neg_mul,
    neg_neg,sgn_pos (by norm_num : (0 : ℝ) < 9)]
  exact ⟨mt zero_iff.mp hs,rfl,fun _ _ hg gh => incidences hs hg gh⟩

end Mnev
