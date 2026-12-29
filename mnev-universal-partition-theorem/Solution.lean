module

public import Proofs

@[expose] public noncomputable section

namespace Mnev

theorem universal_partition {N K : Type} [Fintype N] [Finite K] (f : K → MvPolynomial N ℤ) :
    ∃ (E : Type) (_ : Fintype E) (a b c u : E) (r : N → Fin 4 → E) (t : K → Fin 3 → E)
      (χ : (K → Ordering) → E → E → E → Ordering),
      Partition f a b c u r t χ ∧ Stable f a b c u r χ ∧ Nash f a b c χ := by
  classical
  obtain ⟨W,hw,c,C⟩ := Expr.make f
  let := Fintype.ofFinite W
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (Layout.Space c)
  obtain ⟨χ,part,s⟩ := Layout.stable C
  exact ⟨Layout.Space c,inferInstance,_,_,_,_,_,_,χ,part,s,s.nash⟩

theorem extra_collinearity (s : ℝ) :
    let D (g h : ℝ) := det ⟨-g-1,0,1⟩ ⟨0,g,g+s⟩ ⟨h*s,h,h+s⟩
    (∀ g h, D g h = s * (h-g-g^2)) ∧ D 3 19 = 7*s ∧ D 4 20 = 0 ∧ D 5 21 = -9*s := by
  dsimp only [det]
  constructor
  · intro g h; ring
  exact ⟨by ring,by ring,by ring⟩

end Mnev
