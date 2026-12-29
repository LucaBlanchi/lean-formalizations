module

public import Proofs.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomial comparisons. The proof uses no linear-forms-in-logarithms
estimate. Sampling a generic subsequence of squaring budgets suffices. -/
@[expose] public noncomputable section
namespace PolyPowers
open Polynomial Finset Filter AMC

variable {F G : ℤ[X]}

lemma rational_substitution (hg : Growth G) (h : Substitution F G) :
    ∃ H : ℚ[X], ratPoly F = H.comp (ratPoly G) := by
  let V := ratPoly G
  have gd : 0 < V.natDegree := by
    rw [show V = G.map (Int.castRingHom ℚ) from rfl,natDegree_map_eq_of_injective
      (f:=Int.castRingHom ℚ) Int.cast_injective]
    exact hg.1
  obtain ⟨H,U,eq,rest⟩ := decompose (ratPoly F) gd
  rcases rest with z|nd
  · exact ⟨H,by rwa [z,add_zero] at eq⟩
  have large : 2 ≤ V.natDegree := by
    by_contra! hlt; exact nd (by rw [show V.natDegree = 1 by omega];simp)
  have ud : 0 < U.natDegree := by by_contra! l;exact nd (by rw [show U.natDegree = 0 by omega];simp)
  let j := H.natDegree + U.natDegree + 1
  obtain ⟨deg,nn⟩ := dnum_degrees nd gd j
  have pos : 0 < (dnum V U j).leadingCoeff :=
    lt_of_le_of_ne (leading_sign (residual_test h hg eq (show H.natDegree < j by unfold j;omega))) nn.symm
  have nn' : 0 ≤ (dnum V U (j+1)).leadingCoeff :=
    leading_sign (residual_test h hg eq (show H.natDegree < j+1 by unfold j;omega))
  have gp : 0 < (derivative V).leadingCoeff := by
    rw [leadingCoeff_derivative]
    have p : 0 < V.leadingCoeff := by
      rw [show V = G.map (Int.castRingHom ℚ) from rfl,leadingCoeff_map_of_injective
        (f:=Int.castRingHom ℚ) Int.cast_injective]
      exact Int.cast_pos.mpr hg.2
    exact mul_pos p (by positivity)
  have diff : (U.natDegree:ℚ)-j*V.natDegree < 0 := by
    apply sub_neg.mpr
    exact_mod_cast (show U.natDegree < j*V.natDegree from
      (show U.natDegree < j by unfold j;omega).trans_le (Nat.le_mul_of_pos_right _ gd))
  rw [leadingCoeff,(dnum_degrees nd gd (j+1)).1,(dnum_step large ud deg).2] at nn'
  exact False.elim ((not_lt_of_ge nn') (mul_neg_of_pos_of_neg (mul_pos pos gp) diff))

lemma compare_polys (hf : Growth F) (hg : Growth G) :
    (Cheaper F G → ∃ H : ℚ[X], ratPoly F = H.comp (ratPoly G)) ∧
    (PrimitivePart G → Cheaper F G → ∃ H : ℤ[X], F = H.comp G) ∧
    (PrimitivePart G → Pos G → G.coeff 0 = 0 →
      (Cheaper F G ↔ ∃ H : ℤ[X], Pos H ∧ F = H.comp G)) := by
  have rational (h : Cheaper F G) := rational_substitution hg (substitution hf hg h)
  have integral (p : PrimitivePart G) (h : Cheaper F G) := primitive_descent p (rational h)
  refine ⟨rational,integral,fun pri pos z => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨H,eq⟩ := integral pri h
    exact ⟨H,positive_outer hg pos z (eq ▸ substitution hf hg h),eq⟩
  rintro ⟨H,h,eq⟩
  exact easy_outer hf hg eq h

end PolyPowers
