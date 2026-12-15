module

public import Matrices.QuarticRoots

@[expose] public section

namespace Matrices.Quartic
open Polynomial
noncomputable section

/-- After applying x ↦ 4x − t, the four distinct roots are u, −u, w, −w.
The action on their two generators is the full signed permutation group:
two choices for the ordering and independent choices of signs. -/
def Dihedral (f : ℤ[X]) : Prop :=
  ∃ (t : ℤ) (u w : RootField f),
    Function.Injective ![u,-u,w,-w] ∧
    (∀ i : Fin 4, aeval ((![u,-u,w,-w] i + (t : RootField f)) / 4) f = 0) ∧
    D4Orbit u w

variable {K : Type*} [Field K] [CharZero K]

theorem signed_injective {u w : K} (hu : u ≠ 0) (hw : w ≠ 0) (hne : w^2 ≠ u^2) :
    Function.Injective ![u,-u,w,-w] := by
  have h₁ : w ≠ u := fun h => hne (by rw [h])
  have h₂ : w ≠ -u := fun h => hne (by rw [h,neg_sq])
  have h₃ : -w ≠ u := fun h => h₂ (neg_eq_iff_eq_neg.mp h)
  have h₄ : -w ≠ -u := fun h => h₁ (neg_injective h)
  have h₅ : u ≠ -u := fun h => hu (mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    (by rw [mul_zero,two_mul,← eq_neg_iff_add_eq_zero]; exact h))
  have h₆ : w ≠ -w := fun h => hw (mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    (by rw [mul_zero,two_mul,← eq_neg_iff_add_eq_zero]; exact h))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃,h₄,h₅,h₆,
    Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,Ne.symm h₅,Ne.symm h₆]

theorem signed_roots {A : IntSquare 4} (ha : CenteredEven A)
    {u w : K} (hu : u^4+(quarticB A:K)*u^2+quarticD A = 0)
    (hw : w^4+(quarticB A:K)*w^2+quarticD A = 0) (i : Fin 4) :
    aeval ((![u,-u,w,-w] i + (A.trace : K))/4) A.charpoly = 0 := by
  rw [aeval_eq_aeval_map (φ := Int.castRingHom ℚ) (by exact Subsingleton.elim _ _),
    centeredEven_aeval ha]
  rw [show 4*((![u,-u,w,-w] i + (A.trace : K))/4)-A.trace = ![u,-u,w,-w] i by ring]
  fin_cases i <;> norm_num <;> first | exact hu | exact hw | linear_combination hu | linear_combination hw

theorem dihedral_of_good {A : IntSquare 4} (ha : CenteredEven A)
    (hi : Irreducible (A.map (Int.castRingHom ℚ)).charpoly)
    (hg : ¬QuarticInvariantBad (quarticB A) (quarticD A)) : Dihedral A.charpoly := by
  rw [Matrix.charpoly_map] at hi
  obtain ⟨x,hx⟩ := root_exists A.charpoly_monic (by simp)
  obtain ⟨τ,hτ⟩ := square_moves (A.charpoly_monic.map _) hi (by rw [A.charpoly_monic.natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]) hx A.trace
  let u := 4*x-(A.trace : RootField A.charpoly)
  let w := τ u
  have hu : u^4+(quarticB A:RootField A.charpoly)*u^2+quarticD A = 0 :=
    (centeredEven_aeval ha x).mp hx
  have hw : w^4+(quarticB A:RootField A.charpoly)*w^2+quarticD A = 0 := by
    simpa only [w,map_pow,map_mul,map_add,map_intCast,map_zero] using congrArg τ hu
  have hu' : u ≠ 0 := by
    change w^2 ≠ u^2 at hτ
    intro he
    unfold w at hτ
    rw [he,map_zero] at hτ
    exact hτ rfl
  have hw' : w ≠ 0 := fun h => hu' (τ.injective (h.trans (map_zero τ).symm))
  exact ⟨A.trace,u,w,signed_injective hu' hw' hτ,signed_roots ha hu hw,
    pair_d4 hu hw τ rfl hτ hg⟩

end
end Matrices.Quartic
