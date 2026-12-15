module

public import Matrices.QuarticPolynomial
public import Matrices.Reduction

@[expose] public section

namespace Matrices
open Polynomial
noncomputable section

def QuarticSquare (p : ℚ[X]) := ∃ f : ℚ[X], f.Monic ∧ f.natDegree = 2 ∧ p = f^2

def centeredFactor (s b : ℚ) : ℚ[X] := (X - C s)^2 + C b

theorem centeredFactor_degree (s b : ℚ) : (centeredFactor s b).natDegree = 2 := by
  rw [centeredFactor,natDegree_add_eq_left_of_natDegree_lt] <;> simp

theorem centeredFactor_monic (s b : ℚ) : (centeredFactor s b).Monic := by
  apply ((monic_X_sub_C s).pow 2).add_of_left
  apply lt_of_le_of_lt degree_C_le
  rw [degree_pow,degree_X_sub_C]
  norm_num

theorem centeredFactor_coprime (s : ℚ) {b d : ℚ} (h : b ≠ d) :
    IsCoprime (centeredFactor s b) (centeredFactor s d) := by
  refine ⟨C (b-d)⁻¹,-C (b-d)⁻¹,?_⟩
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub,centeredFactor,centeredFactor,
    add_sub_add_left_eq_sub, ← map_sub, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h),map_one]

theorem centeredEven_root {A : IntSquare 4} (ha : CenteredEven A)
    {x : ℚ} (hx : (A.map (Int.castRingHom ℚ)).charpoly.IsRoot x) :
    CoprimeSplit (A.map (Int.castRingHom ℚ)).charpoly ∨
      QuarticSquare (A.map (Int.castRingHom ℚ)).charpoly := by
  let s := (A.trace : ℚ)/4
  let u := 4*x-(A.trace : ℚ)
  let a := -(u^2)/16
  let d := (u^2+(quarticB A:ℚ))/16
  have he : (A.map (Int.castRingHom ℚ)).charpoly = centeredFactor s a * centeredFactor s d := by
    apply Polynomial.funext
    intro y
    have hh := centeredEven_eval ha x
    rw [show (A.map (Int.castRingHom ℚ)).charpoly.eval x = 0 from hx] at hh
    simp only [centeredFactor,eval_mul,eval_add,eval_pow,eval_sub,eval_X,eval_C]
    unfold a d u s
    linarith [centeredEven_eval ha y]
  by_cases had : a = d
  · rw [had, ← sq] at he
    exact Or.inr ⟨_,centeredFactor_monic _ _,centeredFactor_degree _ _,he⟩
  · exact Or.inl ⟨_,_,centeredFactor_monic _ _,centeredFactor_monic _ _,
      centeredFactor_coprime _ had,(centeredFactor_degree _ _).ge,
      (centeredFactor_degree _ _).ge,he⟩

theorem centeredEven_reducible {A : IntSquare 4} (ha : CenteredEven A)
    {b : Body} {T : ℝ} (hb : InRegion b T (A.map (Int.castRingHom ℚ)))
    (hr : ¬ Irreducible (A.map (Int.castRingHom ℚ)).charpoly) :
    CoprimeSplit (A.map (Int.castRingHom ℚ)).charpoly ∨
      QuarticSquare (A.map (Int.castRingHom ℚ)).charpoly := by
  by_cases h : ∃ z : ℤ, (A.map (Int.castRingHom ℚ)).charpoly.IsRoot (z : ℚ)
  · obtain ⟨_,hx⟩ := h
    exact centeredEven_root ha hx
  rcases reduction_without_root (n := 3) hb hr h with hc|⟨m,hm,hu⟩
  · exact Or.inl hc
  have he : m = 2 := by rw [Finset.mem_Icc] at hm;omega
  subst m
  have aux (f : ℚ[X]) (hf : f.Monic) (he : (A.map (Int.castRingHom ℚ)).charpoly = f^2) :
      QuarticSquare (A.map (Int.castRingHom ℚ)).charpoly := by
    have hd := congrArg natDegree he
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,natDegree_pow] at hd
    exact ⟨f,hf,by omega,he⟩
  right
  rcases hu with ⟨f,_,hf,_,_,hp,_⟩|⟨f,hf,_,_,hp,_⟩ <;> exact aux f hf hp

end
end Matrices
