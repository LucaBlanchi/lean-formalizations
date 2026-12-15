module

public import Matrices.NoLinear
public import Matrices.PrimaryCases
public import Matrices.Noncyclic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section


namespace Matrices
open Polynomial
variable {n : ℕ} {b : Body} {T : ℝ} {A : Mat (n+1)}

def CyclicPower (m : ℕ) (A : Mat (n+1)) : Prop :=
  ∃ f : ℚ[X], f.Monic ∧ Irreducible f ∧ 2 ≤ f.natDegree ∧
    A.charpoly = f^m ∧ minpoly ℚ A = f^m

theorem reduction_without_root (ha : InRegion b T A) (hr : ¬ Irreducible A.charpoly)
    (hno : ¬ ∃ z : ℤ, A.charpoly.IsRoot (z : ℚ)) :
    CoprimeSplit A.charpoly ∨ ∃ m ∈ Finset.Icc 2 ((n+1)/2),
      PrimaryDefect m A ∨ CyclicPower m A := by
  have hn : A.charpoly.natDegree = n+1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hu : ¬IsUnit A.charpoly := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨f,hf,hi,hd⟩ := exists_monic_irreducible_factor A.charpoly hu
  have hk := ha.two_le_natDegree_of_dvd hno hi.not_isUnit hd
  obtain ⟨m,g,hm,he,hc,hg⟩ := extractPower hi A.charpoly_monic.ne_zero hd
  have mg := (hf.pow m).of_mul_monic_left (show (f^m*g).Monic from he ▸ A.charpoly_monic)
  by_cases ug : IsUnit g
  · right
    rw [mg.natDegree_eq_zero.mp (natDegree_eq_zero_of_isUnit ug), mul_one] at he
    have ne : m ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hr (he.symm ▸ hi)
    rw [he, natDegree_pow] at hn
    have bound := Nat.mul_le_mul_left m hk
    refine ⟨m,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rcases primary_cases hf hi he with h|⟨s,hs,h⟩
    · exact Or.inr ⟨f,hf,hi,hk,he,h⟩
    · exact Or.inl ⟨f,s,hf,hi,hk,he,hs,h⟩
  · left
    refine ⟨f^m,g,hf.pow m,mg,hc.pow_left,?_,ha.two_le_natDegree_of_dvd hno ug ?_,he⟩
    · rw [natDegree_pow]
      exact hk.trans (Nat.le_mul_of_pos_left _ hm)
    · rw [he]; exact dvd_mul_left _ _
end Matrices
