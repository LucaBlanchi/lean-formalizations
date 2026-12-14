module

public import AiMath.LittlewoodNorm
public import Mathlib.Algebra.Polynomial.Reverse

@[expose] public section

namespace AiMath.Littlewood
open Polynomial
open scoped Classical

/-- All exceptional coefficients in the finite window, including zeros. -/
noncomputable def coefficientExceptionSet (N : ℕ) (Q : ℤ[X]) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun j => ¬(Q.coeff j=1 ∨ Q.coeff j= -1))

/-- A common exception set for a polynomial and its reflected coefficients. -/
noncomputable def symmetricExceptionSet (N : ℕ) (Q : ℤ[X]) : Finset ℕ :=
  coefficientExceptionSet N Q ∪ (coefficientExceptionSet N Q).image (fun j => N-j)

theorem coefficientExceptionSet_le_window (N : ℕ) (Q : ℤ[X]) :
    coefficientExceptionSet N Q ⊆ Finset.range (N+1) := Finset.filter_subset _ _

theorem symmetricExceptionSet_le_window (N : ℕ) (Q : ℤ[X]) :
    symmetricExceptionSet N Q ⊆ Finset.range (N+1) := by
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · exact coefficientExceptionSet_le_window N Q hj
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (by omega)

theorem symmetricExceptionSet_card (N : ℕ) (Q : ℤ[X]) :
    (symmetricExceptionSet N Q).card ≤ 2*(coefficientExceptionSet N Q).card := by
  apply (Finset.card_union_le _ _).trans
  have h := Finset.card_image_le (s := coefficientExceptionSet N Q) (f := fun j => N-j)
  omega

theorem sign_outside_symmetricExceptionSet (N : ℕ) (Q : ℤ[X]) (j : ℕ) (hj : j≤N)
    (hT : j∉symmetricExceptionSet N Q) :
    (Q.coeff j=1 ∨ Q.coeff j= -1) ∧
      (Q.coeff (N-j)=1 ∨ Q.coeff (N-j)= -1) := by
  constructor
  · by_contra hn
    exact hT (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩))
  · by_contra hn
    apply hT
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨N-j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hn⟩,?_⟩
    omega

theorem sign_mul_sign {s z : ℤ} (hs : s=1 ∨ s= -1) (hz : z=1 ∨ z= -1) :
    s*z=1 ∨ s*z= -1 := by
  rcases hs with hs | hs <;> rcases hz with hz | hz <;> rw [hs,hz] <;> norm_num

theorem sign_scalar_coefficient (s : ℤ) (Q : ℤ[X]) (j : ℕ)
    (hs : s=1 ∨ s= -1) (hz : Q.coeff j=1 ∨ Q.coeff j= -1) :
    (C s*Q).coeff j=1 ∨ (C s*Q).coeff j= -1 := by
  rw [coeff_C_mul]
  exact sign_mul_sign hs hz

/-- Outside the common exception set all four normalized coefficient
windows consist of signs, not merely their odd reductions. -/
theorem four_windows_sign_outside (N : ℕ) (P Q : ℤ[X])
    (hP : ∀ j≤N, P.coeff j=1 ∨ P.coeff j= -1)
    (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1)
    (j : ℕ) (hj : j≤N) (hT : j∉symmetricExceptionSet N Q) :
    ((C s*P).coeff j=1 ∨ (C s*P).coeff j= -1) ∧
    ((reflect N P).coeff j=1 ∨ (reflect N P).coeff j= -1) ∧
    ((C t*Q).coeff j=1 ∨ (C t*Q).coeff j= -1) ∧
    ((reflect N Q).coeff j=1 ∨ (reflect N Q).coeff j= -1) := by
  obtain ⟨hl,hh⟩ := sign_outside_symmetricExceptionSet N Q j hj hT
  refine ⟨sign_scalar_coefficient s P j hs (hP j hj),?_,sign_scalar_coefficient t Q j ht hl,?_⟩
  · rw [coeff_reflect,revAt_le hj]
    exact hP (N-j) (by omega)
  · rw [coeff_reflect,revAt_le hj]
    exact hh

#print axioms four_windows_sign_outside
end AiMath.Littlewood
