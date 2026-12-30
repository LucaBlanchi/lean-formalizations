module
public import Proofs.Volume.Normalized
public import Proofs.TorusPower
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

def tri (x y z : E) := N (x⁻¹*y) (y⁻¹*z)
lemma swap₁ (x y z : E) : tri y x z = -tri x y z := by
  simpa [tri,mul_assoc] using N_one (x⁻¹*y) (y⁻¹*z)
lemma swap₂ (x y z : E) : tri x z y = -tri x y z := by
  simpa [tri,mul_assoc] using N_two (x⁻¹*y) (y⁻¹*z)
lemma swap₃ (x y z : E) : tri z y x = -tri x y z := by
  rw [swap₂ z x y,swap₁ x z y,swap₂ x y z,neg_neg]

def val (t : Fin 3 → E) := tri (t 0) (t 1) (t 2)

lemma val_swap (i j : Fin 3) (h : i ≠ j) (t : Fin 3 → E) :
    val (t ∘ Equiv.swap i j) = -val t := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
  · exact swap₁ (t 0) (t 1) (t 2)
  · exact swap₃ (t 0) (t 1) (t 2)
  · exact swap₁ (t 0) (t 1) (t 2)
  · exact swap₂ (t 0) (t 1) (t 2)
  · exact swap₃ (t 0) (t 1) (t 2)
  · exact swap₂ (t 0) (t 1) (t 2)

open Diagonal
lemma val_perm (σ : Equiv.Perm (Fin 3)) (t : Fin 3 → E) :
    val (t ∘ σ) = parity σ * val t := by
  induction σ using Equiv.Perm.swap_induction_on generalizing t with
  | one => simp [parity]
  | swap_mul σ i j h ih =>
    change val ((t ∘ Equiv.swap i j) ∘ σ) = _
    rw [ih,val_swap _ _ h,parity_mul]
    simp [parity,Equiv.Perm.sign_swap h]

def integral : Bar.C E 2 →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun x : Fin 2 → E => tri 1 (x 0) (x 1))

lemma integral_gen (t : Fin 3 → E) : integral (Bar.gen t) = val t := by
  unfold integral Bar.gen Chain.basis
  rw [Finsupp.linearCombination_single,one_smul]
  simp [val,tri,Bar.normTuple,mul_assoc]

lemma integral_avg (t : Fin 3 → E) : integral (Obstruction.averaged t) = val t := by
  have e (σ : Diagonal.P (2+1)) : integral (parity σ • Bar.gen (t ∘ σ)) = val t := by
    rw [map_smul,integral_gen,val_perm,smul_eq_mul,← mul_assoc,parity_sq,one_mul]
  rw [Obstruction.averaged,map_smul,map_sum]
  simp only [e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]
  exact inv_mul_cancel_left₀ (show (Fintype.card (Diagonal.P 3) : ℝ) ≠ 0 by
    exact_mod_cast (Fintype.card_pos (α:=Diagonal.P 3)).ne') _

end ZeroSeminorm.Vol
