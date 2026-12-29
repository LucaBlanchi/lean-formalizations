module

public import Proofs.Layers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

def dStep (g : ℕ → ℝ) (k : ℕ) := g (k+1)-g k

def totalLoss (f : Finset ι → ℝ) (S : Finset ι) := ∑ i ∈ S, loss f S i

theorem ave_loss (f : Finset ι → ℝ) (hk : k < Fintype.card ι) :
    ave (totalLoss f) (k+1) = ((k:ℝ)+1) * dStep (ave f) k := by
  have he (S : Finset ι) (hS : S.card=k+1) :
      totalLoss f S = ((k:ℝ)+1) * f S - ∑ i ∈ S, f (S.erase i) := by
    simp [totalLoss,loss,sum_sub_distrib,hS]
  rw [ave_congr he,ave_sub,ave_erase _ hk,ave_mul,dStep,mul_sub]

theorem ave_dbl (f : Finset ι → ℝ) (hk : k+1 < Fintype.card ι) :
    ave (fun S => ∑ j ∈ S, ∑ i ∈ S.erase j, (loss f (S.erase j) i - loss f S i)) (k+2)
    = ((k:ℝ)+2) * (((k:ℝ)+1)*(dStep (ave f) k-dStep (ave f) (k+1))) := by
  have he (S : Finset ι) (hS : S.card=k+2) :
      (∑ j ∈ S, ∑ i ∈ S.erase j, (loss f (S.erase j) i - loss f S i)) =
      (∑ j ∈ S, totalLoss f (S.erase j)) - ((k:ℝ)+1)* totalLoss f S := by
    simp only [sum_sub_distrib,totalLoss]
    have hh := sum_congr (s₁:=S) rfl (fun j hj => sum_erase_eq_sub (f:=loss f S) hj)
    rw [hh,sum_sub_distrib,sum_const,nsmul_eq_mul,hS,Nat.cast_add,Nat.cast_ofNat];ring
  rw [ave_congr he,ave_sub,ave_erase _ hk,ave_mul,ave_loss f hk,
    ave_loss f (by omega : k < Fintype.card ι),Nat.cast_add,Nat.cast_one]
  ring

variable [Nonempty ι] {w : ι → ℝ} {f : Finset ι → ℝ}

theorem Controlled.first (hc : Controlled w f) (hk : k < Fintype.card ι) :
    |dStep (ave f) k| ≤ (∑ i, w i)/Fintype.card ι := by
  have he := ave_mono (k:=k+1) (f:=totalLoss f) (g:=fun S => ∑ i ∈ S, w i)
    fun S _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hc.single S))
  rw [ave_loss f hk,ave_weight w hk,Nat.cast_succ,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem Controlled.second (hc : Controlled w f) (hk : k+1 < Fintype.card ι) :
    ((k:ℝ)+1) * |dStep (ave f) k-dStep (ave f) (k+1)| ≤ 6*((∑ i, w i)/Fintype.card ι) := by
  have he := ave_mono (k:=k+2)
    (f:=fun S => ∑ j ∈ S, ∑ i ∈ S.erase j, (loss f (S.erase j) i - loss f S i))
    (g:=fun S => 6 * ∑ i ∈ S, w i)
    fun S _ => (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans (hc.pair S))
  rw [ave_dbl f hk,ave_mul,ave_weight w (show k+2 ≤ Fintype.card ι from hk),Nat.cast_add,Nat.cast_ofNat,
    abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+2),
    abs_of_pos (by positivity : 0 < (k:ℝ)+1),mul_left_comm 6] at he
  exact le_of_mul_le_mul_left he (by positivity)

end ManovaMoments
