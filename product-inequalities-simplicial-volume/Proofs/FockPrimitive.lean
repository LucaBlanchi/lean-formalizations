module

public import Proofs.FockCup

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv
noncomputable section
variable {V : Type*} [Fintype V] {n : ℕ}

theorem cocycle_norm {F : Form V (n+1)} (a : alternating F) (z : E 1 F = 0) :
    dot (J 1 F) (J 1 F) = (Fintype.card V:ℝ) * dot F F := by
  have H := e_energy a 1
  simp only [z,dot_zero,Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,mul_one] at H
  exact (sub_eq_zero.mp H.symm).symm

theorem interior_closed {F : Form V (n+1)} (a : alternating F) : horizontal (J 1 F) := by
  cases n with
  | zero => trivial
  | succ k =>
    rw [horizontal,J_apply 1 F,map_sum]
    simp only [Pi.one_apply,one_smul]
    simp_rw [J_apply,Pi.one_apply,one_smul]
    have H : ∑ i, ∑ j, I j (I i F) = -∑ i, ∑ j, I j (I i F) := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => pair_swap a _ _
    ext x
    have B := congrFun H x
    rw [Pi.neg_apply] at B
    rw [Pi.zero_apply];linarith

def matrix (F : Form V 3) : Two V := fun i j => (Fintype.card V:ℝ)⁻¹ * J 1 F ![i,j]

theorem edge_matrix (F : Form V 3) :
    edge (matrix F) = (Fintype.card V:ℝ)⁻¹ • J 1 F := by
  ext x
  rw [edge,matrix,show ![x 0,x 1] = x by funext a;fin_cases a <;>rfl];rfl

theorem shift_matrix [Nonempty V] {F : Form V 3} (z : E 1 F = 0) :
    E 1 (edge (matrix F)) = F := by
  have H := carJ 1 1 F
  simp only [z,map_zero,Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,mul_one] at H
  rw [edge_matrix,map_smul,← sub_eq_zero.mp H.symm,inv_smul_smul₀]
  exact_mod_cast Fintype.card_ne_zero

theorem skew_matrix {F : Form V 3} (h : alternating F) : skew (matrix F) := by
  intro i j
  have S := h.J 1 ![j,i] (swap 0 1)
  rw [show ![j,i] ∘ ⇑(swap 0 1) = ![i,j] by funext a;fin_cases a <;>rfl,Singular.sgn] at S
  simp [Perm.sign_swap (show (0:Fin 2) ≠ 1 by decide)] at S
  rw [matrix,matrix,S,mul_neg]

theorem centered_matrix {F : Form V 3} (h : alternating F) : centered (matrix F) := by
  intro j
  have H := congrFun (show J 1 (J 1 F) = 0 from interior_closed h) ![j]
  have e (i : V) : put i ![j] = ![i,j] := by ext a; fin_cases a <;>rfl
  rw [J_apply,Finset.sum_apply] at H
  simp only [Pi.one_apply,one_smul,I_apply,e,Pi.zero_apply] at H
  simp only [matrix,← mul_sum,H,mul_zero]

theorem edge_energy (A : Two V) : dot (edge A) (edge A) = energy A := by
  have e : Singular.mass 2 = 2 := by norm_num [Singular.mass,Fintype.card_perm,Nat.factorial]
  rw [dot,e,energy]
  let a := Fin.consEquiv fun _ : Fin 2 => V
  rw [← Equiv.sum_comp a,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  let b := Equiv.funUnique (Fin 1) V
  refine Fintype.sum_equiv b _ _ ?_
  intro x
  rfl

theorem matrix_energy [Nonempty V] {F : Form V 3} (h : alternating F) (z : E 1 F = 0) :
    energy (matrix F) = dot F F / Fintype.card V := by
  rw [← edge_energy,edge_matrix,dot_smul,dot_smul',cocycle_norm h z]
  have hp : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end
end ProductVolume.Fock
