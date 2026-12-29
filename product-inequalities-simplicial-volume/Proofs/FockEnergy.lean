module

public import Proofs.FockWedge

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv
noncomputable section
variable {V : Type*} [Fintype V] {n : ℕ}

def loss (A : Two V) (F : Form V (n+1)) :=
  ∑ i, dot (J (A i) F) (J (A i) F)

theorem loss_nonneg (A : Two V) (F : Form V (n+1)) : 0 ≤ loss A F :=
  sum_nonneg fun _ _ => positive _

theorem E_energy_sum {F : Form V (n+1)} (h : alternating F) (A : Two V) :
    ∑ i, dot (E (A i) F) (E (A i) F) = 2*energy A * dot F F - loss A F := by
  simp_rw [e_energy h, sum_sub_distrib,← sum_mul]
  unfold energy loss;ring

variable {A : Two V}
theorem sum_cancel {F : Form V (n+1)} (h : alternating F) (hA : skew A) :
    ∑ i, ∑ j, A i j * dot F (E (A j) (I i F)) = -loss A F := by
  rw [sum_comm,loss,← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => arg 1; lhs;rw [J_apply]
  rw [dot_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    rw [dot_smul,hA i j,neg_mul,dot_comm,adj (h.contract i) h]

variable [DecidableEq V]
theorem cross_energy {F : Form V (n+2)} (h : alternating F) (hA : skew A) :
    ∑ i, dot (E (A i) F) (L A (I i F)) =
      -loss A F + 2 * dot (C A F) (C A F) := by
  rw [← sum_cancel h hA]
  conv_rhs =>
    rhs;rhs;lhs
    rw [C_apply]
  rw [dot_smul,dot_sum,← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [adjoint h ((h.contract i).L _),J_apply,dot_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [commute hA,dot_add',mul_add,dot_smul,← dual ((h.contract i).contract j) h]
  rw [dot_comm (L _ _) F]

theorem norm_L {F : Form V (n+2)} (h : alternating F) (hA : skew A) :
    dot (L A F) (L A F) =
      energy A * dot F F - loss A F + dot (C A F) (C A F) := by
  conv_lhs => lhs;rw [L_apply]
  rw [dot_smul,dot_sum]
  have e (i : V) :
      dot (E (unit i) (E (A i) F)) (L A F) =
      dot (E (A i) F) (E (A i) F) + dot (E (A i) F) (L A (I i F)) := by
    rw [adjoint (h.create _) (h.L _)]
    simp [unit,commute hA,dot_add']
  simp_rw [e]
  rw [sum_add_distrib,E_energy_sum h,cross_energy h hA]
  ring

theorem norm_vacuum {F : Form V 0} (h : alternating F) (hA : skew A) :
    dot (L A F) (L A F) = energy A * dot F F := by
  conv_lhs => lhs;rw [L_apply]
  rw [dot_smul,dot_sum]
  have e (i : V) :
      dot (E (unit i) (E (A i) F)) (L A F) =
      (∑ j, A i j * A i j) * dot F F := by
    rw [adjoint (h.create _) (h.L _)]
    simp [unit,commute0 hA,e_energy0 h]
  simp_rw [e]
  rw [← sum_mul,energy];ring

end
end ProductVolume.Fock
