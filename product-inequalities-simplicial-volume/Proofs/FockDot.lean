module

public import Proofs.FockAlt

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv Singular
noncomputable section
variable {V : Type*} [Fintype V] {n : ℕ}

def dot (F G : Form V n) := (∑ x, F x * G x) / mass n

theorem dot_comm (F G : Form V n) : dot F G = dot G F := by
  unfold dot; simp_rw [mul_comm (F _)]

theorem positive (F : Form V n) : 0 ≤ dot F F := by
  apply div_nonneg _ (mass_pos _).le
  exact sum_nonneg fun i _ => mul_self_nonneg _

@[simp] theorem dot_zero (F : Form V n) : dot 0 F = 0 := by simp [dot]
@[simp] theorem dot_zero' (F : Form V n) : dot F 0 = 0 := by simp [dot]

theorem dot_add (F G H : Form V n) : dot (F+G) H = dot F H + dot G H := by
  simp [dot,add_mul,sum_add_distrib,add_div]
theorem dot_add' (F G H : Form V n) : dot F (G+H) = dot F G + dot F H := by
  simp [dot,mul_add,sum_add_distrib,add_div]
theorem dot_sub (F G H : Form V n) : dot (F-G) H = dot F H - dot G H := by
  simp [dot,sub_mul,sum_sub_distrib,sub_div]
theorem dot_sub' (F G H : Form V n) : dot F (G-H) = dot F G - dot F H := by
  simp [dot,mul_sub,sum_sub_distrib,sub_div]
theorem dot_smul (a : ℝ) (F G : Form V n) : dot (a • F) G = a * dot F G := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_div_assoc]
theorem dot_smul' (a : ℝ) (F G : Form V n) : dot F (a • G) = a * dot F G := by
  rw [dot_comm,dot_smul,dot_comm]
theorem dot_sum {α : Type*} (s : Finset α) (F : α → Form V n) (G : Form V n) :
    dot (∑ i ∈ s, F i) G = ∑ i ∈ s, dot (F i) G := by
  simp only [dot,Finset.sum_apply,sum_mul,div_eq_mul_inv,sum_mul,mul_assoc];rw [sum_comm]
theorem dot_sum' {α : Type*} (s : Finset α) (F : Form V n) (G : α → Form V n) :
    dot F (∑ i ∈ s, G i) = ∑ i ∈ s, dot F (G i) := by
  simp only [dot,Finset.sum_apply,mul_sum,div_eq_mul_inv,sum_mul,mul_assoc];rw [sum_comm]

theorem dot_total {F G : Form V n} (hg : alternating G) :
    dot (total F) G = ∑ x, F x * G x := by
  rw [dot,div_eq_iff (mass_pos _).ne']
  have he (σ : Perm (Fin n)) :
      ∑ x, sgn σ * F (x ∘ σ) * G x = ∑ x, F x * G x := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl V)) _ _ ?_
    intro x
    change _ = F (x ∘ σ) * G (x ∘ σ)
    rw [hg x];ring
  simp only [total,sum_mul]
  rw [sum_comm];simp_rw [he];rw [sum_const,card_univ,nsmul_eq_mul,mul_comm,← sum_mul];rfl

theorem adjoint {F : Form V n} {G : Form V (n+1)} (hf : alternating F) (hg : alternating G)
    (v : V → ℝ) :
    dot (E v F) G = ∑ i, v i * dot F (I i G) := by
  have E' : total (fun y : Fin (n+1) → V => v (y 0) * F (y ∘ Fin.succ)) =
      mass n • E v F := by
    cases n with
    | zero =>
      ext x
      have h := total_eq (F:=fun y : Fin (0+1) → V => v (y 0) * F (y ∘ Fin.succ))
        (by intro y σ;rw [show σ = 1 by ext;omega];simp [sgn])
      rw [h,Pi.smul_apply,Pi.smul_apply,E_apply,Fin.sum_univ_one,Fin.succAbove_zero,
          Fin.val_zero,pow_zero,one_mul]
      simp [mass]
    | succ k =>
      ext x
      rw [total_head,total_eq hf,map_smul]
  have H := dot_total (F:=fun y : Fin (n+1) → V => v (y 0) * F (y ∘ Fin.succ)) hg
  rw [E',dot_smul] at H
  apply mul_left_cancel₀ (mass_pos n).ne'
  rw [H,← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n+1) => V),Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dot,mul_left_comm,mul_div_cancel₀ _ (mass_pos _).ne',mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change v (put i x 0) * F (put i x ∘ Fin.succ) * G (put i x) = _
  rw [put_zero,show put i x ∘ Fin.succ = x by ext;simp,I_apply,mul_assoc]

end
end ProductVolume.Fock
