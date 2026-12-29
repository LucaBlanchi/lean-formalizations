module

public import Proofs.FockEnergy

@[expose] public section

namespace ProductVolume.Fock

open Finset Equiv Singular
noncomputable section
variable {V : Type*} [Fintype V] {n : ℕ}

def horizontal : {n : ℕ} → Form V n → Prop
  | 0, _ => True
  | _+1, F => J 1 F = 0

def centered (A : Two V) := ∀ j, ∑ i, A i j = 0

omit [Fintype V] in
theorem pair_swap {F : Form V (n+2)} (h : alternating F) (i j : V) :
    I j (I i F) = -I i (I j F) := by
  ext x
  have E : put j (put i x) ∘ swap (0:Fin (n+2)) 1 = put i (put j x) := by
    funext a
    cases a using Fin.cases with
    | zero => simp;rfl
    | succ k =>
      cases k using Fin.cases with
      | zero => simp;rfl
      | succ r =>
        rw [Function.comp_apply,swap_apply_of_ne_of_ne (by simp) (by intro e; exact Fin.succ_ne_zero _ (Fin.succ_injective _ e))]
        simp
  simp only [I_apply,Pi.neg_apply]
  rw [← E,h _ (swap _ _),sgn]
  simp [Perm.sign_swap (show (0:Fin (n+2)) ≠ 1 by simp)]

theorem horizontal.contract {F : Form V (n+1)} (a : horizontal F) (h : alternating F)
    (i : V) : horizontal (I i F) := by
  cases n with
  | zero => trivial
  | succ k =>
    rw [horizontal,J_apply]
    have H := congrArg (I i (n:=k)) (show J 1 F = 0 from a)
    rw [J_apply,map_sum,map_zero] at H
    simp_rw [Pi.one_apply,one_smul] at H ⊢
    conv_lhs => arg 2;ext j;rw [pair_swap h]
    rw [sum_neg_distrib,H,neg_zero]

theorem horizontal.C {F : Form V (n+2)} (a : horizontal F) (h : alternating F)
    (A : Two V) : horizontal (C A F) := by
  cases n with
  | zero => trivial
  | succ k =>
    rw [horizontal,C_apply,map_smul,map_sum]
    have B (i : V) : J 1 (J (A i) (I i F)) = 0 := by
      rw [J_apply (A i),map_sum]
      exact sum_eq_zero fun j _ => by
        rw [map_smul,show J 1 (I j (I i F)) = 0 from
          (a.contract h i).contract (h.contract i) j,smul_zero]
    simp [B]

theorem centered.zero {A : Two V} (h : centered A) (F : Form V (n+1)) :
    ∑ i, J (A i) F = 0 := by
  simp_rw [J_apply];rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [← sum_smul,h j,zero_smul]

theorem centered.create {A : Two V} (h : centered A) (F : Form V n) :
    ∑ i, E (A i) F = 0 := by
  ext x
  simp only [Finset.sum_apply,E_apply]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => by rw [← sum_mul,← mul_sum,h (x t),mul_zero,zero_mul]

theorem column_energy {F : Form V n} (h : alternating F) (a : horizontal F) :
    dot (E 1 F) (E 1 F) = (Fintype.card V:ℝ) * dot F F := by
  cases n with
  | zero => simp [e_energy0 h]
  | succ k => simp [e_energy h,show J 1 F = 0 from a]

variable [DecidableEq V]
theorem horizontal.L {A : Two V} {F : Form V n} (a : horizontal F)
    (hA : skew A) (b : centered A) : horizontal (L A F) := by
  rw [horizontal,J_apply]
  simp only [Pi.one_apply,one_smul]
  cases n with
  | zero => simp_rw [commute0 hA];exact b.create _
  | succ k =>
    have H : ∑ i, I i F = 0 := by simpa [J_apply] using (show J 1 F = 0 from a)
    simp_rw [commute hA,sum_add_distrib,← map_sum,H,map_zero,add_zero]
    exact b.create _

theorem base_energy {F : Form V n} (h : alternating F) :
    ∑ i, dot (E (unit i) F) (E (unit i) F) =
      ((Fintype.card V:ℝ)-n)*dot F F := by
  cases n with
  | zero => simp [e_energy0 h,unit]
  | succ k =>
    have B (i : V) : J (unit i) F = I i F := by simp [J_apply,unit,ite_smul]
    simp_rw [e_energy h,B,sum_sub_distrib,slot_norm]
    have e (i : V) : ∑ j, unit i j * unit i j = 1 := by simp [unit]
    simp only [e,sum_const,card_univ,nsmul_eq_mul,Nat.cast_succ];ring

end
end ProductVolume.Fock
