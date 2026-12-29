module

public import Proofs.FockHorizontal

@[expose] public section

namespace ProductVolume.Fock

open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

def P (i : V) (G : Form V n) :=
  E (unit i) G - (Fintype.card V:ℝ)⁻¹ • E 1 G

theorem unit_sum (G : Form V n) : ∑ i, E (unit i) G = E 1 G := by
  simpa only [Pi.one_apply,one_smul] using ei 1 G

theorem orth [Nonempty V] {G : Form V n} (hg : alternating G) (a : horizontal G) :
    ∑ i, dot (P i G) (P i G) = ((Fintype.card V:ℝ)-1-n)*dot G G := by
  have H (i : V) := dot_comm (E (unit i) G) (E 1 G)
  simp only [P,dot_sub,dot_sub',dot_smul,dot_smul',H]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    ← dot_sum',unit_sum,base_energy hg,column_energy hg a]
  have hp : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  ring

variable {A : Two V} {F : Form V (n+2)}

theorem hit (hA : skew A) (b : centered A) (hf : alternating F) {G : Form V n}
    (hg : alternating G) :
    ∑ i, dot (P i G) (J (A i) F) = -2 * dot G (C A F) := by
  simp only [P,dot_sub,sum_sub_distrib,← dot_sum' _ (_ • _), b.zero F,dot_zero',sub_zero]
  rw [C_apply,dot_smul',dot_sum',← mul_assoc,show (-2:ℝ)*(1/2) = -1 by norm_num,
    neg_one_mul,← sum_neg_distrib]
  have E' (i : V) : dot (E (unit i) G) (J (A i) F) =
      ∑ j, A i j * dot G (I i (I j F)) := by
    conv_lhs => rhs; rw [J_apply]
    rw [dot_sum']
    refine sum_congr rfl fun j _ => ?_
    rw [dot_smul',adjoint hg (hf.contract j)]
    simp [unit]
  simp_rw [E'];rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [J_apply,dot_sum',← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [hA i j,neg_mul,dot_smul']

theorem loss_bound [Nonempty V] (hA : skew A) (b : centered A) (hf : alternating F)
    (a : horizontal F) (t : ℝ) :
    0 ≤ loss A F - 4*t*dot (C A F) (C A F) +
      t^2 * ((Fintype.card V:ℝ)-1-n)*dot (C A F) (C A F) := by
  let G := C A F
  have H (i : V) : 0 ≤ dot (J (A i) F) (J (A i) F) + (2*t) *
      dot (P i G) (J (A i) F) + t^2*dot (P i G) (P i G) := by
    have B := positive (J (A i) F + t • P i G)
    simp only [dot_add,dot_add',dot_smul,dot_smul',dot_comm (J (A i) F) (P i G)] at B
    linarith
  have H' := sum_nonneg (s:=univ) (fun i _ => H i)
  unfold G at H'
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    hit hA b hf (hf.C _),orth (hf.C _) (a.C hf _)] at H'
  unfold loss
  linarith

end
end ProductVolume.Fock
