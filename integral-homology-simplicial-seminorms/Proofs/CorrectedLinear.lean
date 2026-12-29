module

public import Proofs.MarkedMap

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Finset
open scoped Classical
noncomputable section

variable {B X : Type} {n : ℕ}

theorem d_lin (r : ℝ) (f g : C X n) : d (r • f + g) = r • d f + d g := by
  funext t
  simp only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem raw_lin (i : I) (r : ℝ) (f g : C B n) (t : Fin n → Q B) :
    raw i (r • f + g) t = r * raw i f t + raw i g t := by
  simp only [raw,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [Group B]

theorem beta_lin (i : I) (r : ℝ) (f g : C B (n+3)) :
    beta i (r • f + g) = r • beta i f + beta i g := by
  funext w
  have hh (k) : segment i (r • f + g) w k = r * segment i f w k + segment i g w k := by
    unfold segment
    split <;> simp
  simp only [beta,hh,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_neg,
    neg_add,mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem corrected_lin (r : ℝ) (f g : C B (n+3)) :
    corrected (r • f + g) = r • corrected f + corrected g := by
  funext t
  simp only [corrected,raw_lin,beta_lin,d_lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,← mul_sum]
  ring

theorem extension_linear {f g : C B (n+3)} (hf : alt f) (hg : alt g) (r : ℝ) :
    extend (r • f + g) = r • extend f + extend g := by
  unfold extend
  rw [tree_linear (by omega) hf hg,corrected_lin]

theorem restricted_zero {w : Fin (n+2) → Q B} {f : C B (n+3)}
    (ha : alt f) {i j : I} (h : inside i w) : beta j f w = 0 := by
  by_contra he
  obtain ⟨k,hk⟩ := beta_nonzero he
  by_cases hj : i = j
  · subst j
    exact outsider ha.core hk (k.succAbove_ne 0) (h _ _).1
  obtain ⟨a,b,_,_,hab⟩ := avoid_two ([] : List (Fin (n+2))) (by simp)
  exact hj (other_equal ha.core hk hab (h _ _)).symm

def primitive (b : C B (n+2)) : C (Q (Double B)) (n+2) :=
  fun t => ((∑ i, raw i (treeSum b) t) - ∑ i, beta i (treeSum (d b)) t) / 6

theorem primitive_diff (hn : 1 ≤ n) {b : C B (n+2)} (ha : alt b) :
    d (primitive b) = extend (d b) := by
  funext t
  unfold extend primitive corrected
  conv => lhs;unfold d
  simp only [← mul_assoc,div_eq_mul_inv,← sum_mul]
  congr 1
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  conv => lhs;lhs;rw [sum_comm]
  conv => lhs;rhs;rw [sum_comm]
  change (∑ i, d (raw i (treeSum b)) t) - (∑ i, d (beta i (treeSum (d b))) t) =
    (∑ i, raw i (treeSum (d b)) t) - (∑ i, d (beta i (treeSum (d b))) t)
  simp only [d_raw,d_tree (by omega) ha]

end
end ZeroSeminorm.Diagonal
