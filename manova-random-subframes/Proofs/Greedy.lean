module

public import Proofs.Pick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U : Mat ι} [Nonempty ι]

theorem dir_small (hu : ∀ i j, ‖U i j‖^2 ≤ 4/Fintype.card ι) (k i j : ι) :
    ‖direction U k i j‖ ≤ 5/Fintype.card ι := by
  have hn : 0 < (Fintype.card ι:ℝ) := by positivity
  rw [direction,of_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  have ht : ‖U k i‖ * ‖U k j‖ ≤ 4/Fintype.card ι := by
    linarith [sq_nonneg (‖U k i‖-‖U k j‖), hu k i,hu k j]
  have hh : ‖if i=j then ((1/(Fintype.card ι:ℝ):ℝ):ℂ) else 0‖ ≤ 1/Fintype.card ι := by
    split
    · simp
    simp
  exact (add_le_add ht hh).trans_eq (by ring)

omit [Nonempty ι] in
theorem fit_change (B V : Mat ι) {x : ℝ} (hv : ∀ i j, ‖V i j‖ ≤ x) :
    fit (B+V) ≤ fit B + grad B V + Fintype.card ι*x^2 +
      (10*fro B*x^2 + 2*(Fintype.card ι:ℝ)^2*x^4) := by
  have hd : diagEnergy (B+V) ≤ diagEnergy B + (∑ i, 2*inner ℝ (B i i) (V i i)) +
      Fintype.card ι*x^2 := by
    have hh := sum_le_sum (s:=univ) (fun i _ => add_le_add
      (le_refl (‖B i i‖^2 + 2*inner ℝ (B i i) (V i i)))
      (pow_le_pow_left₀ (norm_nonneg _) (hv i i) 2))
    simpa only [diagEnergy,Matrix.add_apply,norm_add_sq_real,sum_add_distrib,sum_const,
      card_univ,nsmul_eq_mul] using hh
  have hf (i j : ι) :
      edgeCost (B+V) i j ≤ edgeCost B i j + (if i=j then 0 else tangent4 (B i j) (V i j)) +
        (10*‖B i j‖^2*x^2+2*x^4) := by
    by_cases h : i=j
    · simp only [edgeCost,h,ite_true,zero_add];positivity
    simp only [edgeCost,ite_eq_right h,Matrix.add_apply,tangent4]
    linarith only [fourth_estimate (B i j) (V i j),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i j) 2) (sq_nonneg ‖B i j‖),
      pow_le_pow_left₀ (norm_nonneg _) (hv i j) 4]
  have hh := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => hf i j))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←Finset.sum_mul,←Finset.mul_sum] at hh
  unfold fit grad fro offFourth
  unfold edgeCost at hh
  linarith only [hh,hd]

theorem fit_step (h : U*Uᴴ=1) (hu : ∀ i j, ‖U i j‖^2 ≤ 4/Fintype.card ι)
    (S : Finset ι) (hs : S.card < Fintype.card ι) :
    ∃ k ∉ S, fit (centre U (insert k S)) ≤ fit (centre U S)+1525/Fintype.card ι := by
  have hn : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hn' : 0 < (Fintype.card ι:ℝ) := by positivity
  have ht : (univ \ S).Nonempty := by
    rw [←card_pos,card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_pos_of_lt hs
  have he : ∑ k ∈ univ \ S, grad (centre U S) (direction U k) ≤ ∑ _k ∈ univ \ S, (0:ℝ) := by
    rw [sum_const_zero,grad_sum,sum_sdiff_eq_sub (subset_univ _),dir_sum h,zero_sub,←centre_sum]
    exact grad_neg _
  obtain ⟨k,hk,hg⟩ := exists_le_of_sum_le ht he
  have hks := (mem_sdiff.mp hk).2
  refine ⟨k,hks,?_⟩
  have h0 : centre U (insert k S) = centre U S + direction U k := by
    rw [centre_sum,centre_sum,sum_insert hks,add_comm]
  rw [h0]
  refine (fit_change _ _ (dir_small hu k)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (centre_fro h S) (sq_nonneg (5/(Fintype.card ι:ℝ)))
  have h2 : (Fintype.card ι:ℝ)*(5/(Fintype.card ι:ℝ))^2 +
      (10*Fintype.card ι*(5/(Fintype.card ι:ℝ))^2 +
       2*(Fintype.card ι:ℝ)^2*(5/(Fintype.card ι:ℝ))^4) ≤ 1525/Fintype.card ι := by
    field_simp
    linarith
  linarith only [hg,h1,h2]

theorem fit_choose (h : U*Uᴴ=1) (hu : ∀ i j, ‖U i j‖^2 ≤ 4/Fintype.card ι)
    (m : ℕ) (hm : m ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card=m ∧ fit (centre U S) ≤ (m:ℝ)*(1525/Fintype.card ι) := by
  induction m with
  | zero =>
    refine ⟨∅,rfl,?_⟩
    simp [centre_sum,fit,diagEnergy,offFourth]
  | succ m ih =>
    obtain ⟨S,hs,hb⟩ := ih (by omega)
    obtain ⟨k,hk,ht⟩ := fit_step h hu S (by omega)
    refine ⟨insert k S,by rw [card_insert_of_notMem hk,hs],?_⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ht.trans (add_le_add hb le_rfl)

end ManovaMoments
