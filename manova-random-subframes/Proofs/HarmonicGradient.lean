module

public import Proofs.FrequencyPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem grad_displaced (B V : Mat ι) {x : ℝ} (hv : ∀ i j, ‖V i j‖ ≤ x) :
    grad B (V-B) ≤ Fintype.card ι*x^2 + 2*fro B*x^2 := by
  have hh (i j : ι) : 2*inner ℝ (B i j) ((V-B) i j) ≤ x^2 := by
    rw [Matrix.sub_apply,inner_sub_right,real_inner_self_eq_norm_sq]
    have h := sq_nonneg ‖B i j - V i j‖
    rw [norm_sub_sq_real] at h
    linarith only [h,pow_le_pow_left₀ (norm_nonneg _) (hv i j) 2,sq_nonneg ‖B i j‖]
  apply add_le_add
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => hh i i)
  unfold fro
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · positivity
  unfold tangent4
  linarith only [mul_le_mul_of_nonneg_left (hh i j) (sq_nonneg ‖B i j‖)]

variable {n : ℕ} [NeZero n] {U : Mat (Fin n)} {T : Finset (Fin n)}

def twoDirs (U : Mat (Fin n)) (k : Fin n) := direction U k + direction U (-k)

theorem harm_step (m : ℕ) (h : U*Uᴴ=1) (hu : ∀ i j, ‖U i j‖^2 ≤ 4/n)
    (ht : T ⊆ positiveBand n) (hs : T.card < (positiveBand n).card) :
    ∃ k ∈ positiveBand n \ T, fit (centre U (harmonics m (insert k T))) ≤
      fit (centre U (harmonics m T)) + 21400/n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hn' : 0 < (n:ℝ) := by positivity
  have hd (k i j : Fin n) : ‖direction U k i j‖ ≤ 5/n := by
    simpa only [Fintype.card_fin] using dir_small (by simpa only [Fintype.card_fin] using hu) k i j
  let B := centre U (harmonics m T)
  let A := positiveBand n \ T
  have ha : A.Nonempty := by
    rw [←card_pos,card_sdiff_of_subset ht]; omega
  let E := (harmonics m (positiveBand n))ᶜ
  let V := -(∑ k ∈ E, direction U k)
  have he (i j : Fin n) : ‖V i j‖ ≤ 10/n := by
    unfold V; rw [Matrix.neg_apply,norm_neg,Matrix.sum_apply]
    apply (norm_sum_le _ _).trans
    have hg : (E.card:ℝ) ≤ 2 := by exact_mod_cast harmonics_exceptions (n:=n) m
    refine (sum_le_card_nsmul _ _ _ (fun k _ => hd k i j)).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hg (by positivity)).trans_eq (by ring)
  have heq : ∑ k ∈ A, twoDirs U k = V-B := by
    have hz : (∑ k ∈ harmonics m (positiveBand n), direction U k) = V := by
      have hh := sum_compl_add_sum (harmonics m (positiveBand n)) (direction U)
      rw [dir_sum h] at hh
      exact eq_neg_of_add_eq_zero_right hh
    rw [←hz,harmonics_sum _ _ (Subset.refl _),show B = centre U (harmonics m T) by rfl,
        centre_sum,harmonics_sum _ _ ht,sum_sdiff_eq_sub ht,add_sub_add_left_eq_sub]
    rfl
  have hB : fro B ≤ (n:ℝ) := by simpa only [Fintype.card_fin] using centre_fro h (harmonics m T)
  have hc : ∑ k ∈ A, grad B (twoDirs U k) ≤ ∑ _k ∈ A, (300:ℝ)/n := by
    rw [grad_sum,heq]
    apply (grad_displaced _ _ he).trans
    rw [Fintype.card_fin,sum_const,nsmul_eq_mul]
    have hA : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hA)
    field_simp
    linarith
  obtain ⟨k,hk,hg⟩ := exists_le_of_sum_le ha hc
  obtain ⟨hk1,hk2⟩ := mem_sdiff.mp hk
  refine ⟨k,hk,?_⟩
  have h0 : centre U (harmonics m (insert k T)) = B + twoDirs U k := by
    unfold B twoDirs
    rw [centre_sum,centre_sum,harmonics_sum _ _ (insert_subset hk1 ht),harmonics_sum _ _ ht,
      sum_insert hk2,add_comm (direction U k + _),add_assoc]
  have hv (i j : Fin n) : ‖twoDirs U k i j‖ ≤ 10/n := by
    exact (norm_add_le _ _).trans ((add_le_add (hd k i j) (hd (-k) i j)).trans_eq (by ring))
  rw [h0]
  refine (fit_change _ _ hv).trans ?_
  rw [Fintype.card_fin]
  have h1 := mul_le_mul_of_nonneg_right hB (sq_nonneg (10/(n:ℝ)))
  have h2 : (n:ℝ)*(10/(n:ℝ))^2 + (10*n*(10/(n:ℝ))^2 +
       2*(n:ℝ)^2*(10/(n:ℝ))^4) ≤ 21100/n := by
    field_simp
    linarith
  change _ ≤ fit B + _
  rw [show 21400/(n:ℝ) = 300/n + 21100/n by ring]
  linarith only [hg,h1,h2]

end ManovaMoments
