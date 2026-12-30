module

public import Proofs.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

def inside (f : Finset ι → ℝ) (j : ℕ) (S : Finset ι) := ∑ T ∈ S.powersetCard j, f T

omit [Fintype ι] in
theorem erase_inside (f : Finset ι → ℝ) (j : ℕ) (S : Finset ι) :
    (∑ i ∈ S, inside f j (S.erase i)) = ((S.card-j:ℕ):ℝ)*inside f j S := by
  have he (i : ι) : (S.erase i).powersetCard j =
      (S.powersetCard j).filter (fun T => i∉T) := by
    ext T; simp [mem_powersetCard,subset_erase,and_assoc,and_comm]
  unfold inside
  simp only [he,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨hu,hv⟩ := mem_powersetCard.mp ht
  rw [←sum_filter,show S.filter (fun i => i∉T) = S \ T by ext; simp,
    sum_const,nsmul_eq_mul,card_sdiff_of_subset hu,hv]

theorem inside_mean (f : Finset ι → ℝ) (hj : j ≤ k) (hk : k ≤ Fintype.card ι) :
    ave (inside f j) k = k.choose j * ave f j := by
  induction k, hj using Nat.le_induction with
  | base =>
    rw [Nat.choose_self,Nat.cast_one,one_mul]
    refine ave_congr fun S hs => ?_
    rw [inside,←hs,powersetCard_self,sum_singleton]
  | succ k hj ih =>
    have he := ave_erase (inside f j) hk
    have hh (S : Finset ι) (hS : S.card=k+1) :
        (∑ i ∈ S, inside f j (S.erase i)) = ((k+1-j:ℕ):ℝ)*inside f j S := by
      rw [erase_inside,hS]
    rw [ave_congr hh,ave_mul,ih (by omega)] at he
    apply mul_left_cancel₀ (by exact_mod_cast (show 0<k+1-j by omega).ne' :
      ((k+1-j:ℕ):ℝ)≠0)
    rw [he,←mul_assoc,←mul_assoc,mul_comm _ (↑((k+1).choose j):ℝ),
      ←Nat.cast_mul,←Nat.choose_mul_succ_eq]
    push_cast;ring

omit [DecidableEq ι] in
theorem ave_sum {α : Type} (s : Finset α) (f : α → Finset ι → ℝ) :
    ave (fun S => ∑ i ∈ s, f i S) k = ∑ i ∈ s, ave (f i) k := by
  simp only [ave,←Finset.sum_div]
  rw [sum_comm]

omit [DecidableEq ι] in
theorem ave_const (hk : k ≤ Fintype.card ι) (a : ℝ) :
    ave (fun _ : Finset ι => a) k = a := by
  rw [ave,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (layer_pos hk).ne']

omit [DecidableEq ι] in
theorem ave_le {f g : Finset ι → ℝ} (h : ∀ S, S.card=k → f S ≤ g S) :
    ave f k ≤ ave g k := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun S hs => h S ((mem_layer _).mp hs))
    (Nat.cast_nonneg _)


end Noise

end ManovaMoments
