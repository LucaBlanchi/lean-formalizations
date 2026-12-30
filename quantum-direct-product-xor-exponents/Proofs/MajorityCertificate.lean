module

public import Proofs.MajorityWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Majority vectors are supported on indices of the majority color.
Opposite outputs have unit overlap. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Majority
open Finset Layers
open scoped Classical
variable {n h : ℕ} {S T : Finset (Fin n)}

abbrev Space (n : ℕ) := Fin n × Finset (Fin n)

def small (h : ℕ) (S : Finset (Fin n)) (p : Space n) :=
  if p.1 ∉ S ∧ p.2 ⊆ S then left h p.2.card else 0
def large (h : ℕ) (T : Finset (Fin n)) (p : Space n) :=
  if p.1 ∈ T ∧ p.2 ⊆ T.erase p.1 then right h (T.card-1) p.2.card else 0

theorem small_norm (hn : 2*h+1=n) (hs : S.card ≤ h) :
    dot (small h S) (small h S) ≤ (h:ℝ)+1 := by
  have he (i : Fin n) : ∑ R,small h S (i,R)*small h S (i,R) =
      if i ∈ Sᶜ then (h+1-S.card:ℝ)⁻¹ else 0 := by
    by_cases hi : i ∈ S
    · simp [small,hi]
    rw [ite_eq_left (mem_compl.mpr hi),←left_sum S hs]
    rw [show S.powerset = univ.filter (fun R => R ⊆ S) by ext;simp,sum_filter]
    refine sum_congr rfl fun R _ => ?_
    by_cases h : R ⊆ S <;>simp [small,hi,h]
  rw [dot,Fintype.sum_prod_type,sum_congr rfl (fun i _ => he i),←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin]
  have hc : (S.card:ℝ) ≤ h := by exact_mod_cast hs
  have h₁ : (n:ℝ) = 2*h+1 := by exact_mod_cast hn.symm
  rw [Nat.cast_sub (by omega : S.card ≤ n),←div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < (h+1-S.card:ℝ))]
  nlinarith only [h₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (sub_nonneg.mpr hc)]

theorem large_norm (ht : h < T.card) :
    dot (large h T) (large h T) ≤ (h:ℝ)+1 := by
  let m := T.card-1
  have hm : h ≤ m := by unfold m;omega
  have he (i : Fin n) : ∑ R,large h T (i,R)*large h T (i,R) =
      if i ∈ T then (m+1-h:ℝ)⁻¹*((h+1:ℝ)/(m+1)) else 0 := by
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi,←right_sum (T.erase i) (card_erase_of_mem hi) hm]
      rw [show (T.erase i).powerset = univ.filter (fun R => R ⊆ T.erase i) by ext;simp,sum_filter]
      refine sum_congr rfl fun R _ => ?_
      by_cases h : R ⊆ T.erase i <;>simp [large,hi,h]
    simp [large,hi]
  rw [dot,Fintype.sum_prod_type,sum_congr rfl (fun i _ => he i),←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have h₁ : (T.card:ℝ) = m+1 := by exact_mod_cast (show T.card=m+1 by unfold m;omega)
  have hc : (h:ℝ) ≤ m := by exact_mod_cast hm
  rw [h₁,mul_left_comm,mul_div_cancel₀ _ (by positivity),mul_comm,←div_eq_mul_inv]
  exact div_le_self (by positivity) (by linarith)

theorem overlap (hs : S.card ≤ h) (ht : h < T.card) :
    dot (small h S) (large h T) = 1 := by
  let m := T.card-1
  have hm : h ≤ m := by unfold m;omega
  have hl : (S ∩ T).card ≤ h := (card_le_card inter_subset_left).trans hs
  have he (i : Fin n) : ∑ R,small h S (i,R)*large h T (i,R) =
      if i ∈ T \ S then (m+1-(S ∩ T).card:ℝ)⁻¹ else 0 := by
    by_cases h₁ : i ∈ T
    · by_cases h₂ : i ∈ S
      · simp [small,h₂]
      rw [ite_eq_left (mem_sdiff.mpr ⟨h₁,h₂⟩),←mixed_sum (S ∩ T) hl hm]
      rw [show (S ∩ T).powerset = univ.filter (fun R => R ⊆ S ∩ T) by ext;simp,sum_filter]
      refine sum_congr rfl fun R _ => ?_
      by_cases hr : R ⊆ S
      · have hh : R ⊆ T.erase i ↔ R ⊆ T := by
          refine ⟨fun h => h.trans (erase_subset _ _),fun h x hx => mem_erase.mpr ⟨?_,h hx⟩⟩
          exact fun e => h₂ (e ▸ hr hx)
        by_cases hu : R ⊆ T <;>simp [small,large,h₁,h₂,hr,hu,hh,subset_inter_iff,m]
      simp [small,hr,subset_inter_iff]
    simp [large,h₁]
  rw [dot,Fintype.sum_prod_type,sum_congr rfl (fun i _ => he i),←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have he' : (T.card:ℝ) = m+1 := by exact_mod_cast (show T.card=m+1 by unfold m;omega)
  have hc : ((T \ S).card:ℝ) = m+1-(S ∩ T).card := by
    rw [←he',card_sdiff,Nat.cast_sub (card_le_card inter_subset_right)]
  have hh : ((S ∩ T).card:ℝ) ≤ m := by exact_mod_cast (hl.trans hm)
  rw [hc,mul_inv_cancel₀ (by linarith)]

end DirectProduct.Majority
