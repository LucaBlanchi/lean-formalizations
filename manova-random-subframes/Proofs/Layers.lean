module

public import Proofs.Subsets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

def layer (ι : Type) [Fintype ι] (k : ℕ) := powersetCard k (univ : Finset ι)

def ave (f : Finset ι → ℝ) (k : ℕ) : ℝ :=
  (∑ S ∈ layer ι k, f S) / (layer ι k).card

omit [DecidableEq ι] in
theorem layer_pos (hk : k ≤ Fintype.card ι) : 0 < ((layer ι k).card:ℝ) := by
  rw [layer,card_powersetCard,card_univ]
  exact_mod_cast Nat.choose_pos hk

omit [DecidableEq ι] in
theorem mem_layer (S : Finset ι) : S ∈ layer ι k ↔ S.card = k :=
  mem_powersetCard.trans ⟨And.right,fun h => ⟨subset_univ _,h⟩⟩

omit [DecidableEq ι] in
theorem ave_congr {f g : Finset ι → ℝ} (h : ∀ S : Finset ι, S.card=k → f S = g S) :
    ave f k = ave g k := by
  unfold ave
  rw [sum_congr rfl fun S hS => h S ((mem_layer S).mp hS)]

omit [DecidableEq ι] in
theorem ave_mono {f g : Finset ι → ℝ} (h : ∀ S : Finset ι, S.card=k → |f S| ≤ g S) :
    |ave f k| ≤ ave g k := by
  rw [ave,ave,abs_div,abs_of_nonneg (Nat.cast_nonneg (layer ι k).card : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun S hS => h S ((mem_layer S).mp hS))) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem ave_mul (c : ℝ) (f : Finset ι → ℝ) :
    ave (fun S => c*f S) k = c * ave f k := by
  rw [ave,ave,←Finset.mul_sum,mul_div_assoc]

omit [DecidableEq ι] in
theorem ave_sub (f g : Finset ι → ℝ) :
    ave (fun S => f S-g S) k = ave f k - ave g k := by
  rw [ave,ave,ave,sum_sub_distrib,sub_div]

theorem layer_double (f : Finset ι → ℝ) (k : ℕ) :
    (∑ S ∈ layer ι (k+1), ∑ i ∈ S, f (S.erase i)) =
    ((Fintype.card ι-k:ℕ):ℝ) * ∑ S ∈ layer ι k, f S := by
  rw [mul_sum]
  have he (S : Finset ι) (hS : S ∈ layer ι k) :
      ((Fintype.card ι-k:ℕ):ℝ) * f S = ∑ _i ∈ univ \ S, f S := by
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,(mem_layer S).mp hS]
  rw [sum_congr rfl he,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2,x.2⟩)
    (fun x _ => ⟨insert x.2 x.1,x.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨S,i⟩ h
    obtain ⟨hs,hi⟩ := mem_sigma.mp h
    change S ∈ layer ι (k+1) at hs
    change i ∈ S at hi
    simp [mem_layer,card_erase_of_mem hi,(mem_layer S).mp hs]
  · rintro ⟨S,i⟩ h
    obtain ⟨hs,hi⟩ := mem_sigma.mp h
    change S ∈ layer ι k at hs
    change i ∈ univ \ S at hi
    simp [mem_layer,card_insert_of_notMem (mem_sdiff.mp hi).2,(mem_layer S).mp hs]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ S := (mem_sigma.mp h).2
    simp [insert_erase hi]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ univ \ S := (mem_sigma.mp h).2
    simp [erase_insert (mem_sdiff.mp hi).2]

theorem ave_erase (f : Finset ι → ℝ) (hk : k < Fintype.card ι) :
    ave (fun S => ∑ i ∈ S, f (S.erase i)) (k+1) = ((k:ℝ)+1) * ave f k := by
  have he := layer_double (fun _ : Finset ι => (1:ℝ)) k
  have hh (S : Finset ι) (hS : S∈layer ι (k+1)) :
      ∑ _i ∈ S, (1:ℝ) = k+1 := by simp [(mem_layer S).mp hS]
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_one] at he
  rw [ave,ave,layer_double,←mul_div_assoc,div_eq_div_iff (layer_pos (Nat.succ_le_of_lt hk)).ne'
    (layer_pos hk.le).ne']
  linear_combination -(∑ S ∈ layer ι k, f S)*he

omit [DecidableEq ι] in
theorem ave_full (f : Finset ι → ℝ) : ave f (Fintype.card ι) = f univ := by
  have he : layer ι (Fintype.card ι) = {univ} := by
    ext S
    rw [mem_layer,mem_singleton]
    exact ⟨fun h => eq_of_subset_of_card_le (subset_univ S) (by rw [h,card_univ]),
      fun h => h ▸ card_univ⟩
  simp [ave,he]

theorem ave_weight [Nonempty ι] (w : ι → ℝ) (hk : k ≤ Fintype.card ι) :
    ave (fun S => ∑ i ∈ S, w i) k = k * ((∑ i, w i)/Fintype.card ι) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [ave_full,mul_div_cancel₀ _ (show (Fintype.card ι:ℝ)≠0 by exact_mod_cast Fintype.card_pos.ne')]
  | of_succ k hk ih =>
    let f := fun S : Finset ι => ∑ i ∈ S, w i
    have he (S : Finset ι) (hS : S.card=k+1) :
        (∑ i ∈ S, f (S.erase i)) = (k:ℝ) * f S := by
      rw [sum_congr rfl (fun i hi => (sum_erase_eq_sub (f:=w) hi)),sum_sub_distrib,
        sum_const,nsmul_eq_mul,hS,Nat.cast_add,Nat.cast_one]
      unfold f;ring
    have hh := ave_erase f hk
    rw [ave_congr he,ave_mul] at hh
    unfold f at hh
    rw [ih,Nat.cast_succ] at hh
    apply mul_left_cancel₀ (by positivity : (k:ℝ)+1≠0)
    rw [←hh];ring

end ManovaMoments
