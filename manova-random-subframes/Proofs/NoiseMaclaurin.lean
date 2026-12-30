module

public import Proofs.NoiseMain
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

def elementary (x : ι → ℝ) (S : Finset ι) := ∏ i ∈ S, x i

theorem point_layer (f : Finset ι → ι → ℝ) (j : ℕ) :
    (∑ S ∈ layer ι (j+1), ∑ i ∈ S, f S i) =
    ∑ S ∈ layer ι j, ∑ i ∈ univ \ S, f (insert i S) i := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2,x.2⟩)
    (fun x _ => ⟨insert x.2 x.1,x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,i⟩ h
    obtain ⟨hs,hi⟩ := mem_sigma.mp h
    change S ∈ layer ι (j+1) at hs
    change i ∈ S at hi
    simp [mem_layer,card_erase_of_mem hi,(mem_layer S).mp hs]
  · rintro ⟨S,i⟩ h
    obtain ⟨hs,hi⟩ := mem_sigma.mp h
    change S ∈ layer ι j at hs
    change i ∈ univ \ S at hi
    simp [mem_layer,card_insert_of_notMem (mem_sdiff.mp hi).2,(mem_layer S).mp hs]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ S := (mem_sigma.mp h).2
    simp [insert_erase hi]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ univ \ S := (mem_sigma.mp h).2
    simp [erase_insert (mem_sdiff.mp hi).2]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ S := (mem_sigma.mp h).2
    simp [insert_erase hi]

theorem point_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (j : ℕ) :
    0 ≤ ave (fun S => ∑ i ∈ S, ∑ l ∈ univ \ S, elementary x S*(x i-x l)) j := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  cases j with
  | zero => simp [layer]
  | succ j =>
    rw [point_layer (fun S i => ∑ l ∈ univ \ S, elementary x S*(x i-x l))]
    refine sum_nonneg fun S _ => ?_
    let f := fun i l => x i*elementary x S*(x i-x l)
    have hp : 0 ≤ pairs S f := by
      have hh := pairs_swap S f
      suffices 0 ≤ pairs S f + pairs S (fun i l => f l i) by linarith
      unfold pairs
      rw [←sum_add_distrib]
      refine sum_nonneg fun i _ => ?_
      rw [←sum_add_distrib]
      refine sum_nonneg fun l _ => ?_
      have he : 0 ≤ elementary x S := prod_nonneg fun i _ => hx i
      unfold f
      linarith only [mul_nonneg he (sq_nonneg (x i - x l))]
    refine hp.trans_eq ?_
    exact sum_congr rfl fun i hi => sum_congr rfl fun l _ => by
      simp only [f,elementary,prod_insert (mem_sdiff.mp hi).2]

theorem point_eq (x : ι → ℝ) (hs : S.card=j) :
    (∑ i ∈ S, ∑ l ∈ univ \ S, elementary x S*(x i-x l)) =
    (((Fintype.card ι:ℝ)-j)*∑ i, x i) * elementary x S -
    Fintype.card ι * move (elementary x) S := by
  have hj : j ≤ Fintype.card ι := hs ▸ card_le_univ S
  have hm : move (elementary x) S = elementary x S * ∑ i ∈ univ \ S, x i := by
    rw [move,mul_sum]
    exact sum_congr rfl fun i hi => by
      rw [elementary,prod_insert (mem_sdiff.mp hi).2,mul_comm];rfl
  simp only [←Finset.mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset
    (subset_univ S),card_univ,hs,Nat.cast_sub hj,hm]
  rw [←sum_sdiff (subset_univ S) (f:=x)]
  ring

/-- Maclaurin's upper bound on the mean of products without replacement. -/
theorem symmetric_upper [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hj : j ≤ Fintype.card ι) :
    ave (elementary x) j ≤ ((∑ i, x i)/Fintype.card ι)^j := by
  induction j with
  | zero => simp [ave,layer,elementary]
  | succ j ih =>
    have h := point_nonneg hx j
    rw [ave_congr (fun _ hs => point_eq x hs),ave_sub,ave_mul,ave_mul,ave_move _ hj] at h
    have h1 : (j:ℝ) < Fintype.card ι := by exact_mod_cast (show j < Fintype.card ι from hj)
    have h2 : (0:ℝ) < Fintype.card ι := by positivity
    rw [pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega))
      (div_nonneg (sum_nonneg fun i _ => hx i) h2.le))
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h1)
    rw [←mul_assoc,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ h2]
    linarith

end Noise

end ManovaMoments
