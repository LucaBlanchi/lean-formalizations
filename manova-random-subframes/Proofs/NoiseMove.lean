module

public import Proofs.NoiseChoose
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

def move (f : Finset ι → ℝ) (S : Finset ι) := ∑ i ∈ univ \ S, f (insert i S)

theorem move_total (f : Finset ι → ℝ) (j : ℕ) :
    (∑ S ∈ layer ι j, move f S) = ((j:ℝ)+1)*∑ T ∈ layer ι (j+1), f T := by
  rw [mul_sum]
  have he (T : Finset ι) (hT : T∈layer ι (j+1)) :
      ((j:ℝ)+1)*f T = ∑ _i ∈ T, f T := by
    rw [sum_const,nsmul_eq_mul,(mem_layer T).mp hT,Nat.cast_succ]
  unfold move
  rw [sum_congr rfl he,Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1,x.2⟩)
    (fun x _ => ⟨x.1.erase x.2,x.2⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨S,i⟩ h
    obtain ⟨hs,hi⟩ := mem_sigma.mp h
    change S ∈ layer ι j at hs
    change i ∈ univ \ S at hi
    simp [mem_layer,card_insert_of_notMem (mem_sdiff.mp hi).2,(mem_layer S).mp hs]
  · rintro ⟨S,i⟩ h
    obtain ⟨hs,hi⟩ := mem_sigma.mp h
    change S ∈ layer ι (j+1) at hs
    change i ∈ S at hi
    simp [mem_layer,card_erase_of_mem hi,(mem_layer S).mp hs]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ univ \ S := (mem_sigma.mp h).2
    simp [erase_insert (mem_sdiff.mp hi).2]
  · rintro ⟨S,i⟩ h
    have hi : i ∈ S := (mem_sigma.mp h).2
    simp [insert_erase hi]

theorem move_const (a : ℝ) (hs : S.card=j) :
    move (fun _ => a) S = ((Fintype.card ι:ℝ)-j)*a := by
  have hj : j ≤ Fintype.card ι := hs ▸ card_le_univ S
  rw [move,sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,hs,Nat.cast_sub hj]

theorem ave_move (f : Finset ι → ℝ) (hj : j < Fintype.card ι) :
    ave (move f) j = ((Fintype.card ι:ℝ)-j)*ave f (j+1) := by
  have he := move_total (fun _ : Finset ι => 1) j
  rw [sum_congr rfl (fun S hs => move_const 1 ((mem_layer _).mp hs)),sum_const,
    nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_one,mul_one] at he
  rw [ave,ave,move_total,←mul_div_assoc,div_eq_div_iff (layer_pos hj.le).ne'
    (layer_pos (Nat.succ_le_of_lt hj)).ne']
  linear_combination -(∑ S ∈ layer ι (j+1), f S)*he

def pairs (S : Finset ι) (f : ι → ι → ℝ) :=
  ∑ i ∈ univ \ S, ∑ l ∈ univ \ insert i S, f i l

theorem pairs_const (a : ℝ) (hs : S.card=j) (hj : j+1 ≤ Fintype.card ι) :
    pairs S (fun _ _ => a) = (Fintype.card ι-j:ℝ)*(Fintype.card ι-j-1:ℝ)*a := by
  have he (i) (hi : i ∈ univ \ S) : (∑ _l ∈ univ \ insert i S, a) =
      ((Fintype.card ι:ℝ)-j-1)*a := by
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,
      card_insert_of_notMem (mem_sdiff.mp hi).2,hs,Nat.cast_sub hj,Nat.cast_succ]
    ring
  rw [pairs,sum_congr rfl he,sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,hs,Nat.cast_sub (by omega),mul_assoc]


end Noise

end ManovaMoments
