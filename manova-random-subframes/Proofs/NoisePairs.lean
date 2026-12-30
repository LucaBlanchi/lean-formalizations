module

public import Proofs.NoiseMove
public import Proofs.NoiseNormalized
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

theorem pairs_eq (S : Finset ι) (f : ι → ι → ℝ) :
    pairs S f = ∑ i : ↥(univ \ S), ∑ l : ↥(univ \ S), if i=l then 0 else f i l := by
  let U := univ \ S
  rw [pairs,sum_subtype U (p:=fun x => x ∈ U) (fun _ => Iff.rfl)
    (fun i => ∑ l ∈ univ \ insert i S, f i l)]
  refine sum_congr rfl fun i _ => ?_
  have he : univ \ insert i.val S = U.filter (fun l => i.val ≠ l) := by
    ext l; simp [U,eq_comm,and_comm]
  rw [he,sum_filter,sum_subtype U (p:=fun x => x ∈ U) (fun _ => Iff.rfl)
    (fun l => if i.val≠l then f i l else 0)]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : i=l
  · subst l;simp
  have hh : i.val ≠ l.val := fun e => h (Subtype.ext e)
  rw [ite_eq_left hh,ite_eq_right h]

theorem pairs_swap (S : Finset ι) (f : ι → ι → ℝ) :
    pairs S f = pairs S (fun i l => f l i) := by
  rw [pairs_eq,pairs_eq,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by simp [eq_comm]

theorem pairs_ratio (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card < k)
    (hm : k ≤ Fintype.card κ) :
    let N := (Fintype.card ι:ℝ)-S.card
    let M := (Fintype.card κ:ℝ)-S.card
    pairs S (ratio F S) ≤ N^2-N^2/M := by
  let U := univ \ S
  let A := normalized F S
  have hc : (Fintype.card U:ℝ) = (Fintype.card ι:ℝ)-S.card := by
    rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  have he : pairs S (ratio F S) = (Fintype.card U:ℝ)^2-fro (Aᴴ*A) := by
    rw [pairs_eq]
    have hh (i l : U) : (if i=l then 0 else ratio F S i l) = 1-‖(Aᴴ*A) i l‖^2 := by
      split
      next h =>
        subst l; unfold A
        rw [normalized_diag hf hk hs,norm_one,one_pow,sub_self]
      next h => exact ratio_eq hf hk hs _ _ h
    simp only [hh,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,pow_two,fro]
    rfl
  have ht : rt (Aᴴ*A) = Fintype.card U := by
    simp [rt,trace,A,normalized_diag hf hk hs,U,card_sdiff_of_subset (subset_univ _)]
  have hp := hf.sub hk hs.le
  have hpos : 0 < rt (R F S) := by
    rw [R_trace hp]; exact sub_pos.mpr (by exact_mod_cast hs.trans_le hm)
  have hw := welch (R_proj hp) A (normalized_image hp) hpos
  rw [ht,R_trace hp,hc] at hw
  rw [he,hc]
  exact sub_le_sub_left hw _


end Noise

end ManovaMoments
