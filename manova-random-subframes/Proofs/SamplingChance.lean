module

public import Proofs.SamplingBinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

def chance (p : ℝ) (m : Option ℕ) (A : Set (Bits ι)) :=
  (Fintype.card ι:ℝ) * meanN p m (A.indicator (fun _ => 1))

variable [Nonempty ι] {A B : Set (Bits ι)} (hv : Valid (Fintype.card ι) p m)
include hv

theorem chance_mono (h : A ⊆ B) : chance p m A ≤ chance p m B := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply hv.mono
  intro b
  simp only [Set.indicator]
  split <;> split
  · exact le_rfl
  · exact False.elim (by apply ‹b ∉ B›;exact h ‹b ∈ A›)
  · exact zero_le_one
  exact le_rfl

theorem chance_pos (A : Set (Bits ι)) : 0 ≤ chance p m A := by
  have hh : meanN p m (fun _ : Bits ι => 0) ≤ meanN p m (A.indicator (fun _ => 1)) :=
    hv.mono fun b => by simp [Set.indicator];split <;> simp
  rw [hv.const,zero_div] at hh
  exact mul_nonneg (by positivity) hh

theorem chance_union (A B : Set (Bits ι)) :
    chance p m (A ∪ B) ≤ chance p m A + chance p m B := by
  rw [chance,chance,chance,←mul_add,←ConvexLaw.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hv.mono
  intro b
  by_cases ha : b∈A <;> by_cases hb : b∈B <;> simp [ha,hb]

theorem chance_bound (A : Set (Bits ι)) :
    chance p m A ≤ (Fintype.card ι+1:ℝ) * E p (A.indicator (fun _ => 1)) := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hf (b : Bits ι) : 0 ≤ f b := by unfold f;by_cases h : b ∈ A <;> simp [h]
  have hp := hv.hp
  have hq := hv.hq
  have hh := E_pos (p:=p) ⟨hp.le,hq.le⟩ hf
  cases m with
  | none =>
    rw [chance,meanN]
    rw [mul_div_cancel₀ _ hn.ne']
    exact le_mul_of_one_le_left hh (by simp)
  | some k =>
    have hk := hv.count k rfl
    have hc := (layer_pos (hv.size (k:=k) rfl)).ne'
    let g : Finset ι → ℝ := fun S => f (bitsOf S)
    have hs : bin (Fintype.card ι) p k * ave g k ≤ E p f := by
      have he : E p f = ∑ S, p^S.card * (1-p)^(Fintype.card ι-S.card)*g S := by
        simpa only [g,show ∀ b : Bits ι, bitsOf (support b) = b from (subsets ι).left_inv]
          using bern_sum p g
      rw [he]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (layer ι k))
        (fun S _ _ => mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hq.le) _))
          (hf (bitsOf S))))
      rw [sum_congr rfl fun S hS => show p^S.card*(1-p)^(Fintype.card ι-S.card)*g S =
        p^k*(1-p)^(Fintype.card ι-k)*g S by rw [(mem_layer _).mp hS],←Finset.mul_sum]
      rw [ave,bin,←show (layer ι k).card = (Fintype.card ι).choose k by
        rw [layer,card_powersetCard,card_univ]]
      apply le_of_eq
      field_simp
    rw [chance,meanN]
    rw [mul_div_cancel₀ _ hn.ne']
    have hv' : 0 ≤ ave g k := div_nonneg (sum_nonneg fun S _ => hf (bitsOf S)) (by positivity)
    apply le_trans (le_mul_of_one_le_left hv' (bin_peak hp hq hk))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)

end Sampling

end ManovaMoments
