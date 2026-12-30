module

public import Proofs.BiasAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {m : Option ℕ} {k : ℕ}

theorem avg_sum {J : Type} (S : Finset J) (f : J → Bits ι → ℂ) :
    avg m p (fun b => ∑ i ∈ S, f i b) = ∑ i ∈ S, avg m p (f i) := by
  cases m with
  | none => simp only [avg,mean,mul_sum];rw [sum_comm]
  | some k => simp only [avg,layerMean,←sum_div];rw [sum_comm]

theorem avg_add (f g : Bits ι → ℂ) :
    avg m p (fun b => f b + g b) = avg m p f + avg m p g := by
  cases m with
  | none => exact mean_add ..
  | some k => simp only [avg,layerMean,sum_add_distrib,add_div]

theorem avg_mul (a : ℂ) (f : Bits ι → ℂ) :
    avg m p (fun b => a*f b) = a*avg m p f := by
  cases m with
  | none => exact mean_mul ..
  | some k => simp only [avg,layerMean,←Finset.mul_sum,mul_div_assoc]

theorem avg_const (hm : admissible (Fintype.card ι) p m) (hq : p ≤ 1) (a : ℂ) :
    avg m p (fun _ : Bits ι => a) = a := by
  cases m with
  | none => exact mean_const ..
  | some k =>
    have h : ((layer ι k).card:ℂ) ≠ 0 := by exact_mod_cast (layer_pos (admitted hm hq)).ne'
    simp only [avg,layerMean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem exchange (k : ℕ) (e : Equiv.Perm ι) (f : Bits ι → ℂ) :
    layerMean k (fun b => f (b ∘ e)) = layerMean k f := by
  unfold layerMean
  congr 1
  refine sum_bij' (fun S _ => S.map e.symm.toEmbedding) (fun S _ => S.map e.toEmbedding)
    (fun S h => by simpa [mem_layer] using h) (fun S h => by simpa [mem_layer] using h)
    (fun S _ => ?_) (fun S _ => ?_) (fun S _ => ?_)
  · ext i; simp
  · ext i; simp
  apply congrArg f
  funext i
  simp [bitsOf]

def mix (p : ℝ) (S : Finset ι) (b : Bits ι) := ∏ i ∈ S, bit p (b i)

theorem exchange_extra (k : ℕ) (p : ℝ) {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S) :
    layerMean k (fun b => bit p (b j) * mix p S b) =
      layerMean k (fun b => bit p (b i) * mix p S b) := by
  rw [←exchange k (Equiv.swap i j) (fun b => bit p (b i)*mix p S b)]
  congr 1
  funext b
  simp only [Function.comp_apply,Equiv.swap_apply_left,mix]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  have h1 : x ≠ i := fun h => hi (h ▸ hx)
  have h2 : x ≠ j := fun h => hj (h ▸ hx)
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem total_bit (hm : admissible (Fintype.card ι) p (some k))
    {S : Finset ι} (hS : S ∈ layer ι k) :
    ∑ i, bit p (bitsOf S i) = 0 := by
  have he (i : ι) : bit p (bitsOf S i) = (if i ∈ S then 1 else 0) - (p:ℂ) := by
    by_cases h : i ∈ S <;> simp [h,bitsOf,bit]
  rw [sum_congr rfl fun i _ => he i,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,
    (mem_layer S).mp hS,sub_eq_zero]
  exact_mod_cast (hm k rfl).symm


end Bias

end ManovaMoments
