module

public import Proofs.SamplingEmpirical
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

omit [DecidableEq ι] in
theorem pop_range (b : Bits ι) : 0 ≤ pop b ∧ pop b ≤ Fintype.card ι :=
  ⟨Nat.cast_nonneg _,by unfold pop;exact_mod_cast card_le_univ (support b)⟩

omit [DecidableEq κ] in
theorem empty_sample (F : Matrix κ ι ℂ) (b : Bits ι) (hb : pop b = 0) (f : ℝ → ℝ) :
    sampleTest F f b = Fintype.card ι * f 0 := by
  have he : support b = ∅ := card_eq_zero.mp (by unfold pop at hb;exact_mod_cast hb)
  have he' (i : ι) : b i = false := by
    have hh : i ∉ support b := by simp [he]
    simpa [support] using hh
  have hm : mask 0 b = 0 := by simp [mask,he',bit]
  have hs : ∑ i, (subgram_psd F b).isHermitian.eigenvalues i = 0 := by
    change test (subgram_psd F b) id = 0
    rw [←spec_rt,spec_id]
    simp [subgram,hm,rt]
  have hz (i : ι) := (sum_eq_zero_iff_of_nonneg
    (fun j _ => (subgram_psd F b).eigenvalues_nonneg j)).mp hs i (mem_univ i)
  simp [sampleTest,test,hz]

omit [DecidableEq κ] in
theorem center_formula (F : Matrix κ ι ℂ) (b : Bits ι) (f : ℝ → ℝ) (a : ℝ) :
    center F f (f 0) a b = (empirical F f b - a)*pop b := by
  by_cases hb : pop b = 0
  · rw [center,empty_sample _ _ hb,hb];ring
  rw [empirical,sub_mul,div_mul_cancel₀ _ hb,center]
  ring

theorem mean_pop [Nonempty ι] (hv : Valid (Fintype.card ι) p m) :
    meanN p m (@pop ι _) = p := by
  have ht := hv.trace 1
  have hh (b : Bits ι) : rt ((mask 0 b)ᴴ * 1 * mask 0 b) = pop b := by
    rw [mask_star,Matrix.mul_one,mask_idem,pop_sum]
    simp [rt,trace,mask,bit]
  simp only [hh,rt_one,mul_div_cancel_right₀ _ (show (Fintype.card ι:ℝ) ≠ 0 by positivity)] at ht
  exact ht

omit [DecidableEq κ] in
theorem mean_center [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
    (F : Matrix κ ι ℂ) (f : ℝ → ℝ) (a : ℝ) :
    meanN p m (center F f (f 0) a) = obs p m F f - ((1-p)*f 0 + p*a) := by
  unfold center
  simp_rw [mul_comm (pop _)]
  rw [ConvexLaw.mean_add,ConvexLaw.mean_sub,ConvexLaw.mean_mul _ _ (f 0-a),mean_pop hv,
    hv.const,mul_div_cancel_left₀ _ (show (Fintype.card ι:ℝ) ≠ 0 by positivity)]
  unfold obs
  ring

end Sampling

end ManovaMoments
