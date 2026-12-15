module

public import Matrices.AlternatingSeedCount

@[expose] public section

namespace Matrices
open Finset
noncomputable section
variable {b : ℕ}

def altSeedWeight (u : AltSeed b) : ℕ := 2^(∑ i, altSeedDefect b (altSeedSpace u).shell i)
def altSeedMean : ℝ := altSeedConst * altSeedLoss^24 * 2^4

theorem altSeedMean_pos : 0 < altSeedMean := by
  have h : 0 < altSeedConst := by decide
  have hl := zero_lt_one.trans_le altSeedLoss_ge
  unfold altSeedMean
  positivity

theorem altSeed_total (hb : 1 ≤ b) :
    ∑ u : AltSeed b, (altSeedWeight u : ℝ) ≤ altSeedMean * (b:ℝ)^24 := by
  let f (u : AltSeed b) := (altSeedSpace u).shell
  let S := univ.image f
  let D := altSeedDefect b
  have hs (m) (hm : m ∈ S) : ∀ i, m i ≤ altSeedBudget b := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hm
    exact altSeedShell_le u
  have hi : Set.InjOn D (S : Set (Fin 4 → ℕ)) := by
    intro m hm p hp he
    funext i
    have hh : altSeedBudget b - m i = altSeedBudget b - p i := congrFun he i
    have h := hs m hm i
    have k := hs p hp i
    omega
  have hu : ∑ m ∈ S, (1/2:ℝ)^(∑ i, D m i) ≤ 2^4 := by
    have hh := altGeometric_sum (S.image D)
    rwa [sum_image hi] at hh
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hl : (2:ℝ)^altSeedBudget b ≤ altSeedLoss*b :=
    alternatingShell_le (one_le_mul_of_one_le_of_one_le altSeedLoss_ge hb')
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := S) (g := f)
    (fun _ h => mem_image_of_mem _ h)]
  calc
    _ ≤ ∑ m ∈ S, altSeedConst * 2^(24*altSeedBudget b) * (1/2:ℝ)^(∑ i, D m i) := by
      apply sum_le_sum
      intro m hm
      let s := univ.filter (fun u => f u = m)
      have hh (u) (h : u ∈ s) : (altSeedSpace u).shell = m := (mem_filter.mp h).2
      refine le_trans ?_ (altSeed_fixed_size s m hh (hs m hm))
      rw [← nsmul_eq_mul,← Finset.sum_const]
      exact le_of_eq (sum_congr rfl fun u h => by rw [altSeedWeight,hh u h];norm_cast)
    _ ≤ altSeedConst * (altSeedLoss*b)^24 * (2:ℝ)^4 := by
      rw [← mul_sum, Nat.mul_comm 24, pow_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 24)
        (by positivity)) hu (sum_nonneg (by intros; positivity)) (by positivity)
    _ = _ := by unfold altSeedMean;rw [mul_pow];ring

end
end Matrices
