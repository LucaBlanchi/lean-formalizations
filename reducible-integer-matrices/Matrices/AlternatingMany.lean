module

public import Matrices.AlternatingSeedWeight
public import Matrices.AlternatingUpper

@[expose] public section

namespace Matrices
open Finset
noncomputable section
variable {b : ℕ}

def goodSeeds (b : ℕ) := (univ : Finset (AltSeed b)).filter fun u =>
  (altSeedWeight u : ℝ) ≤ 2*altSeedMean

theorem goodSeeds_many (hb : 1 ≤ b) :
    (b:ℝ)^24 ≤ 2*((goodSeeds b).card : ℝ) := by
  let s := univ \ goodSeeds b
  have he : (s.card : ℝ) + (goodSeeds b).card = (b:ℝ)^24 := by
    have hh := Finset.card_sdiff_add_card_eq_card (subset_univ (goodSeeds b))
    have ht : (univ : Finset (AltSeed b)).card = b^24 := by
      simp only [Finset.card_univ,AltSeed,Fintype.card_fun,Fintype.card_fin,← pow_mul]
    rw [ht] at hh
    exact_mod_cast hh
  have h : (s.card : ℝ) * (2*altSeedMean) ≤ altSeedMean * (b:ℝ)^24 := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ (altSeed_total hb)
    refine le_trans (b := ∑ u ∈ s, (altSeedWeight u : ℝ)) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
    apply Finset.sum_le_sum
    intro u hu
    have hh := (mem_sdiff.mp hu).2
    exact (lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩))).le
  apply le_of_mul_le_mul_left _ altSeedMean_pos
  linarith [congrArg (fun x => altSeedMean*x) he]

abbrev AltSmallLift := Fin 4 → Fin 4 → ↥(intInterval (4*altSeedMean))
def altSeedMultiplicity := Fintype.card AltSmallLift

theorem goodSeeds_card_le (b : ℕ) :
    (goodSeeds b).card ≤ (singularAlternatingRank 4 (64*b^2)).card * altSeedMultiplicity := by
  have hmem (u : AltSeed b) : altSeedForm u ∈ singularAlternatingRank 4 (64*b^2) :=
    mem_filter.mpr ⟨mem_singularAlternating.mpr ⟨altSeedForm_bound u,altSeedForm_alt u,
      altSeedForm_singular u⟩,altSeedForm_rank u⟩
  have hs (u : AltSeed b) (hu : u ∈ goodSeeds b) (i j) :
      |(altSeedLift u i j : ℝ)| ≤ 4*altSeedMean := by
    have he := (mem_filter.mp hu).2
    have hpow : (2:ℝ)^(altSeedBudget b - (altSeedSpace u).shell i) ≤ (altSeedWeight u : ℝ) := by
      rw [altSeedWeight,Nat.cast_pow,Nat.cast_ofNat]
      apply pow_le_pow_right₀ (by norm_num)
      exact single_le_sum (f := altSeedDefect b (altSeedSpace u).shell)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    linarith [altSeedLift_box u i j]
  let encode : goodSeeds b → ↥(singularAlternatingRank 4 (64*b^2)) × AltSmallLift :=
    fun u => (⟨_,hmem u.val⟩, fun i j => ⟨_,mem_intInterval.mpr (hs _ u.property i j)⟩)
  have hi : Function.Injective encode := by
    intro u v he
    have hm : altSeedForm u.val = altSeedForm v.val :=
      congrArg Subtype.val (congrArg Prod.fst he)
    have hp : altSeedSpace u.val = altSeedSpace v.val :=
      Subtype.ext (congrArg alternatingSupport hm)
    have hc : altSeedLift u.val = altSeedLift v.val := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.snd he) i) j)
    exact Subtype.ext (altSeedMatrix_inj ((altSeedLift_eq u.val).symm.trans
      (by rw [hp,hc];exact altSeedLift_eq v.val)))
  simpa only [Fintype.card_coe,Fintype.card_prod,altSeedMultiplicity] using
    Fintype.card_le_of_injective encode hi

end
end Matrices
