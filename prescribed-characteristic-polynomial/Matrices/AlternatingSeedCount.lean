module

public import Matrices.AlternatingSeedLift
public import Matrices.AlternatingDecay

@[expose] public section

namespace Matrices
open Matrix Finset
noncomputable section
variable {b : ℕ}

def altSeedDefect (b : ℕ) (m : Fin 4 → ℕ) (i : Fin 4) := altSeedBudget b - m i

def altSeedConst : ℕ := ((2*(2*4)+1)^4)^6 * ((2*(2*4)+1)^4)^4

theorem altSeed_fixed_size (s : Finset (AltSeed b)) (m : Fin 4 → ℕ)
    (hs : ∀ u ∈ s, (altSeedSpace u).shell = m) (hm : ∀ i, m i ≤ altSeedBudget b) :
    (s.card : ℝ) * (2:ℝ)^(∑ i, altSeedDefect b m i) ≤
      altSeedConst * 2^(24*altSeedBudget b) * (1/2:ℝ)^(∑ i, altSeedDefect b m i) := by
  let d := altSeedDefect b m
  let encode : s → AltFrameBox 6 m × AltFrameBox 4 d := fun u =>
    (fun j i => ⟨(altSeedSpace u.val).basis.B i j,mem_intInterval.mpr (by
      have hh := (altSeedSpace u.val).column_bound i j
      rw [hs _ u.property] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))⟩,
     fun j i => ⟨altSeedLift u.val j i,mem_intInterval.mpr (by
      have hh := altSeedLift_box u.val j i
      rw [hs _ u.property] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))⟩)
  have hi : Function.Injective encode := by
    intro u v he
    have hh : (altSeedSpace u.val).basis.B = (altSeedSpace v.val).basis.B := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.fst he) j) i)
    have hc : altSeedLift u.val = altSeedLift v.val := by
      ext i j
      exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.snd he) i) j)
    exact Subtype.ext (altSeedMatrix_inj ((altSeedLift_eq u.val).symm.trans
      (by rw [hh,hc];exact altSeedLift_eq v.val)))
  have hcard := Fintype.card_le_of_injective encode hi
  rw [Fintype.card_prod,Fintype.card_coe] at hcard
  have hh := hcard.trans (Nat.mul_le_mul (altFrameBox_card 6 m) (altFrameBox_card 4 d))
  have hd : (∑ i, m i) + (∑ i, d i) = 4*altSeedBudget b := by
    rw [← sum_add_distrib]
    simp [d,altSeedDefect, Nat.add_sub_of_le (hm _)]
  rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
  have he : s.card * 2^(∑ i, d i) * 2^(∑ i, d i) ≤ altSeedConst * 2^(24*altSeedBudget b) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans ?_
    have hp : 6 * (∑ i, m i) + 4*(∑ i, d i) + (∑ i, d i) + (∑ i, d i) =
        24*altSeedBudget b := by omega
    rw [← hp, pow_add, pow_add 2 (_+_), pow_add]
    unfold altSeedConst
    exact le_of_eq (by ring)
  exact_mod_cast he

end
end Matrices
