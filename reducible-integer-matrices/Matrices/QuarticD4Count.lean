module

public import Matrices.QuarticNotFull
public import Matrices.QuarticIrreducible
public import Matrices.QuarticBadCount

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section

def quarticDihedral (b : Body) (T : ℝ) :=
  (quarticIrred b T).filter fun A => Quartic.Dihedral A.charpoly

def quarticNonDihedral (b : Body) (T : ℝ) :=
  (quarticIrred b T).filter fun A => ¬Quartic.Dihedral A.charpoly

theorem quarticNonDihedral_isBigO (hu : Prescribed.UniformBound 4) (b : Body) :
    (fun T => ((quarticNonDihedral b T).card : ℝ)) =O[atTop] (fun T : ℝ => T^12) := by
  obtain ⟨C,_,h⟩ := quarticBad_size hu
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  apply h ht
  intro A hA
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
  obtain ⟨h₃,hi⟩ := mem_filter.mp h₁
  obtain ⟨hb,_,he⟩ := mem_centeredEvenFamily.mp h₃
  exact ⟨hb,he,by_contra fun hg => h₂ (Quartic.dihedral_of_good he hi hg)⟩

theorem quarticDihedral_isTheta (hu : Prescribed.UniformBound 4) (b : Body) :
    (fun T => ((quarticDihedral b T).card : ℝ)) =Θ[atTop] (fun T : ℝ => T^13) := by
  have he : (fun T => ((quarticDihedral b T).card : ℝ)) =
      (fun T => ((quarticIrred b T).card : ℝ)) + (fun T => -((quarticNonDihedral b T).card : ℝ)) := by
    funext T
    rw [Pi.add_apply,← sub_eq_add_neg,eq_sub_iff_add_eq,← Nat.cast_add]
    exact congrArg Nat.cast (card_filter_add_card_filter_not (s := quarticIrred b T)
      (fun A => Quartic.Dihedral A.charpoly))
  rw [he]
  exact (quarticIrred_isTheta hu b).add_isLittleO
    ((quarticNonDihedral_isBigO hu b).trans_isLittleO
      (isLittleO_pow_pow_atTop_of_lt (by decide : 12 < 13))).neg_left

theorem quarticDihedral_le_exceptional (b : Body) (T : ℝ) :
    (quarticDihedral b T).card ≤ (exceptionalIrreducibles 4 b T).card := by
  apply card_le_card_of_injOn (fun A => A.map (Int.castRingHom ℚ))
  · intro A hA
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
    obtain ⟨h₃,hi⟩ := mem_filter.mp h₁
    refine mem_family.mpr ⟨(mem_centeredEvenFamily.mp h₃).2.1,hi,?_⟩
    rw [Matrix.charpoly_map]
    exact Quartic.dihedral_not_full A.charpoly_monic (by simp) h₂
  · intro A _ B _ hab
    ext i j
    exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)

theorem quartic_exceptional_lower (hu : Prescribed.UniformBound 4) (b : Body) :
    (fun T : ℝ => T^13) =O[atTop] (fun T =>
      ((exceptionalCount 4 b T - reducibleCount 4 b T : ℕ) : ℝ)) := by
  refine (quarticDihedral_isTheta hu b).2.trans (IsBigO.of_bound 1 ?_)
  filter_upwards with T
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _),
    one_mul,exceptional_decomposition (by decide : 0 < 4),Nat.add_sub_cancel_left]
  exact Nat.cast_le.mpr (quarticDihedral_le_exceptional b T)

end
end Matrices
