module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Matrices.QuarticFibers
public import Matrices.SplitUpper

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section

def quarticIrred (b : Body) (T : ℝ) :=
  (centeredEvenFamily b T).filter fun A => Irreducible (A.map (Int.castRingHom ℚ)).charpoly

def quarticRed (b : Body) (T : ℝ) :=
  (centeredEvenFamily b T).filter fun A => ¬Irreducible (A.map (Int.castRingHom ℚ)).charpoly

theorem quarticRed_bound (hu : Prescribed.UniformBound 4) (b : Body) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 2 ≤ T →
      ((quarticRed b T).card : ℝ) ≤ (splitCount 4 b T : ℝ) + C * T^10 := by
  obtain ⟨C,hC,h⟩ := quarticSquare_count hu
  refine ⟨C,hC,?_⟩
  intro T ht
  let s := quarticRed b T
  let p (A : IntSquare 4) := CoprimeSplit (A.map (Int.castRingHom ℚ)).charpoly
  have hs : (s.filter p).card ≤ splitCount 4 b T := by
    apply card_le_card_of_injOn (fun A => A.map (Int.castRingHom ℚ))
    · intro A hA
      obtain ⟨ha,hp⟩ := mem_filter.mp hA
      exact mem_family.mpr ⟨(mem_centeredEvenFamily.mp (mem_filter.mp ha).1).2.1,hp⟩
    · intro A _ B _ hab
      ext i j
      exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)
  have he := h ht (s.filter fun A => ¬p A) (by
    intro A hA
    obtain ⟨ha,hp⟩ := mem_filter.mp hA
    obtain ⟨hb,hr⟩ := mem_filter.mp ha
    obtain ⟨hu',hv,hw⟩ := mem_centeredEvenFamily.mp hb
    exact ⟨hu',(centeredEven_reducible hw hv hr).resolve_left hp⟩)
  change (s.card : ℝ) ≤ _
  rw [← card_filter_add_card_filter_not (s := s) p,Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr hs) he

theorem quarticRed_isLittleO (hu : Prescribed.UniformBound 4) (b : Body) :
    (fun T => ((quarticRed b T).card : ℝ)) =o[atTop] (fun T : ℝ => T^13) := by
  obtain ⟨C,hC,h⟩ := quarticRed_bound hu b
  obtain ⟨D,hD,hd⟩ := splitCount_upper 4 b
  have h₁ : (fun T : ℝ => D*(T^12 * Real.log T)) =o[atTop] (fun T : ℝ => T^13) := by
    have hh := ((isBigO_refl (fun T : ℝ => T^12) atTop).mul_isLittleO
      Real.isLittleO_log_id_atTop).const_mul_left D
    simpa only [id_eq,← pow_succ] using hh
  have h₂ : (fun T : ℝ => C*T^10) =o[atTop] (fun T : ℝ => T^13) :=
    (isLittleO_pow_pow_atTop_of_lt (by decide : 10 < 13)).const_mul_left C
  apply IsBigO.trans_isLittleO _ (h₁.add h₂)
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (2:ℝ)] with T ht
  have he : (splitCount 4 b T : ℝ) ≤ D*T^12*Real.log T := hd ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),one_mul]
  exact ((h ht).trans (add_le_add_left (by rw [← mul_assoc];exact he) _)).trans (le_abs_self _)

theorem quarticIrred_isTheta (hu : Prescribed.UniformBound 4) (b : Body) :
    (fun T => ((quarticIrred b T).card : ℝ)) =Θ[atTop] (fun T : ℝ => T^13) := by
  have he : (fun T => ((quarticIrred b T).card : ℝ)) =
      (fun T => ((centeredEvenFamily b T).card : ℝ)) + (fun T => -((quarticRed b T).card : ℝ)) := by
    funext T
    rw [Pi.add_apply,← sub_eq_add_neg,eq_sub_iff_add_eq,← Nat.cast_add]
    exact congrArg Nat.cast (card_filter_add_card_filter_not (s := centeredEvenFamily b T) (fun A => Irreducible (A.map (Int.castRingHom ℚ)).charpoly))
  rw [he]
  exact (centeredEvenFamily_isTheta b).add_isLittleO (quarticRed_isLittleO hu b).neg_left

end
end Matrices
