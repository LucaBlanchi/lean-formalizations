module

public import Matrices.QuarticMain
public import Matrices.QuarticD4Group

@[expose] public section

namespace Matrices
open Polynomial Finset Filter Asymptotics
open scoped Classical
noncomputable section

/-- Translation of the characteristic polynomial by one fourth of the trace. -/
def quarticDepressed (A : Mat 4) := A.charpoly.comp (X + C (A.trace/4))

def DihedralSplitting (f : ℚ[X]) : Prop :=
  Nonempty (DihedralGroup 4 ≃* Gal(f.SplittingField/ℚ)) ∧ Nat.card (Gal(f.SplittingField/ℚ)) = 8

def EvenDihedral (A : Mat 4) : Prop :=
  (quarticDepressed A).comp (-X) = quarticDepressed A ∧
  DihedralSplitting A.charpoly

theorem quarticDepressed_even {A : IntSquare 4} (ha : CenteredEven A) :
    let B := A.map (Int.castRingHom ℚ)
    (quarticDepressed B).comp (-X) = quarticDepressed B := by
  let B := A.map (Int.castRingHom ℚ)
  have ht : B.trace = (A.trace:ℚ) := by
    simp [B,Matrix.trace]
  have h (x : ℚ) : 256 * B.charpoly.eval x =
      (4*x-A.trace)^4 + (quarticB A:ℚ)*(4*x-A.trace)^2+(quarticD A:ℚ) := by
    rw [show B = A.map (Int.castRingHom ℚ) from rfl,Matrix.charpoly_map]
    simpa only [eval_mul,eval_C,eval_add,eval_pow,eval_sub,eval_X] using
      congrArg (Polynomial.eval x) (Quartic.centeredEven_poly ha)
  change (quarticDepressed B).comp (-X) = quarticDepressed B
  apply Polynomial.funext
  intro x
  simp only [quarticDepressed,eval_comp,eval_neg,eval_X,eval_add,eval_C,ht]
  apply mul_left_cancel₀ (by norm_num : (256:ℚ) ≠ 0)
  rw [h,h]
  ring

theorem quarticDihedral_spec {b : Body} {T : ℝ} {A : IntSquare 4}
    (h : A ∈ quarticDihedral b T) :
    A.map (Int.castRingHom ℚ) ∈ exceptionalIrreducibles 4 b T ∧
    EvenDihedral (A.map (Int.castRingHom ℚ)) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₃,hi⟩ := mem_filter.mp h₁
  obtain ⟨_,hr,he⟩ := mem_centeredEvenFamily.mp h₃
  refine ⟨mem_family.mpr ⟨hr,hi,?_⟩,quarticDepressed_even he,?_⟩
  · rw [Matrix.charpoly_map]
    exact Quartic.dihedral_not_full A.charpoly_monic (by simp) h₂
  · rw [Matrix.charpoly_map,show A.charpoly.map (Int.castRingHom ℚ) =
      (∏ _i : Fin 1, A.charpoly).map (algebraMap ℤ ℚ) by simp]
    exact Quartic.dihedral_group A.charpoly_monic (by simp) h₂

/-- The non-dihedral remainder, counted directly in the original matrix family. -/
def quarticExceptions (b : Body) (T : ℝ) :=
  (exceptionalIrreducibles 4 b T).filter fun A => ¬EvenDihedral A

theorem quarticExceptions_upper (b : Body) (hu : Prescribed.UniformBound 4)
    (ε : ℝ) (he : 0 < ε) :
    (fun T => ((quarticExceptions b T).card : ℝ)) =O[atTop] (fun T : ℝ => T^(12+ε)) := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (quartic_exceptional_remainder b hu ε he)
  filter_upwards with T
  have hc : (quarticDihedral b T).card ≤ ((exceptionalIrreducibles 4 b T).filter EvenDihedral).card := by
    apply card_le_card_of_injOn (fun A => A.map (Int.castRingHom ℚ))
    · exact fun _ ha => mem_filter.mpr (quarticDihedral_spec ha)
    · intro A _ B _ hab
      ext i j
      exact Int.cast_injective (α := ℚ) (congrArg (fun M => M i j) hab)
  have hh : (quarticDihedral b T).card + (quarticExceptions b T).card ≤
      (exceptionalIrreducibles 4 b T).card :=
    (Nat.add_le_add_right hc _).trans_eq (card_filter_add_card_filter_not EvenDihedral)
  have hl := (Nat.cast_le (α := ℝ)).mpr hh
  rw [Nat.cast_add] at hl
  rw [exceptional_decomposition (by decide : 0 < 4),Nat.cast_add,Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs,one_mul]
  exact le_trans (by linarith) (le_abs_self _)

end
end Matrices
