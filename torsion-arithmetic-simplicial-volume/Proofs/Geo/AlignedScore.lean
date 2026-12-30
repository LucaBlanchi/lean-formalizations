module

public import Proofs.Geo.Branches

/-! Only the first contributing facet retains the aligned coefficient. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace External

open Degree Profile Spectrum Stable CategoryTheory
variable {Y : SSet.{u}} {Z : SSet.{v}}

def score : Chains ℤ (grid m n) d →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun w => if Aligned w then 1 else 0)

@[simp] lemma score_unit (w : (grid m n) _⦋d⦌) :
    score (unit w) = if Aligned w then 1 else 0 := by simp [score,unit]

lemma score_branch {a b : ℕ} (f : (grid m n) _⦋d⦌ → (grid a b) _⦋d⦌) (t : Prop)
    (h : ∀ w, Aligned (cone (f w)) ↔ t ∧ Aligned w) (c : Chains ℤ (grid m n) d) :
    score (fill (push f c)) = if t then score c else 0 := by
  split
  · rename_i e
    have q : score.comp (fill.comp (push f)) = score := by
      apply on_cells
      intro i
      rw [LinearMap.comp_apply,LinearMap.comp_apply,push_unit,fill,push_unit,
        score_unit,score_unit,h]
      simp [e]
    exact LinearMap.congr_fun q c
  rename_i e
  have q : score.comp (fill.comp (push f)) = 0 := by
    apply on_cells
    intro i
    rw [LinearMap.comp_apply,LinearMap.comp_apply,push_unit,fill,push_unit,score_unit,h]
    simp [e]
  exact LinearMap.congr_fun q c

lemma first_score (J : Rule d) (e : m+n=d) :
    score (fill (applyRule J (diff _ _ (unit (apex (m+1)))) (unit (apex n)))) =
      score (J m n) := by
  rw [diff_unit,map_sum,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,map_sum,map_smul,apply_unit]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),pow_zero,one_smul]
  · erw [score_branch _ (0=0) (left_iff e 0 (by omega)),ite_eq_left rfl];rfl
  intro i hi r
  erw [score_branch _ (i=0) (left_iff e i (mem_range.mp hi)),ite_eq_right r,smul_zero]

lemma next_score (J : Rule d) (e : m+n+1=d) :
    score (fill (applyRule J (unit (apex (m+1))) (diff _ _ (unit (apex (n+1)))))) = 0 := by
  rw [diff_unit]
  simp only [map_sum,map_smul,apply_unit]
  refine sum_eq_zero fun i hi => ?_
  have h (w : (grid (m+1) n) _⦋d⦌) : Aligned (right i w) ↔ False ∧ Aligned w := by
    simp [right_absent e i (mem_range.mp hi) w]
  erw [score_branch _ False h,ite_eq_right not_false,smul_zero]

lemma last_score (J : Rule n) :
    score (fill (applyRule J (unit (apex 0)) (diff _ _ (unit (apex (n+1)))))) =
      score (J 0 n) := by
  rw [diff_unit]
  simp only [map_sum,map_smul,apply_unit]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)),pow_zero,one_smul]
  · erw [score_branch _ (0=0) (right_iff 0 (by omega)),ite_eq_left rfl];rfl
  intro i hi r
  erw [score_branch _ (i=0) (right_iff i (mem_range.mp hi)),ite_eq_right r,smul_zero]

end External

end CapVolume
