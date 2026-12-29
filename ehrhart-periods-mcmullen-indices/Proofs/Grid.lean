module

public import Proofs.Geometry
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
variable {ι : Type} {x y : ι → ℝ} {P Q : Set (ι → ℝ)} {D : ℕ}

namespace Grid
theorem zero : Grid (0 : ι → ℝ) := fun i => ⟨0, by simp⟩
theorem add (h : Grid x) (k : Grid y) : Grid (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := k i
  exact ⟨a+b,by simp [ha,hb]⟩
theorem sub (h : Grid x) (k : Grid y) : Grid (x-y) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  obtain ⟨b,hb⟩ := k i
  exact ⟨a-b,by simp [ha,hb]⟩
theorem mul (h : Grid x) (D : ℕ) : Grid ((D:ℝ) • x) := by
  intro i
  obtain ⟨a,ha⟩ := h i
  exact ⟨D*a,by simp [ha]⟩
theorem neg (h : Grid x) : Grid (-x) := by simpa using zero.sub h
end Grid

namespace Polytope
theorem compact (h : Polytope P D) : IsCompact P := by
  obtain ⟨V,rfl,_⟩ := h
  exact V.finite_toSet.isCompact_convexHull ℝ

theorem convex (h : Polytope P D) : Convex ℝ P := by
  obtain ⟨V,rfl,_⟩ := h
  exact convex_convexHull _ _

theorem integral (h : Polytope P 1) (D : ℕ) : Polytope P D := by
  obtain ⟨V,rfl,hV⟩ := h
  refine ⟨V,rfl,fun x hx => Grid.mul ?_ D⟩
  simpa using hV x hx

end Polytope

variable [Fintype ι]
open Finset
theorem bound_points (hp : IsCompact P) :
    ∃ B : ℕ, ∀ n : ℕ, (points P n).Finite ∧
      (points P n).ncard ≤ (2 * B * n + 1)^Fintype.card ι := by
  classical
  obtain ⟨r, hr⟩ := (hp.image (continuous_norm (E:=ι → ℝ))).bddAbove
  obtain ⟨B,hB⟩ := exists_nat_gt r
  refine ⟨B,fun n => ?_⟩
  let box := Icc (-((B:ℤ)*n)) ((B:ℤ)*n)
  let f : (ι → box) → (ι → ℝ) := fun z i => ((z i).val:ℝ)
  have incl : points P n ⊆ Set.range f := by
    rintro x ⟨gx,y,hy,rfl⟩
    choose z hz using gx
    have h : ∀ i, z i ∈ box := by
      intro i
      have he : |y i| ≤ (B:ℝ) := calc
        _ ≤ ‖y‖ := by simpa using norm_le_pi_norm y i
        _ ≤ r := hr (Set.mem_image_of_mem _ hy)
        _ ≤ _ := hB.le
      have hz' := hz i
      simp only [Pi.smul_apply,smul_eq_mul] at hz'
      have h' : |(z i:ℝ)| ≤ B * (n:ℝ) := by
        rw [←hz',abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
        exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
      rw [mem_Icc]
      exact_mod_cast abs_le.mp h'
    exact ⟨fun i => ⟨z i,h i⟩,funext fun i => (hz i).symm⟩
  have fin := Set.finite_range f
  refine ⟨fin.subset incl, (Set.ncard_le_ncard incl fin).trans ?_⟩
  have hbox : Fintype.card box = 2*B*n+1 := by
    rw [Fintype.card_coe, Int.card_Icc]
    rw [show (B:ℤ)*n+1- -(B*n) = ((2*B*n+1:ℕ):ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp [Nat.card_eq_fintype_card,hbox]

theorem finite_points (hp : IsCompact P) (n : ℕ) : (points P n).Finite := by
  obtain ⟨_,h⟩ := bound_points hp
  exact (h n).1

end EhrhartCaps
