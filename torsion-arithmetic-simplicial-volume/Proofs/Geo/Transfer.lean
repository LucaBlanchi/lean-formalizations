module

public import Proofs.Geo.Project

/-! Summing the simplex lifts sends fundamental classes to fundamental classes. -/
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

namespace Sheets

variable {z : Chains ℤ X m} {y : Chains ℤ Y m} (s : Sheets k y z)

def transfer : Chains ℤ Y d →ₗ[ℤ] Chains ℤ X d :=
  extend fun a => ∑ i, unit (s.lift a i)

lemma on_unit (a : Y _⦋d⦌) : s.transfer (unit a) = ∑ i, unit (s.lift a i) :=
  extend_unit (fun x => ∑ i, unit (s.lift x i)) a

lemma cost (x : Chains ℤ Y d) : mass (s.transfer x) ≤ (k:ℝ) * mass x := by
  rw [mul_comm]
  apply extend_cost _ _ x
  intro i
  exact (mass_sum _ _).trans_eq (by simp)

lemma projects_sum (x : Chains ℤ Y d) :
    project s.projection (s.transfer x) = (k:ℤ) • x := by
  have t : (project s.projection).comp s.transfer = (k:ℤ) •
      (LinearMap.id : Chains ℤ Y d →ₗ[ℤ] Chains ℤ Y d) := by
    refine on_cells fun i => ?_
    rw [LinearMap.comp_apply,s.on_unit,map_sum]
    simp [project,s.projects]
  exact LinearMap.congr_fun t x

lemma boundary_sum (x : Chains ℤ Y (d+1)) :
    diff _ _ (s.transfer x) = s.transfer (diff _ _ x) := by
  have t : (diff X (d+1)).comp s.transfer = s.transfer.comp (diff Y (d+1)) := by
    refine on_cells fun a => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,s.on_unit,map_sum,diff_unit,map_sum]
    simp only [diff_unit,map_smul,on_unit]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨e,g⟩ := s.reindex a j
    rw [←smul_sum]
    simp only [g]
    exact congrArg ((-1:ℤ)^j • ·) (Equiv.sum_comp e (fun i => unit (s.lift (face j a) i)))
  exact LinearMap.congr_fun t x

lemma cycle_sum {x : Chains ℤ Y d} (h : RelativeCycle ⊥ x) :
    RelativeCycle ⊥ (s.transfer x) := by
  rw [closed]
  cases d with
  | zero => rfl
  | succ d => rw [s.boundary_sum,(closed _).mp h,map_zero]

lemma fundamental {x : Chains ℤ Y m} (g : Generator z) (u : Generator y)
    (l : 0 < k) (v : Degree.Represents y x) : Degree.Represents z (s.transfer x) := by
  have t := s.cycle_sum v.1
  obtain ⟨a,r⟩ := g.2.1 _ t
  have f := project_multiple s.projection s.degree (show Multiple z (s.transfer x) a from ⟨t,r⟩)
  have e : Multiple y (project s.projection (s.transfer x)) (k:ℤ) := by
    refine ⟨f.1,?_⟩
    rw [s.projects_sum,←smul_sub]
    apply Submodule.smul_mem
    simpa only [cast_self] using v.2
  have q : a = 1 := mul_right_cancel₀ (Int.ofNat_ne_zero.mpr l.ne')
    ((unique_degree u f e).trans (one_mul _).symm)
  exact ⟨t,by simpa only [cast_self,q,one_smul] using r⟩

end Sheets

end External

end CapVolume
