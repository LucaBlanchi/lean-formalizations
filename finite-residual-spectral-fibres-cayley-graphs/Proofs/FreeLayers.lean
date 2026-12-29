module
public import Proofs.Tests
public import Mathlib.GroupTheory.QuotientGroup.Basic
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

abbrev D₁ := derivedSeries P 1
abbrev D₂ := derivedSeries P 2
def cj (x y : P) := x*y*x⁻¹
def conjSet (S : Set P) := {w | ∃ u v, v ∈ S ∧ w = cj u v}
abbrev generated (S : Set P) := Subgroup.closure (conjSet S)

instance (S : Set P) : (generated S).Normal where
  conj_mem := by
    intro w hw z
    induction hw using Subgroup.closure_induction with
    | mem w h =>
      obtain ⟨u,v,hv,rfl⟩ := h
      exact Subgroup.subset_closure ⟨z*u,v,hv,by unfold cj;group⟩
    | one => simp
    | mul x y _ _ hx hy =>
      convert (generated S).mul_mem hx hy using 1;group
    | inv x _ hx =>
      convert (generated S).inv_mem hx using 1;group

theorem gen_mem {S : Set P} {v : P} (h : v ∈ S) : v ∈ generated S :=
  Subgroup.subset_closure ⟨1,v,h,by simp [cj]⟩

theorem coords_free {G : Type} [Group G] (f : P →* G) (h : f a = 1) (w : P) :
    f w = f X ^ i w * f Y ^ j w := by
  have hc : Commute (f X) (f Y) := by
    rw [a,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at h; exact h
  induction w using FreeGroup.induction_on with
  | one => simp [i,j]
  | of b => cases b <;> simp [X,Y,i,j,dx,dy]
  | inv_of b he =>
    rw [← zpow_neg_one (of b),map_zpow,i_pow,j_pow,he,neg_one_mul,neg_one_mul,
      zpow_neg_one,zpow_neg,zpow_neg,mul_inv_rev]
    exact ((hc.zpow_zpow _ _).inv_inv.eq).symm
  | mul u v hu hv =>
    rw [map_mul,hu,hv,i_mul,j_mul,zpow_add,zpow_add,mul_assoc,
      ← mul_assoc (f Y ^ j u),(hc.zpow_zpow _ _).symm.eq,mul_assoc,mul_assoc]

theorem coord_mem (w : P) : w ∈ D₁ ↔ i w = 0 ∧ j w = 0 := by
  constructor
  · have aux (f : P →* Multiplicative ℤ) : D₁ ≤ f.ker := by
      apply Subgroup.commutator_le.mpr
      intro g _ h _
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
    exact fun h => ⟨congrArg Multiplicative.toAdd (aux dx h),congrArg Multiplicative.toAdd (aux dy h)⟩
  rintro ⟨hi,hj⟩
  have ha : a ∈ D₁ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top X) (Subgroup.mem_top Y)
  apply (QuotientGroup.eq_one_iff _).mp
  simpa only [hi,hj,zpow_zero,mul_one] using! coords_free (QuotientGroup.mk' D₁) ((QuotientGroup.eq_one_iff _).mpr ha) w

theorem gen_one : D₁ = generated {a} := by
  apply le_antisymm
  · intro w hw
    obtain ⟨hi,hj⟩ := (coord_mem w).mp hw
    apply (QuotientGroup.eq_one_iff _).mp
    simpa only [hi,hj,zpow_zero,mul_one] using! coords_free (QuotientGroup.mk' (generated {a}))
      ((QuotientGroup.eq_one_iff _).mpr (gen_mem rfl)) w
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z,v,h,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp h
  exact (derivedSeries_normal P 1).conj_mem _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top X) (Subgroup.mem_top Y)) z

theorem gen_two : D₂ = generated (Set.range test) := by
  apply le_antisymm
  · let N := generated (Set.range test)
    let f := QuotientGroup.mk' N
    apply Subgroup.commutator_le.mpr
    change ∀ x ∈ D₁, ∀ y ∈ D₁, ⁅x,y⁆ ∈ N
    rw [gen_one]
    intro x hx y hy
    suffices h : Commute (f x) (f y) by
      apply (QuotientGroup.eq_one_iff _).mp
      change f ⁅x,y⁆ = 1
      rwa [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    induction hx using Subgroup.closure_induction with
    | one => simp
    | inv _ _ h => rw [map_inv];exact h.inv_left
    | mul _ _ _ _ h k => rw [map_mul];exact h.mul_left k
    | mem _ h =>
      obtain ⟨z,v,hv,rfl⟩ := h
      obtain rfl := Set.mem_singleton_iff.mp hv
      induction hy using Subgroup.closure_induction with
      | one => simp
      | inv _ _ h => rw [map_inv];exact h.inv_right
      | mul _ _ _ _ h k => rw [map_mul];exact h.mul_right k
      | mem _ h =>
        obtain ⟨u,v,hv,rfl⟩ := h
        obtain rfl := Set.mem_singleton_iff.mp hv
        have hc : ⁅cj z a,cj u a⁆ = cj z (test (z⁻¹*u)) := by
          unfold cj test; simp only [commutatorElement_def];group
        have hh : f ⁅cj z a,cj u a⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_closure ⟨z,_,⟨_,rfl⟩,hc⟩)
        rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at hh
        exact hh
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z,_,⟨v,rfl⟩,rfl⟩
  exact (derivedSeries_normal P 2).conj_mem _ (test_mem v) z

end FiniteResidual
