module
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Subgroup.Centralizer

@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Monoid
open scoped commutatorElement

variable {G H L : Type} [Group G] [Group H] [Group L]

theorem extendComm {S : Set G} (h : Subgroup.closure S = ⊤)
    (f : G →* L) (y : L) (e : ∀ s ∈ S, Commute (f s) y) (x : G) : Commute (f x) y := by
  have hh : Subgroup.closure S ≤ (Subgroup.centralizer {y}).comap f := by
    apply (Subgroup.closure_le _).mpr
    intro s hs
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ rfl
    exact (e s hs).symm
  rw [h] at hh
  have u : f x ∈ Subgroup.centralizer {y} := hh (Subgroup.mem_top x)
  exact (Subgroup.mem_centralizer_iff.mp u y rfl).symm

theorem finiteProduct (G H : Type) [Group G] [Group H] [Group.FG G] [Group.FG H]
    [Group.IsFinitelyPresented G] [Group.IsFinitelyPresented H] :
    Group.IsFinitelyPresented (G × H) := by
  obtain ⟨S,gs,fs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨T,gt,ft⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let f : Coprod G H →* G × H := Coprod.lift (MonoidHom.inl G H) (MonoidHom.inr G H)
  have l (s : G) : f (Coprod.inl s) = (s,1) := by simp [f]
  have r (t : H) : f (Coprod.inr t) = (1,t) := by simp [f]
  let R : Set (Coprod G H) := (fun z : G × H => ⁅(Coprod.inl z.1 : Coprod G H),(Coprod.inr z.2 : Coprod G H)⁆) '' (S ×ˢ T)
  refine Group.IsFinitelyPresented.of_surjective f ?_ ⟨R,(fs.prod ft).image _,?_⟩
  · rintro ⟨x,y⟩
    exact ⟨Coprod.inl x * Coprod.inr y,by rw [map_mul,l,r]; simp⟩
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨s,t⟩,_,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,l,r]
    simp
  let q := QuotientGroup.mk' (Subgroup.normalClosure R)
  have hc : ∀ s t, Commute ((q.comp Coprod.inl) s) ((q.comp Coprod.inr) t) := by
    intro s t
    refine extendComm gs _ _ (fun x hx => Commute.symm ?_) s
    refine extendComm gt _ _ (fun y hy => Commute.symm ?_) t
    have e : q ⁅Coprod.inl x,Coprod.inr y⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨(x,y),⟨hx,hy⟩,rfl⟩)
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at e
    exact e
  let back := MonoidHom.noncommCoprod (q.comp Coprod.inl) (q.comp Coprod.inr) hc
  have eq : back.comp f = q := by
    apply Coprod.hom_ext
    · ext x; simp [back,f]
    · ext y; simp [back,f]
  intro z hz
  apply (QuotientGroup.eq_one_iff _).mp
  change q z = 1
  rw [← eq,MonoidHom.comp_apply,show f z = 1 from hz,map_one]

end Cheeger.Speed
