module
public import Proofs.Presentation
public import Mathlib.GroupTheory.FinitelyPresentedGroup

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
open Monoid Function
open scoped commutatorElement
universe u
variable {F B J K : Type u} [Group F] [Group B] [Group J] [Group K]
variable (p : F →* B) (hp : Surjective p) (j : B →* J)

abbrev Raw (J F : Type u) [Group J] [Group F] := Coprod J (Coprod F F)

def a₀ : J →* Raw J F := Coprod.inl
def a₁ : F →* Raw J F := Coprod.inr.comp Coprod.inl
def a₂ : F →* Raw J F := Coprod.inr.comp Coprod.inr

def raw (p : F →* B) (hp : Surjective p) (j : B →* J) :
    Raw J F →* Presented p hp j :=
  Coprod.lift (base p hp j) (Coprod.lift (xs p hp j) (ys p hp j))

def rel (S : Set F) : Set (Raw J F) :=
  (fun t : F × F => ⁅a₁ (J := J) t.1,a₂ (J := J) t.2⁆) '' (S ×ˢ S) ∪
  (fun a => a₁ (J := J) a * a₂ a * (a₀ (j (p a)))⁻¹) '' S

theorem rel_finite {S : Set F} (hs : S.Finite) : (rel p j S).Finite :=
  ((hs.prod hs).image _).union (hs.image _)

theorem rel_killed (S : Set F) : rel p j S ⊆ (raw p hp j).ker := by
  rintro _ (⟨⟨a,b⟩,_,rfl⟩|⟨a,_,rfl⟩)
  · rw [SetLike.mem_coe,MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (xs_comm p hp j a b).eq
  · rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_mul,map_inv,mul_inv_eq_one]
    exact xs_edge p hp j a

theorem descend_raw {S : Set F} (gen : Subgroup.closure S = ⊤)
    (f : Raw J F →* K) (h : rel p j S ⊆ f.ker) :
    ∃ t : Presented p hp j →* K, t.comp (raw p hp j) = f := by
  have hc : ∀ a ∈ S, ∀ b ∈ S, Commute (f (a₁ a)) (f (a₂ b)) := by
    intro a ha b hb
    have e : f ⁅a₁ a,a₂ b⁆ = 1 := h (Or.inl ⟨(a,b),⟨ha,hb⟩,rfl⟩)
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at e
    exact e
  have hd : ∀ a ∈ S, f (a₁ a) * f (a₂ a) = f (a₀ (j (p a))) := by
    intro a ha
    have e : f (a₁ a * a₂ a * (a₀ (j (p a)))⁻¹) = 1 := h (Or.inr ⟨a,ha,rfl⟩)
    rwa [map_mul,map_mul,map_inv,mul_inv_eq_one] at e
  obtain ⟨t,⟨e,a,b⟩,_⟩ := presentation p hp j gen
    (f.comp a₀) (f.comp a₁) (f.comp a₂) hc hd
  exact ⟨t,Coprod.hom_ext e (Coprod.hom_ext a b)⟩

theorem raw_onto {S : Set F} (gen : Subgroup.closure S = ⊤) :
    Surjective (raw p hp j) := by
  let f := raw p hp j
  obtain ⟨t,h⟩ := descend_raw p hp j gen f.rangeRestrict (by
    intro x hx
    apply Subtype.ext
    exact rel_killed p hp j _ hx)
  let u := f.range.subtype.comp t
  have e : u.comp f = f := by
    rw [show u = f.range.subtype.comp t from rfl,MonoidHom.comp_assoc,show t.comp f = _ from h]
    rfl
  have hu : u = MonoidHom.id _ := presentation_unique p hp j _ _
    (congrArg (fun m => MonoidHom.comp m a₀) e)
    (congrArg (fun m => MonoidHom.comp m a₁) e)
    (congrArg (fun m => MonoidHom.comp m a₂) e)
  intro x
  have hx : u x ∈ f.range := (t x).property
  rw [hu] at hx
  exact hx

theorem raw_ker {S : Set F} (gen : Subgroup.closure S = ⊤) :
    Subgroup.normalClosure (rel p j S) = (raw p hp j).ker := by
  refine le_antisymm (Subgroup.normalClosure_le_normal (rel_killed p hp j S)) ?_
  let N := Subgroup.normalClosure (rel p j S)
  obtain ⟨t,ht⟩ := descend_raw p hp j gen (QuotientGroup.mk' N) (by
    rw [QuotientGroup.ker_mk']; exact Subgroup.subset_normalClosure)
  intro x hx
  apply (QuotientGroup.eq_one_iff (N := N) x).mp
  change QuotientGroup.mk' N x = 1
  rw [← ht,MonoidHom.comp_apply,show raw p hp j x = 1 from hx,map_one]

theorem finite_presentation [Group.IsFinitelyPresented J] [Group.IsFinitelyPresented F]
    {S : Set F} (gen : Subgroup.closure S = ⊤) (hs : S.Finite) :
    Group.IsFinitelyPresented (Presented p hp j) :=
  Group.IsFinitelyPresented.of_surjective _ (raw_onto p hp j gen)
    ⟨rel p j S,rel_finite p j hs,raw_ker p hp j gen⟩

end DiagonalAmalgam
