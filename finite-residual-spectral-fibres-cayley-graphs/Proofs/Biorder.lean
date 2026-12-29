module
public import Proofs.Cone
@[expose] public section
noncomputable section
namespace FiniteResidual
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset

def Bi (G : Type) [Group G] :=
  ∃ lt : G → G → Prop, (∀ x, ¬ lt x x) ∧
    (∀ x y z, lt x y → lt y z → lt x z) ∧
    (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
    (∀ a x y, lt x y → lt (a*x) (a*y) ∧ lt (x*a) (y*a))

def cone (r : Bits) (x : Model r) := ∃ w, q r w = x ∧ positive r w

theorem bi_model (r : Bits) : Bi (Model r) := by
  refine ⟨fun x y => cone r (x⁻¹*y),?_,?_,?_,?_⟩
  · intro x
    rintro ⟨w,h,k⟩
    exact pos_ne k (h.trans (inv_mul_cancel x))
  · rintro x y z ⟨w,h,k⟩ ⟨v,a,b⟩
    exact ⟨w*v,by rw [map_mul,h,a]; group,pos_mul k b⟩
  · intro x y h
    obtain ⟨w,hw⟩ := onto r (x⁻¹*y)
    rcases pos_cases (show q r w ≠ 1 by rw [hw,ne_eq,inv_mul_eq_one]; exact h) with t|t
    · exact Or.inl ⟨w,hw,t⟩
    · exact Or.inr ⟨w⁻¹,by rw [map_inv,hw]; group,t⟩
  · rintro a x y ⟨w,h,k⟩
    obtain ⟨v,hv⟩ := onto r a⁻¹
    exact ⟨⟨w,by rw [h]; group,k⟩,
      ⟨cj v w,by unfold cj; rw [map_mul,map_mul,map_inv,h,hv]; group,pos_cj k v⟩⟩

theorem central_model (r : Bits) :
    ∃ f : Model r →* FreeMet, Function.Surjective f ∧ f.ker ≤ Subgroup.center (Model r) := by
  let f := QuotientGroup.lift (kernel r) dmap (fun w hw => (QuotientGroup.eq_one_iff _).mpr hw.1)
  have he (w : P) : f (q r w) = dmap w := rfl
  refine ⟨f,?_,?_⟩
  · intro x
    obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective D₂ x
    exact ⟨q r w,he w⟩
  · intro x hx
    obtain ⟨w,rfl⟩ := onto r x
    have hw : w ∈ D₂ := (QuotientGroup.eq_one_iff _).mp ((he w).symm.trans hx)
    apply centre r
    rw [← map_derivedSeries_eq (onto r)]
    exact ⟨w,hw,rfl⟩

end FiniteResidual
