module
public import Proofs.Mark
@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Finset Classical Filter

def code : Option Label → C
  | none => 0
  | some (a,b) => if b then jump a else -jump a

def left : Option Label → F
  | none => 1
  | some a => move a

theorem code_ok (l : Option Label) : (π (left l)).toAdd = code l := by
  cases l with
  | none => simp [left,code]
  | some a =>
    rcases a with ⟨i,b⟩
    cases b <;> simp [π,left,move,FreeGroup.lift_mk,code]

theorem onto : Function.Surjective quotient := by
  rintro ⟨g,k⟩
  have hc : ∀ i : C, ∃ l, code l = i := by decide
  obtain ⟨l,e⟩ := hc k.toAdd
  exact ⟨(g,left l),Prod.ext rfl (congrArg Multiplicative.ofAdd ((code_ok l).trans e))⟩

theorem lazy_left {g : F} (h : g ∈ lazyMoves) : ∃ l, left l = g := by
  rcases mem_insert.mp h with e|e
  · exact ⟨none,e.symm⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp e
  exact ⟨some a,rfl⟩

theorem faithful : Set.InjOn quotient S := by
  rintro ⟨g,a⟩ ha ⟨h,b⟩ hb e
  refine Prod.ext (show g = h from congrArg Prod.fst e) ?_
  obtain ⟨i,ei⟩ := lazy_left (show a ∈ lazyMoves from (mem_product.mp ha).2)
  obtain ⟨j,ej⟩ := lazy_left (show b ∈ lazyMoves from (mem_product.mp hb).2)
  have hc : ∀ u v, code u = code v → u = v := by decide
  have e' : π a = π b := congrArg Prod.snd e
  have ij := hc i j (by rw [← code_ok,← code_ok,ei,ej,e'])
  exact ei.symm.trans ((congrArg left ij).trans ej)

local instance (priority := high) : DecidableEq (F × Multiplicative C) := Classical.typeDecidableEq _
def T := @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) quotient S

theorem goodT : GoodMark T := by
  refine ⟨?_,?_,?_⟩
  · intro hm
    obtain ⟨z,m,e⟩ := mem_image.mp hm
    have e' : z.1 = 1 := congrArg Prod.fst e
    exact absent (e' ▸ (mem_product.mp m).1)
  · intro s m
    obtain ⟨z,mz,rfl⟩ := mem_image.mp m
    rw [← map_inv]
    exact mem_image_of_mem _ (mark.2.1 z mz)
  apply top_unique
  intro t _
  obtain ⟨⟨g,h⟩,rfl⟩ := onto t
  obtain ⟨_,p,_⟩ := pathBound g h
  exact (p.map quotient (T := T) (fun _ m => mem_image_of_mem _ m)).mem

theorem iso : Nonempty (quotient.ker ≃* FreeGroup (Fin 6)) := by
  let e : quotient.ker →* π.ker :=
    ((MonoidHom.snd F F).comp quotient.ker.subtype).codRestrict π.ker
      (fun z => congrArg Prod.snd (show quotient z.val = 1 from z.property))
  have b : Function.Bijective e := by
    constructor
    · intro u v he
      have fst (z : quotient.ker) : z.val.1 = 1 :=
        congrArg Prod.fst (show quotient z.val = 1 from z.property)
      exact Subtype.ext (Prod.ext ((fst u).trans (fst v).symm) (congrArg Subtype.val he))
    intro z
    exact ⟨⟨(1,z.val),show quotient (1,z.val) = 1 from Prod.ext rfl z.property⟩,rfl⟩
  obtain ⟨k⟩ := free_kernel
  exact ⟨(MulEquiv.ofBijective e b).trans k⟩

end Cheeger.Speed
