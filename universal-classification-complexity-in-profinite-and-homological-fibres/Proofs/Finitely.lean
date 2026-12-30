module

public import Proofs.RegistersLaw

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical

variable {G H : Type} [Group G] [Group H]

abbrev Query (G : Type) [Group G] := ∀ (T : Type) [Group T], (G →* T) → Prop

def Finitely (P : Query G) := ∃ S : Set G, S.Finite ∧
  ∀ (T : Type) [Group T] (f : G →* T), P T f ↔ ∀ s ∈ S, f s = 1

namespace Finitely
variable {P Q : Query G}

lemma and (h : Finitely P) (k : Finitely Q) :
    Finitely (fun T _ f => P T f ∧ Q T f) := by
  obtain ⟨S,hS,h⟩ := h
  obtain ⟨R,hR,k⟩ := k
  refine ⟨S ∪ R,hS.union hR,fun T _ f => ?_⟩
  dsimp only
  rw [h,k]
  exact ⟨fun h s hs => hs.elim (h.1 s) (h.2 s),
    fun h => ⟨fun x hx => h _ (.inl hx),fun x hx => h _ (.inr hx)⟩⟩

lemma all {ι : Type} [Finite ι] (R : ι → Query G) (h : ∀ i, Finitely (R i)) :
    Finitely (fun T _ f => ∀ i, R i T f) := by
  choose S hs he using h
  refine ⟨⋃ i, S i,Set.finite_iUnion hs,fun T _ f => ?_⟩
  simp only [he,Set.mem_iUnion,forall_exists_index]
  exact ⟨fun h s i hs => h i s hs,fun h i s hs => h s i hs⟩

lemma eq (x y : G) : Finitely (fun _ _ f => f x = f y) := by
  exact ⟨{x*y⁻¹},Set.finite_singleton _,by simp [mul_inv_eq_one]⟩

lemma commute (x y : G) : Finitely (fun _ _ f => f x * f y = f y * f x) := by
  simpa only [map_mul] using eq (x*y) (y*x)

lemma conj (x y z : G) : Finitely (fun _ _ f => MulAut.conj (f x) (f y) = f z) := by
  simpa only [MulAut.conj_apply,map_mul,map_inv] using eq (MulAut.conj x y) z

lemma maps [Group.IsFinitelyPresented H] (t : G) (a b : H →* G) :
    Finitely (fun _ _ f => ∀ x, MulAut.conj (f t) (f (a x)) = f (b x)) := by
  obtain ⟨_,S,_,hs⟩ := Group.fg_iff'.mp (generated H)
  have he (T : Type) [Group T] (f : G →* T) :
      (∀ x, MulAut.conj (f t) (f (a x)) = f (b x)) ↔
        (∀ x : S, MulAut.conj (f t) (f (a x.val)) = f (b x.val)) := by
    refine ⟨fun h x => h _,fun h x => ?_⟩
    have e : (MulAut.conj (f t)).toMonoidHom.comp (f.comp a) = f.comp b :=
      MonoidHom.eq_of_eqOn_dense hs (fun y hy => h ⟨y,hy⟩)
    exact DFunLike.congr_fun e x
  simp_rw [he]
  exact all (fun x : S => fun _ _ f =>
    MulAut.conj (f t) (f (a x.val)) = f (b x.val)) fun _ => conj ..

lemma quotient [Group.IsFinitelyPresented G] (h : Finitely P) :
    ∃ (T : Type) (_ : Group T) (_ : Group.IsFinitelyPresented T) (p : G →* T),
      P T p ∧ ∀ (U : Type) [Group U] (f : G →* U), P U f → ∀ x y, p x = p y → f x = f y := by
  obtain ⟨S,hS,he⟩ := h
  let N := Subgroup.normalClosure S
  let p := QuotientGroup.mk' N
  refine ⟨G ⧸ N,inferInstance,Group.IsFinitelyPresented.quotient N ⟨S,hS,rfl⟩,p,
    (he _ _).mpr ?_,fun U _ f hf x y hxy => ?_⟩
  · exact fun s hs => (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hs)
  · have hl : N ≤ f.ker := Subgroup.normalClosure_le_normal (fun z hz => (he _ _).mp hf z hz)
    have h : x*y⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp
      (show p (x*y⁻¹) = 1 by rw [map_mul,map_inv,mul_inv_eq_one,hxy])
    exact mul_inv_eq_one.mp ((by rw [← map_inv,← map_mul]; exact hl h) : f x * (f y)⁻¹ = 1)

end Finitely

end ProfiniteFibres.Machine
