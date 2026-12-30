module

public import Proofs.ScaledRelations

@[expose] public noncomputable section

namespace ProfiniteFibres.Dilation
open Classical

variable {A : Type} [CommGroup A] {j : RankFour →* A} (h : Localized j)

variable {d : Torus →* MulAut A} (hd : Scales d)
  {r : MulAut RankFour →* MulAut A} (hr : ∀ u x, r u (j x) = j (u x))
  {P B : Type} [Group P] [Group B] {p : P →* B} {t : P →* Torus}
  {φ : B →* MulAut RankFour}

variable {s : Torus →* P} (hs : ∀ z, t (s z) = z) (hp : ∀ z, p (s z) = 1)
  {H : Type} [Group H]

variable {f : RankFour →* H} {g : P →* H}
  {S : Set RankFour} (hS : Subgroup.closure S = ⊤)
  {T : Set t.ker} (hT : Subgroup.closure T = ⊤)

open Monoid SemidirectProduct
abbrev Source (P : Type) [Group P] := Coprod RankFour P

def collapse (j : RankFour →* A) (α : P →* MulAut A) : Source P →* Ext α :=
  Coprod.lift (inl.comp j) inr

include h in
lemma onto {α : P →* MulAut A} {z : P} (hz : ∀ a, α z a = a ^ q) :
    Function.Surjective (collapse j α) := by
  rintro ⟨a,w⟩
  obtain ⟨n,x,hx⟩ := h.clear a
  refine ⟨(Coprod.inr (z ^ n))⁻¹ * Coprod.inl x * Coprod.inr (z ^ n) * Coprod.inr w,?_⟩
  have he : inl (φ:=α) (j x) = inr (z ^ n) * inl a * (inr (z ^ n))⁻¹ := by
    rw [conjugate_inl,right_inr,map_pow,pow_apply hz,hx]
  simp only [collapse,map_mul,map_inv,Coprod.lift_apply_inl,Coprod.lift_apply_inr,MonoidHom.comp_apply]
  rw [he,mul_assoc (inr _),inv_mul_cancel_left,inv_mul_cancel_right,mk_eq_inl_mul_inr]

def label (s : Torus →* P) : t.ker ⊕ Bool → P
  | .inl b => b.val
  | .inr false => s first
  | .inr true => s second

def result (p : P →* B) (φ : B →* MulAut RankFour) (x : RankFour) : t.ker ⊕ Bool → RankFour
  | .inl b => φ (p b.val) x
  | .inr false => x ^ 2
  | .inr true => x ^ odd

def rel (s : Torus →* P) (p : P →* B) (φ : B →* MulAut RankFour)
    (k : S × (T ⊕ Bool)) : Source P :=
  let v : t.ker ⊕ Bool := Sum.map Subtype.val id k.2
  Coprod.inl (result p φ k.1 v) * (MulAut.conj (Coprod.inr (label s v)) (Coprod.inl k.1.val))⁻¹

include hr hs hp in
lemma valid (x : RankFour) (v : t.ker ⊕ Bool) :
    act hd r p t φ (label s v) (j x) = j (result p φ x v) := by
  rcases v with b | (_|_)
  · exact unscaled hd hr (w:=b.val) b.property x
  · rw [label,result,pure hd (hp _),hs,hd.1,map_pow]
  · rw [label,result,pure hd (hp _),hs,hd.2,map_pow]

include h hr hs hp hS hT in
theorem kernel : Subgroup.normalClosure (Set.range (rel (T:=T) (S:=S) s p φ)) =
    (collapse j (act hd r p t φ)).ker := by
  let α := act hd r p t φ
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨x,b⟩,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker]
    simp only [rel,collapse,map_mul,map_inv,MulAut.conj_apply,Coprod.lift_apply_inl,
      Coprod.lift_apply_inr,MonoidHom.comp_apply,mul_inv_eq_one,conjugate_inl,right_inr]
    rw [valid hd hr hs hp]
  let N := Subgroup.normalClosure (Set.range (rel (T:=T) (S:=S) s p φ))
  let u := QuotientGroup.mk' N
  let f := u.comp Coprod.inl
  let g := u.comp Coprod.inr
  have hv (x : S) (b : T ⊕ Bool) : f (result p φ x (Sum.map (fun z : T => z.val) id b)) =
      MulAut.conj (g (label s (Sum.map (fun z : T => z.val) id b))) (f x) := by
    have e : u (rel s p φ (x,b)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨(x,b),rfl⟩)
    simp only [rel,map_mul,map_inv,MulAut.conj_apply,mul_inv_eq_one] at e
    exact e
  obtain ⟨F,hF,hg⟩ := descend_all h hd hr hs hp (f:=f) (g:=g) (φ:=φ) hS hT
    (fun x hx b hb => hv ⟨x,hx⟩ (.inl ⟨b,hb⟩))
    (fun x hx => hv ⟨x,hx⟩ (.inr false)) (fun x hx => hv ⟨x,hx⟩ (.inr true))
  let l := SemidirectProduct.lift (φ:=α) F g (fun w => MonoidHom.ext (hg w))
  have he : l.comp (collapse j α) = u := by
    apply Coprod.hom_ext <;> apply MonoidHom.ext <;> intro x <;>
      simp only [MonoidHom.comp_apply,collapse,Coprod.lift_apply_inl,Coprod.lift_apply_inr,
        l,SemidirectProduct.lift_inl,SemidirectProduct.lift_inr]
    · exact DFunLike.congr_fun hF x
    · rfl
  intro x hx
  have hh : collapse j α x = 1 := hx
  apply (QuotientGroup.eq_one_iff (N:=N) _).mp
  change u x = 1
  rw [← he,MonoidHom.comp_apply,hh,map_one]

end ProfiniteFibres.Dilation
