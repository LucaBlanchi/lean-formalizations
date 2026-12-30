module

public import Proofs.Reverse

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical SemidirectProduct

variable {Q : Type} [Group Q] {A B C : Act Q} {m : ℕ}

def Rigid (A : Act Q) :=
  ∃ (C : Type) (_ : Finite C) (_ : Nonempty C), Nat.card Q < Nat.card C ∧
    ∃ u : C → A, ∀ q : Q, q ≠ 1 → ∀ c d, A.ρ q (u c / u d) = u c / u d → c = d

section
variable [Finite Q]

def regular (C : Act Q) : Act Q :=
  create (Q → C) (fun q x r => x (r*q))
    (fun _ => funext fun _ => by simp)
    (fun _ _ _ => funext fun _ => by simp [mul_assoc])
    (fun _ _ _ => rfl)

theorem Killed.regular (h : C.Killed m) : C.regular.Killed m :=
  fun x => funext fun q => h (x q)

theorem rigid_regular (h : Nat.card Q < Nat.card C) : C.regular.Rigid := by
  let u (c : C) (r : Q) : C := if r = 1 then c else 1
  refine ⟨C.M,inferInstance,inferInstance,h,u,?_⟩
  intro q hq c d e
  have eq : u c (1*q) / u d (1*q) = u c 1 / u d 1 := congrFun e 1
  apply div_eq_one.mp; simpa [u,hq,eq_comm] using eq

omit [Finite Q] in
lemma Rigid.lift (h : A.Rigid) (j : A →* B) (p : B →* A) (hp : B.Respects A p)
    (e : ∀ x, p (j x) = x) : B.Rigid := by
  obtain ⟨S,_,_,hs,u,hu⟩ := h
  refine ⟨S,inferInstance,inferInstance,hs,j ∘ u,?_⟩
  intro q hq c d he
  apply hu q hq
  have ht := congrArg p he
  simpa only [Function.comp_apply,hp q,map_div,e] using ht

lemma split_card_eq (e : A.Split ≃* B.Split) : Nat.card A = Nat.card B := by
  have h := Nat.card_congr e.toEquiv
  rw [SemidirectProduct.card,SemidirectProduct.card] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

omit [Finite Q] in
lemma conjugate (g : A.Split) (x : A) :
    g * inl x * g⁻¹ = inl (A.ρ g.right x) := by
  refine SemidirectProduct.ext ?_ ?_
  · simp [mul_assoc,mul_comm]
  · simp

/-- Translates by the functions supported at the identity would give too
many disjoint copies of the kernel if an element projected nontrivially. -/
theorem Rigid.preserve (h : B.Rigid) (e : A.Split ≃* B.Split) (x : A) :
    (e (inl x)).right = 1 := by
  obtain ⟨S,_,_,hs,u,hu⟩ := h
  by_contra hn
  let w (a : A × S) := (inl (u a.2) : B.Split) * e (inl a.1)
  have hw : Function.Injective w := by
    rintro ⟨a,c⟩ ⟨b,d⟩ he
    change (inl (u c) : B.Split) * e (inl a) = inl (u d) * e (inl b) at he
    have hh : (inl (u c / u d) : B.Split) = e (inl (b/a)) := by
      rw [div_eq_inv_mul, map_mul,map_inv,map_div,map_div]
      rw [inv_mul_eq_iff_eq_mul,div_eq_mul_inv,← mul_assoc,eq_mul_inv_iff_mul_eq]
      exact he
    have fix : B.ρ (e (inl x)).right (u c / u d) = u c / u d := by
      apply inl_injective (φ := B.ρ)
      rw [← conjugate,hh,← map_inv,← map_mul,← map_mul,← map_inv,← map_mul,← map_mul,
        mul_comm x,mul_inv_cancel_right]
    have hcd := hu _ hn c d fix
    subst d
    exact Prod.ext (inl_injective (e.injective (mul_left_cancel he))) rfl
  have ht := Nat.card_le_card_of_injective w hw
  rw [Nat.card_prod,SemidirectProduct.card,← split_card_eq e] at ht
  exact (Nat.not_lt_of_le ht) (Nat.mul_lt_mul_of_pos_left hs Nat.card_pos)

theorem Rigid.action_iso (h : B.Rigid) (e : A.Split ≃* B.Split) :
    ∃ (π : Q →* Q) (r : A ≃* B), Function.Surjective π ∧ A.Respects (B.restrict π) r := by
  let π := (rightHom : B.Split →* Q).comp (e.toMonoidHom.comp inr)
  let r (x : A) := (e (inl x)).left
  have key (x : A) : e (inl x) = inl (r x) := SemidirectProduct.ext rfl (h.preserve e x)
  have inj : Function.Injective r := by
    intro x y he
    apply inl_injective (φ := A.ρ)
    apply e.injective
    rw [key,key,he]
  let f : A →* B := {
    toFun := r
    map_one' := inl_injective (φ := B.ρ) (by rw [← key,map_one,map_one,map_one])
    map_mul' x y := inl_injective (φ := B.ρ) (by rw [← key,map_mul,map_mul,key,key,map_mul]) }
  refine ⟨π,MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj,split_card_eq e⟩),?_,?_⟩
  · intro q
    obtain ⟨g,hg⟩ := e.surjective (inr q)
    refine ⟨g.right,?_⟩
    rw [← inl_left_mul_inr_right g,map_mul,key] at hg
    have hh := congrArg SemidirectProduct.right hg
    rw [mul_right,right_inl,one_mul,right_inr] at hh
    exact hh
  intro q x
  change r (A.ρ q x) = B.ρ (e (inr q)).right (r x)
  apply inl_injective (φ := B.ρ)
  rw [← key,inl_aut,map_mul,map_mul,map_inv,map_inv,key,conjugate]

end
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {U : ι → Act Q} {V : κ → Act Q}

lemma Rigid.pi (i : ι) (h : (U i).Rigid) : (Act.pi U).Rigid :=
  h.lift (incl U i) (proj U i) (proj_resp U i) fun x =>
    Pi.mulSingle_eq_same (M := fun j => (U j).M) i x

lemma Indec.restrict (h : A.Indec) {D : Type} [Group D] {π : D →* Q}
    (hs : Function.Surjective π) : (A.restrict π).Indec := by
  refine ⟨h.1,fun f hf => h.2 f ?_⟩
  intro q x
  obtain ⟨g,rfl⟩ := hs q
  exact hf g x

lemma Rigid.large_factor [Finite Q] (h : (Act.pi V).Rigid)
    (e : (Act.pi U).Split ≃* (Act.pi V).Split) (i : ι) (hi : (U i).Indec) :
    ∃ j, Nat.card (U i) ≤ Nat.card (V j) ∧ ((V j).Indec → Nat.card (V j) ≤ Nat.card (U i)) := by
  obtain ⟨π,r,hπ,hr⟩ := h.action_iso e
  let W (j) := (V j).restrict π
  let r' : Act.pi U ≃* Act.pi W := r
  have hr' : (Act.pi U).Respects (Act.pi W) r' := hr
  obtain ⟨j,hj,hj'⟩ := hi.retract W (r'.toMonoidHom.comp (incl U i))
    ((proj U i).comp r'.symm.toMonoidHom)
    (hr'.comp (incl_resp U i)) ((proj_resp U i).comp hr'.symm)
    (fun x => by
      change proj U i (r'.symm (r' (incl U i x))) = x
      rw [r'.symm_apply_apply]
      exact Pi.mulSingle_eq_same (M := fun j => (U j).M) i x)
  exact ⟨j,hj,fun hv => hj' (hv.restrict hπ)⟩
end
end TwoProfiles.Tests.Act
