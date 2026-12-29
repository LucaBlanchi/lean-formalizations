module

public import Proofs.Residual
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public noncomputable section

namespace ProfiniteFibres

open Classical Monoid

variable {ι : Type}

lemma partial_perm {G : Type} [Group G] (S : Finset G) (a : G) :
    ∃ f : Equiv.Perm S, ∀ b : S, a*b.val ∈ S → (f b).val = a*b.val := by
  let T := {b : S // a*b.val ∈ S}
  let l (x : T) : S := x.val
  let r (x : T) : S := ⟨a*x.val.val,x.property⟩
  have hl : Function.Injective l := Subtype.val_injective
  have hr : Function.Injective r := by
    intro x y he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (a:=a) (congrArg Subtype.val he)))
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair l r hl hr
  exact ⟨f,fun b hb => congrArg Subtype.val (hf ⟨b,hb⟩)⟩

def testPerm (S : Finset (FreeGroup ι)) : FreeGroup ι →* Equiv.Perm S :=
  FreeGroup.lift (fun i => (partial_perm S (FreeGroup.of i)).choose)

lemma follows (x b : FreeGroup ι) :
    ∃ S : Finset (FreeGroup ι), b ∈ S ∧ x*b ∈ S ∧
      ∀ T : Finset (FreeGroup ι), S ⊆ T → ∀ hb : b ∈ T,
        (testPerm T x ⟨b,hb⟩).val = x*b := by
  induction x using FreeGroup.induction_on generalizing b with
  | one => exact ⟨{b},by simp,by simp,by simp⟩
  | of i =>
    refine ⟨{b,FreeGroup.of i*b},by simp,by simp,?_⟩
    intro T ht hb
    rw [testPerm,FreeGroup.lift_apply_of]
    exact (partial_perm T _).choose_spec _ (ht (by simp))
  | inv_of i ih =>
    obtain ⟨S,hS,hS',h⟩ := ih ((FreeGroup.of i)⁻¹*b)
    rw [mul_inv_cancel_left] at hS'
    refine ⟨S,hS',hS,?_⟩
    intro T ht hb
    have e : testPerm T (FreeGroup.of i) ⟨_,ht hS⟩ = ⟨b,hb⟩ :=
      Subtype.ext ((h T ht _).trans (mul_inv_cancel_left _ _))
    rw [map_inv,← e]; simp
  | mul x y hx hy =>
    obtain ⟨S,hs,hs',h⟩ := hy b
    obtain ⟨U,hu,hu',k⟩ := hx (y*b)
    rw [mul_assoc]
    refine ⟨S ∪ U,by simp [hs],by simp [hu'],?_⟩
    intro T ht hb
    have e : testPerm T y ⟨b,hb⟩ = ⟨y*b,ht (by simp [hs'])⟩ :=
      Subtype.ext (h T (Finset.union_subset_iff.mp ht).1 hb)
    rw [map_mul,Equiv.Perm.mul_apply,e]
    exact k T (Finset.union_subset_iff.mp ht).2 _

theorem residual_free (ι : Type) : Group.ResiduallyFinite (FreeGroup ι) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨S,hs,_,h⟩ := follows x 1
  refine ⟨_,_,inferInstance,testPerm S,?_⟩
  intro e
  have hh := h S (Finset.Subset.refl _) hs
  rw [e,Equiv.Perm.one_apply,mul_one] at hh
  exact hx hh.symm

def splitFree (ι : Type) : Double (FreeGroup ι) →* FreeGroup (ι ⊕ ι) :=
  Coprod.lift (FreeGroup.map Sum.inl) (FreeGroup.map Sum.inr)

def joinFree (ι : Type) : FreeGroup (ι ⊕ ι) →* Double (FreeGroup ι) :=
  FreeGroup.lift (Sum.elim (Coprod.inl ∘ FreeGroup.of) (Coprod.inr ∘ FreeGroup.of))

def free_equiv (ι : Type) : Double (FreeGroup ι) ≃* FreeGroup (ι ⊕ ι) := by
  refine MonoidHom.toMulEquiv (splitFree ι) (joinFree ι) ?_ ?_
  all_goals have mapof {J K : Type} (f : J → K) (j : J) : FreeGroup.map f (FreeGroup.of j) = FreeGroup.of (f j) := rfl
  · apply Coprod.hom_ext <;> apply FreeGroup.ext_hom <;> intro i <;>
      simp [splitFree,joinFree,mapof]
  · apply FreeGroup.ext_hom
    rintro (a|a) <;> simp [splitFree,joinFree,mapof]

lemma residual_inj {A B : Type} [Group A] [Group B] [Group.ResiduallyFinite B]
    (f : A →* B) (hf : Function.Injective f) : Group.ResiduallyFinite A := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro x hx
  obtain ⟨K,hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (f x)
    (fun e => hx (hf (e.trans (map_one _).symm)))
  exact ⟨_,_,inferInstance,(QuotientGroup.mk' K.toSubgroup).comp f,
    fun he => hK ((QuotientGroup.eq_one_iff _).mp he)⟩

lemma double_free_residual (ι : Type) : Group.ResiduallyFinite (Double (FreeGroup ι)) := by
  have := residual_free (ι ⊕ ι)
  exact residual_inj (free_equiv ι).toMonoidHom (free_equiv ι).injective

end ProfiniteFibres
