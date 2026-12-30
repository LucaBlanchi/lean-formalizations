module

public import Proofs.LiftedRecognition

@[expose] public noncomputable section

namespace ProfiniteFibres.Surface
open Classical

open Monoid Machine
variable {Y : Type}

def Presentation (l : List Y) {H : Type} [Group H] (p : H →* Base Y) :=
  ∃ q : Double (Piece Y) →* H, Function.Surjective q ∧
    q.ker = Subgroup.normalClosure {Coprod.inl (rim l) * (Coprod.inr (rim l))⁻¹} ∧
    (∀ a, p (q (Coprod.inl a)) = Coprod.inl (kill Y a)) ∧
    ∀ a, p (q (Coprod.inr a)) = Coprod.inr (kill Y a)

def Both (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (l : List Y) (_ : Base Y ≃* FreeGroup (Fin (2 * l.length)))
    (ρ : ℕ → Base Y →* MulAut RankFour) (H : Type) (_ : Group H) (p : H →* Base Y),
    l ≠ [] ∧ l.Nodup ∧ (∀ i, i ∈ l) ∧ Presentation l p ∧ Function.Surjective p ∧
    Fibre E ρ ∧ Fibre E (fun i => (ρ i).comp p)

lemma presentation (l : List Y) : Presentation l (project l) := by
  let f := seam (rim l)
  refine ⟨Glue.collapse f f,Glue.onto _ _,?_,fun a => project_side _ false a,
    fun a => project_side _ true a⟩
  have hc : Subgroup.closure ({Multiplicative.ofAdd (1:ℤ)} : Set Z) = ⊤ := by
    apply top_unique
    intro x _
    have h := Subgroup.zpow_mem (Subgroup.closure ({Multiplicative.ofAdd (1:ℤ)} : Set Z))
      (Subgroup.subset_closure (Set.mem_singleton _)) x.toAdd
    have ex : (Multiplicative.ofAdd (1:ℤ)) ^ x.toAdd = x := by
      apply Multiplicative.toAdd.injective; simp
    rwa [ex] at h
  rw [← Glue.rel_kernel _ _ hc,Set.image_singleton]
  congr 2
  simp [Glue.rel,f,seam]

lemma list_all (Y : Type) [Finite Y] [Nonempty Y] :
    ∃ l : List Y, l ≠ [] ∧ l.Nodup ∧ (∀ i, i ∈ l) ∧ 2*l.length = Nat.card (Y ⊕ Y) := by
  let _ := Fintype.ofFinite Y
  let l := (Finset.univ : Finset Y).toList
  have h (i : Y) : i ∈ l := by simp [l]
  refine ⟨l,fun e => ?_,Finset.nodup_toList _,h,?_⟩
  · have := h (Classical.arbitrary Y)
    rw [e] at this; cases this
  · simp [l,Nat.card_eq_fintype_card,two_mul]

theorem simultaneous {E : ℕ → ℕ → Prop} (h : WordModel E) :
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (X K : Type) (_ : Group K)
      (π : FreeGroup X →* K) (ρ : FreeGroup X → Base Y →* MulAut RankFour)
      (v : ℕ → FreeGroup X),
      FiniteRecipe ρ ∧ Mounted π ρ ∧ (∀ i j, π (v i) = π (v j) ↔ E i j) ∧
      Fibre E (fun k => ρ (v k)) := by
  obtain ⟨n,S,_,w,hw,he⟩ := h
  obtain ⟨K,_,_,_,i,z,hi,hz,hK⟩ := overgroup (PresentedGroup S)
  let π := i.comp (PresentedGroup.mk S)
  obtain ⟨Y,_,_,ρ,hr,hc,hm⟩ := mounted_classification hK z hz π
  let v (k) := FreeGroup.mk (w k)
  have heval : Matrices (fun k => ρ (v k)) := by
    intro b p
    obtain ⟨c,rfl⟩ := all_codes p
    obtain ⟨f,hf,h⟩ := algorithm hr b
    exact ⟨_,hf.comp hw (.const c),fun k => h _ c⟩
  have he' (a b) : π (v a) = π (v b) ↔ E a b := by
    simpa only [π,MonoidHom.comp_apply,hi.eq_iff,v] using he a b
  refine ⟨Y,inferInstance,inferInstance,_,K,inferInstance,π,ρ,v,hr,hm,he',?_⟩
  refine ⟨blocks_of_recipe hr v,heval,print_list heval,fun k => hc.1 _,?_⟩
  intro a b
  obtain ⟨h,h₁,h₂⟩ := hc.2 (v a) (v b)
  exact ⟨h,h₁.trans (he' a b),h₂.trans (he' a b)⟩

theorem both {E : ℕ → ℕ → Prop} (h : WordModel E) : Both E := by
  obtain ⟨Y,_,_,X,K,_,π,ρ,v,hr,hm,he',hf⟩ := simultaneous h
  obtain ⟨l,hne,hl,hall,hlen⟩ := list_all Y
  let _ := Fintype.ofFinite (Y ⊕ Y)
  let e : Base Y ≃* FreeGroup (Fin (2 * l.length)) := (free_equiv Y).trans (FreeGroup.freeGroupCongr
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hlen.symm)))
  have := fp l
  have := residual l hl hne
  refine ⟨Y,inferInstance,l,e,fun k => ρ (v k),Closed l,inferInstance,project l,hne,hl,hall,presentation l,project_onto l,hf,
    pullback (torsion l hl hne) (radical l hl hne) _ (project_onto l) (lifts hl hall)
      hm hr hf.2.1 he'⟩

theorem universal_both : ∃ E, Universal E ∧ WordModel E ∧ Both E := by
  have h := realize_words ce ce_equiv ce_re
  exact ⟨ce,ce_universal,h,both h⟩

end ProfiniteFibres.Surface
