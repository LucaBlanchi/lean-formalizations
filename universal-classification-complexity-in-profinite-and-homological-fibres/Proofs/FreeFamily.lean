module

public import Proofs.RelatorLists

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical

open Monoid CategoryTheory

abbrev Split {B : Type} [Group B] (ρ : B →* MulAut RankFour) :=
  SemidirectProduct RankFour B ρ

def Blocks {B : Type} [Group B] (ρ : ℕ → B →* MulAut RankFour) :=
  ∀ i b, ∃ A C : MulAut Plane,
    (∀ x y, area (A x) (A y) = area x y) ∧ (∀ x y, area (C x) (C y) = area x y) ∧
    ρ i b = MulEquiv.prodCongr A C

def Fibre {B : Type} [Group B] (E : ℕ → ℕ → Prop) (ρ : ℕ → B →* MulAut RankFour) :=
  Blocks ρ ∧ Matrices ρ ∧ Printed (fun i => Split (ρ i)) ∧
  (∀ i, Group.IsFinitelyPresented (Split (ρ i)) ∧ Group.ResiduallyFinite (Split (ρ i)) ∧
    NoTorsion (Split (ρ i))) ∧
  ∀ i j, Nonempty (Hat (Split (ρ i)) ≅ Hat (Split (ρ j))) ∧
    (Nonempty (Split (ρ i) ≃* Split (ρ j)) ↔ E i j) ∧
    (AbstractComm (Split (ρ i)) (Split (ρ j)) ↔ E i j)

def FreeFamily (E : ℕ → ℕ → Prop) :=
  ∃ (Y : Type) (_ : Finite Y) (m : ℕ) (_ : Base Y ≃* FreeGroup (Fin m))
    (ρ : ℕ → Base Y →* MulAut RankFour), Fibre E ρ

variable {X Y : Type}

lemma blocks_of_recipe {ρ : FreeGroup X → Base Y →* MulAut RankFour}
    (h : FiniteRecipe ρ) (w : ℕ → FreeGroup X) : Blocks (fun i => ρ (w i)) := by
  obtain ⟨A,C,D,t,hA,hC,hD,ht,h⟩ := h
  intro i b
  induction b using Coprod.induction_on with
  | inl a => exact ⟨_,_,hA _,hC _,(h _ a).1⟩
  | inr a =>
    refine ⟨_,_,hA _,?_,(h _ a).2⟩
    let u := D (w i) * t
    have hu (x y) : area (u x) (u y) = area x y := (hD _ _ _).trans (ht x y)
    intro x y
    change area (u (C _ (u⁻¹ x))) (u (C _ (u⁻¹ y))) = _
    rw [hu,hC,← hu (u⁻¹ x) (u⁻¹ y),MulAut.apply_inv_self,MulAut.apply_inv_self]
  | mul x y hx hy =>
    obtain ⟨a,b,ha,hb,hx⟩ := hx
    obtain ⟨c,d,hc,hd,hy⟩ := hy
    refine ⟨a*c,b*d,fun p q => (ha _ _).trans (hc p q),
      fun p q => (hb _ _).trans (hd p q),?_⟩
    dsimp only at hx hy ⊢
    rw [map_mul,hx,hy]
    rfl

theorem free {E : ℕ → ℕ → Prop} (h : WordModel E) : FreeFamily E := by
  obtain ⟨n,S,_,w,hw,he⟩ := h
  obtain ⟨Y,_,m,e,ρ,hr,hc,ha⟩ := effective S
  let v (i) := FreeGroup.mk (w i)
  have heval : Matrices (fun i => ρ (v i)) := by
    intro b p
    obtain ⟨f,hf,h⟩ := ha b p
    exact ⟨_,hf.comp hw,fun i => h _⟩
  refine ⟨Y,inferInstance,m,e,_,blocks_of_recipe hr v,heval,print_list heval,fun i => hc.1 _,?_⟩
  intro i j
  obtain ⟨h,h₁,h₂⟩ := hc.2 (v i) (v j)
  exact ⟨h,h₁.trans (he i j),h₂.trans (he i j)⟩

theorem universal_free : ∃ E, Universal E ∧ WordModel E ∧ FreeFamily E := by
  have h := realize_words ce ce_equiv ce_re
  exact ⟨ce,ce_universal,h,free h⟩

end ProfiniteFibres.Machine
