module

public import Proofs.Marker

@[expose] public noncomputable section

namespace ProfiniteFibres

open Monoid CategoryTheory

abbrev Base (Y : Type) := Double (FreeGroup Y)

def FiniteRecipe {X Y : Type} (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  ∃ (A B : Base Y →* MulAut Plane) (E : FreeGroup X →* MulAut Plane)
    (t : MulAut Plane), Special A ∧ Special B ∧ Special E ∧
    (∀ a b, area (t a) (t b) = area a b) ∧
    ∀ w b, ρ w (Coprod.inl b) = MulEquiv.prodCongr (A (Coprod.inl b)) (B (Coprod.inl b)) ∧
      ρ w (Coprod.inr b) = MulEquiv.prodCongr (A (Coprod.inr b))
        (MulAut.conj (E w * t) (B (Coprod.inr b)))

abbrev GroupOf {Y : Type} (φ : Base Y →* MulAut RankFour) :=
  SemidirectProduct RankFour (Base Y) φ

def Classifies {K X Y : Type} [Group K] (π : FreeGroup X →* K)
    (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  (∀ w, Group.IsFinitelyPresented (GroupOf (ρ w)) ∧ Group.ResiduallyFinite (GroupOf (ρ w)) ∧
    NoTorsion (GroupOf (ρ w))) ∧
  ∀ s t, Nonempty (Hat (GroupOf (ρ s)) ≅ Hat (GroupOf (ρ t))) ∧
    (Nonempty (GroupOf (ρ s) ≃* GroupOf (ρ t)) ↔ π s = π t) ∧
    (AbstractComm (GroupOf (ρ s)) (GroupOf (ρ t)) ↔ π s = π t)

lemma recipe {X Y R Q : Type} [Group R] [Group Q]
    (I : Input (FreeGroup Y) R Q) (σ : Double R →* MulAut Plane) (hσ : Special σ)
    (d : FreeGroup X →* R) (z : R) :
    FiniteRecipe (fun w => I.action (doubled σ) (d w * z)) := by
  let A := σ.comp I.left
  let B := σ.comp (diagonal I.ν)
  let E := (σ.comp Coprod.inl).comp d
  refine ⟨A,B,E,σ (Coprod.inl z),fun _ => hσ _,fun _ => hσ _,fun _ => hσ _,hσ _,?_⟩
  intro w b
  constructor
  · rfl
  change MulEquiv.prodCongr (A (Coprod.inr b))
    (σ (twistHom _ (Coprod.inr (I.ν b)))) = _
  rw [twist_r,map_mul,map_mul,map_inv,map_mul Coprod.inl,map_mul]
  rfl

variable {K X : Type} [Group K]

lemma through_quotient {Y : Type} [Finite Y] [Nontrivial Y]
    (S : Set (FreeGroup Y)) [Finite S]
    (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
    (hi : Invisible (PresentedGroup S)) (π : FreeGroup X →* K)
    (f : K →* PresentedGroup S) (hf : Function.Injective f)
    (z : PresentedGroup S) (hz : ∀ a b, (f a * z)⁻¹ ≠ f b * z) :
    ∃ (ρ : FreeGroup X → Base (Alphabet S) →* MulAut RankFour), FiniteRecipe ρ ∧ Classifies π ρ := by
  obtain ⟨σ,hs,h⟩ := word_data S hc hi
  obtain ⟨t,ht⟩ := PresentedGroup.mk_surjective S z
  choose v hv using fun i : X => PresentedGroup.mk_surjective S (f (π (FreeGroup.of i)))
  let d := FreeGroup.lift v
  have he : (PresentedGroup.mk S).comp d = f.comp π := by
    apply FreeGroup.ext_hom; intro i; simp [d,hv]
  have hw (w : FreeGroup X) : PresentedGroup.mk S (d w * t) = f (π w) * z := by
    rw [map_mul,ht,← MonoidHom.comp_apply,he,MonoidHom.comp_apply]
  refine ⟨_,recipe (canonical S hc hi) σ hs d t,fun w => h.1 _,?_⟩
  intro w u
  obtain ⟨hh,h'⟩ := h.2 (d w*t) (d u*t)
  rw [hw,hw,mul_left_inj,hf.eq_iff] at h'
  exact ⟨hh,h' (hz _ _)⟩

end ProfiniteFibres
