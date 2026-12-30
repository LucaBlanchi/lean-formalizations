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

/-- The extra factorization data used for pullback to other bases. -/
def Mounted {Y : Type} (π : FreeGroup X →* K)
    (ρ : FreeGroup X → Base Y →* MulAut RankFour) :=
  ∃ (R Q : Type) (_ : Group R) (_ : Group Q) (I : Input (FreeGroup Y) R Q)
      (σ : Double R →* MulAut Plane) (w : FreeGroup X → R), Rigid σ ∧
      (∀ a, ρ a = I.action (doubled σ) (w a)) ∧
      (∀ a b, I.π (w a) = I.π (w b) ↔ π a = π b) ∧
      ∀ a b, (I.π (w a))⁻¹ ≠ I.π (w b)

lemma mounted_quotient {Y : Type} [Finite Y] [Nontrivial Y]
    (S : Set (FreeGroup Y)) [Finite S]
    (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
    (hi : Invisible (PresentedGroup S)) (π : FreeGroup X →* K)
    (f : K →* PresentedGroup S) (hf : Function.Injective f)
    (z : PresentedGroup S) (hz : ∀ a b, (f a * z)⁻¹ ≠ f b * z) :
    ∃ (ρ : FreeGroup X → Base (Alphabet S) →* MulAut RankFour), FiniteRecipe ρ ∧ Classifies π ρ ∧ Mounted π ρ := by
  have hy : 1 < Nat.card Y := Finite.one_lt_card
  obtain ⟨τ,hτ,hr⟩ := representation (Y ⊕ Y) (by rw [Nat.card_sum]; omega)
  let σ := τ.comp (free_equiv Y).toMonoidHom
  have hs : Special σ := fun w => hτ (free_equiv Y w)
  have hr' : Rigid σ := hr.pull (free_equiv Y)
  have h := conditional S hc hi σ hr'
  obtain ⟨t,ht⟩ := PresentedGroup.mk_surjective S z
  choose v hv using fun i : X => PresentedGroup.mk_surjective S (f (π (FreeGroup.of i)))
  let d := FreeGroup.lift v
  have he : (PresentedGroup.mk S).comp d = f.comp π := by
    apply FreeGroup.ext_hom; intro i; simp [d,hv]
  have hw (w : FreeGroup X) : PresentedGroup.mk S (d w * t) = f (π w) * z := by
    rw [map_mul,ht,← MonoidHom.comp_apply,he,MonoidHom.comp_apply]
  refine ⟨_,recipe (canonical S hc hi) σ hs d t,⟨fun w => h.1 _,?_⟩,?_⟩
  case refine_2 =>
    refine ⟨_,_,_,_,canonical S hc hi,σ,fun w => d w * t,hr',fun _ => rfl,?_,?_⟩
    · intro a b
      change PresentedGroup.mk S _ = PresentedGroup.mk S _ ↔ _
      rw [hw,hw,mul_left_inj,hf.eq_iff]
    · intro a b
      change (PresentedGroup.mk S _)⁻¹ ≠ PresentedGroup.mk S _
      rw [hw,hw]; exact hz _ _
  intro w u
  obtain ⟨hh,h'⟩ := h.2 (d w*t) (d u*t)
  rw [hw,hw,mul_left_inj,hf.eq_iff] at h'
  exact ⟨hh,h' (hz _ _)⟩

lemma through_quotient {Y : Type} [Finite Y] [Nontrivial Y]
    (S : Set (FreeGroup Y)) [Finite S]
    (hc : Function.Injective (MulAut.conj : PresentedGroup S →* MulAut (PresentedGroup S)))
    (hi : Invisible (PresentedGroup S)) (π : FreeGroup X →* K)
    (f : K →* PresentedGroup S) (hf : Function.Injective f)
    (z : PresentedGroup S) (hz : ∀ a b, (f a * z)⁻¹ ≠ f b * z) :
    ∃ (ρ : FreeGroup X → Base (Alphabet S) →* MulAut RankFour), FiniteRecipe ρ ∧ Classifies π ρ := by
  obtain ⟨ρ,hr,h,_⟩ := mounted_quotient S hc hi π f hf z hz
  exact ⟨ρ,hr,h⟩

end ProfiniteFibres
