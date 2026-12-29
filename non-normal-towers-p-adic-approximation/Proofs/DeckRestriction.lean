module

public import Proofs.Deck
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The complexes on intermediate levels are always obtained from the
same equivariant differential. Double invariants recover single invariants. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module

variable {U A B R : Type} [Group U] [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Module R A] [Module R B] {D : ℕ → Subgroup U} {p : ℕ}

lemma Filtration.normal_level (f : Filtration p D) (i : ℕ) : (D i).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have h := f.shrink (show i ≤ i+0+1 by omega)
    (f.comm i 0 n g⁻¹ hn (by rw [f.start]; trivial))
  have hm := (D i).mul_mem hn h
  simpa [mul_assoc] using hm

variable (ρ : U →* Module.End R B) (N : Subgroup U) [N.Normal]

def actionN : U →* Module.End R (linFixed ρ N) where
  toFun g := (ρ g).restrict (by
    intro b hb h hh
    change ρ h (ρ g b) = ρ g b
    rw [←Module.End.mul_apply,←map_mul,
      show h*g = g*(g⁻¹*h*g) by simp [mul_assoc],map_mul,Module.End.mul_apply]
    have h' : g⁻¹*h*g ∈ N := by simpa using Subgroup.Normal.conj_mem (inferInstance : N.Normal) h hh g⁻¹
    rw [hb _ h'])
  map_one' := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change ρ 1 b.val = b.val
    rw [map_one]; rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    change ρ (g*h) b.val = ρ g (ρ h b.val)
    rw [map_mul]; rfl

def quotientAction : U ⧸ N →* Module.End R (linFixed ρ N) :=
  QuotientGroup.lift N (actionN ρ N) (by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearMap.ext
    intro b
    exact Subtype.ext (b.property g hg))

def twice {H : Subgroup U} (le : N ≤ H) :
    linFixed ρ H ≃ₗ[R] linFixed (quotientAction ρ N) (H.map (QuotientGroup.mk' N)) where
  toFun x := ⟨⟨x.val,fun n hn => x.property n (le hn)⟩,by
    rintro _ ⟨g,hg,rfl⟩
    exact Subtype.ext (x.property g hg)⟩
  invFun x := ⟨x.val.val,fun g hg => congrArg Subtype.val (x.property _ ⟨g,hg,rfl⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Deck

variable (C : Deck U R A B)

def level : Deck (U ⧸ N) R (linFixed C.src N) (linFixed C.tgt N) where
  src := quotientAction C.src N
  tgt := quotientAction C.tgt N
  δ := C.restricted N
  equivariant := by
    intro g a
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective N g
    exact Subtype.ext (C.equivariant h _)

def levelEquiv {H : Subgroup U} (le : N ≤ H) :
    C.downstairs H ≃ₗ[R] (C.level N).downstairs (H.map (QuotientGroup.mk' N)) :=
  Submodule.Quotient.equiv _ _ (twice C.tgt N le) (by
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨twice C.src N le a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,⟨(twice C.src N le).symm a,rfl⟩,rfl⟩)

end Deck

end NonNormalTower
