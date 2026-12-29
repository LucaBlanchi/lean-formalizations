module

public import Proofs.FiniteModel

@[expose] public section

namespace DenseSpectrum

open Set

variable {G X N H K : Type} [Group G]

/-- Every right congruence with finitely many classes refines to a finite group quotient. -/
theorem refine_quotient [Finite X] (f : G → X)
    (hf : ∀ a b, f a = f b → ∀ g, f (a*g) = f (b*g)) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : G →* H),
      ∀ a b, p a = p b → f a = f b := by
  let U : Subgroup G := {
    carrier := {g | f g = f 1}
    one_mem' := rfl
    mul_mem' := by
      intro a b ha hb
      exact (hf a 1 ha b).trans (by rw [one_mul];exact hb)
    inv_mem' := by
      intro a ha
      simpa using (hf a 1 ha a⁻¹).symm }
  have hi : Function.Injective (fun y : G ⧸ U => f (Quotient.out y)⁻¹) := by
    intro x y he
    have hh := hf _ _ he (Quotient.out y)
    rw [inv_mul_cancel] at hh
    exact (QuotientGroup.out_eq' x).symm.trans ((QuotientGroup.eq.mpr hh).trans (QuotientGroup.out_eq' y))
  have : Finite (G ⧸ U) := Finite.of_injective _ hi
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨G ⧸ U.normalCore,inferInstance,inferInstance,QuotientGroup.mk' U.normalCore,?_⟩
  intro a b h
  have hm : a*b⁻¹ ∈ U.normalCore := (QuotientGroup.eq_one_iff _).mp
    (show QuotientGroup.mk' U.normalCore (a*b⁻¹) = 1 by rw [map_mul,map_inv,h,mul_inv_cancel])
  simpa using hf (a*b⁻¹) 1 (U.normalCore_le hm) b

variable [Group H] [Finite H] [Group K] [Finite K] [Group N]

theorem finite_extension {ρ : G →* MulAut N} (p : G →* H) (q : N →* K)
    (hq : ∀ g, p g = 1 → ∀ n, q (ρ g n) = q n) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (φ : N ⋊[ρ] G →* L),
      ∀ a b, φ a = φ b → q a.left = q b.left := by
  let f := fun a : N ⋊[ρ] G => (q a.left,p a.right)
  have he (a b) (h : f a = f b) (g) : f (a*g) = f (b*g) := by
    have h₁ : q a.left = q b.left := congrArg Prod.fst h
    have h₂ : p a.right = p b.right := congrArg Prod.snd h
    have hh := hq (a.right*b.right⁻¹) (by rw [map_mul,map_inv,h₂,mul_inv_cancel]) (ρ b.right g.left)
    rw [← MulAut.mul_apply,←map_mul,inv_mul_cancel_right] at hh
    change (q (a.left * ρ a.right g.left),p (a.right*g.right)) =
      (q (b.left * ρ b.right g.left),p (b.right*g.right))
    simp only [map_mul,h₁,h₂,hh]
  obtain ⟨L,lg,lf,φ,hφ⟩ := refine_quotient f he
  exact ⟨L,lg,lf,φ,fun a b h => congrArg Prod.fst (hφ a b h)⟩

theorem finite_shift [MulAction G X] (p : G →* H) (q : X → K)
    (hq : ∀ g, p g = 1 → ∀ x, q (g • x) = q x) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L) (φ : Shift G X →* L),
      ∀ a b, φ a = φ b → FreeGroup.lift q a.left = FreeGroup.lift q b.left := by
  apply finite_extension p (FreeGroup.lift q)
  intro g h n
  have he : (FreeGroup.lift q).comp (act g) = FreeGroup.lift q :=
    FreeGroup.ext_hom _ _ (by intro x;simp [hq g h])
  exact DFunLike.congr_fun he n

end DenseSpectrum
