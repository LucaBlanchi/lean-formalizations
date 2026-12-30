module

public import Proofs.Rows

@[expose] public noncomputable section

namespace TwoProfiles.Characters
open Module Classical Representation
open scoped MonoidAlgebra
variable {X Y : Type} [Group X] [Group Y]

open Finset
variable [Fintype X]

def mass (x : X) : ℂ[X] := ∑ t : X, MonoidAlgebra.single (t*x*t⁻¹) 1

lemma recover {x y : X} (e : mass x = mass y) : IsConj x y := by
  by_contra hn
  have he := congrArg (fun z : ℂ[X] => z.coeff x) e
  have no (g : X) : g*y*g⁻¹ ≠ x := fun h => hn (isConj_iff.mpr ⟨g,h⟩).symm
  simp only [mass,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single,Finsupp.single_apply,ite_eq_right (no _),sum_const_zero] at he
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  have hp : 0 < (univ.filter (fun t : X => t*x*t⁻¹ = x)).card :=
    card_pos.mpr ⟨1,by simp⟩
  exact hp.ne' (by exact_mod_cast he)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ X V) [IsIrreducible ρ]

omit [FiniteDimensional ℂ V] [IsIrreducible ρ] in
lemma mass_apply (x : X) : ρ.asAlgebraHom (mass x) = ∑ t : X, ρ (t*x*t⁻¹) := by
  simp only [mass,map_sum,asAlgebraHom_single_one]

lemma mass_scalar (x : X) : ∃ c : ℂ, ρ.asAlgebraHom (mass x) = c • (1 : Module.End ℂ V) := by
  apply scalar ρ
  intro g
  rw [mass_apply,sum_mul,mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun t => ?_
  simp only [show Equiv.mulLeft g⁻¹ t = g⁻¹*t from rfl,← map_mul,mul_inv_rev,inv_inv,mul_assoc]
  rw [mul_inv_cancel_left]

lemma equal_mass (x y : X) (h : ρ.character x = ρ.character y) :
    ρ.asAlgebraHom (mass x) = ρ.asAlgebraHom (mass y) := by
  have tr (z : X) : LinearMap.trace ℂ V (ρ.asAlgebraHom (mass z)) =
      Fintype.card X • ρ.character z := by
    rw [mass_apply,map_sum]
    change ∑ t : X, ρ.character (t*z*t⁻¹) = _
    simp only [char_conj,sum_const,card_univ]
  obtain ⟨c,hc⟩ := mass_scalar ρ x
  obtain ⟨d,hd⟩ := mass_scalar ρ y
  have ht := (tr x).trans ((congrArg (Fintype.card X • ·) h).trans (tr y).symm)
  rw [hc,hd,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
  have hn := char_ne_zero ρ
  rw [character,map_one] at hn
  rw [hc,hd,mul_right_cancel₀ hn ht]
end

set_option backward.isDefEq.respectTransparency false in
lemma separate {x y : X} (h : ∀ χ : X → ℂ, Row χ → χ x = χ y) : IsConj x y := by
  apply recover
  have : NeZero (Nat.card X : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have ha : mass x - mass y ∈ Module.annihilator ℂ[X] ℂ[X] := by
    rw [← Submodule.annihilator_top,← IsSemisimpleModule.sSup_simples_eq_top,
      sSup_eq_iSup',Submodule.annihilator_iSup,Ideal.mem_iInf]
    intro i
    let V := RestrictScalars ℂ ℂ[X] i.val
    let _ : AddCommGroup V := inferInstance
    let _ : Module ℂ V := RestrictScalars.module ℂ ℂ[X] i.val
    let ρ : Representation ℂ X V := ofModule i.val
    have hi : IsIrreducible ρ := (isSimpleModule_iff_irreducible_ofModule i.val).mp i.property
    have : FiniteDimensional ℂ V := by
      let f : V →ₗ[ℂ] ℂ[X] := {
        toFun := fun x => (RestrictScalars.addEquiv ℂ ℂ[X] i.val x).val
        map_add' _ _ := rfl
        map_smul' c z := by
          change (algebraMap ℂ ℂ[X] c) * _ = c • _
          rw [Algebra.smul_def]
          rfl }
      exact FiniteDimensional.of_injective f (Subtype.val_injective.comp
        (RestrictScalars.addEquiv ℂ ℂ[X] i.val).injective)
    have he := equal_mass ρ x y (h _ ⟨V,inferInstance,inferInstance,this,ρ,hi,rfl⟩)
    rw [Submodule.mem_annihilator]
    intro m hm
    let v : V := (RestrictScalars.addEquiv ℂ ℂ[X] i.val).symm ⟨m,hm⟩
    have hh := DFunLike.congr_fun he v
    have hq := (ofModule_asAlgebraHom_apply_apply i.val (mass x) v).symm.trans
      (hh.trans (ofModule_asAlgebraHom_apply_apply i.val (mass y) v))
    rw [sub_smul,sub_eq_zero]
    exact congrArg Subtype.val ((RestrictScalars.addEquiv ℂ ℂ[X] i.val).symm.injective hq)
  simpa only [smul_eq_mul,mul_one,sub_eq_zero] using Module.mem_annihilator.mp ha 1

end TwoProfiles.Characters
