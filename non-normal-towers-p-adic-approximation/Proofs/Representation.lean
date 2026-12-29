module

public import Proofs.Moving
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-! The finite-field congruence follows from the set version by taking
cardinalities, with no semisimplicity assumption. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Set Module

variable {p d : ℕ} {U K V : Type} [Group U] [Field K] [AddCommGroup V] [Module K V]
  {D : ℕ → Subgroup U} {H : Subgroup U}

def linFixed {R : Type} [CommRing R] [Module R V] (ρ : U →* Module.End R V) (H : Subgroup U) : Submodule R V where
  carrier := {z | ∀ h ∈ H, ρ h z = z}
  add_mem' := fun hx hy h hh => by rw [map_add, hx h hh,hy h hh]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun a _ hz h hh => by rw [map_smul,hz h hh]

def forget (ρ : U →* Module.End K V) : Motion U V where
  toFun g :=
    { toFun := ρ g
      invFun := ρ g⁻¹
      left_inv := fun z => by
        rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one]; rfl
      right_inv := fun z => by
        rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one]; rfl }
  map_one' := by ext z; change ρ 1 z = z; rw [map_one]; rfl
  map_mul' := by intros x y; ext z; change ρ (x*y) z = ρ x (ρ y z); rw [map_mul]; rfl

lemma dim_of_card {q m n b : ℕ} (co : q.Coprime b)
    (e : q^m ≡ q^n [MOD b]) : m ≡ n [MOD orderOf (q : ZMod b)] := by
  obtain ⟨u,eu⟩ := (ZMod.isUnit_iff_coprime q b).mpr co
  rw [←eu,orderOf_units,←pow_eq_pow_iff_modEq]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,eu]
  rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow] at e

lemma ffield_proof [Fact p.Prime] [Finite K] [FiniteDimensional K V] (f : Filtration p D)
    (deep : H ≤ D d) (ρ : U →* Module.End K V)
    (through : ∃ t, ∀ h ∈ D t, ρ h = 1) (co : (Nat.card K).Coprime p) :
    finrank K (linFixed ρ H) ≡ finrank K V [MOD orderOf (Nat.card K : ZMod (p^(d+1)))] := by
  obtain ⟨t,level⟩ := through
  have fact : D t ≤ (forget ρ).ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    ext z
    change ρ g z = z
    rw [level g hg]; rfl
  have : Finite V := Module.finite_of_finite K
  have h : Nat.card (linFixed ρ H) ≡ Nat.card V [MOD p^(d+1)] :=
    fixed_proof f deep (forget ρ) ⟨t,fact⟩
  apply dim_of_card (co.pow_right _)
  rwa [←Module.natCard_eq_pow_finrank,←Module.natCard_eq_pow_finrank]

end NonNormalTower
