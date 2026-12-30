module
public import Proofs.Pencil.Special
public import Mathlib.Algebra.Field.ZMod

@[expose] public noncomputable section
namespace WordTests.Reconstruct
open Function
open scoped Classical commutatorElement

variable {G H : Type} [CommGroup G] [CommGroup H] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem killed (exp : ∀ a : G, a ^ p = 1) (x : Additive G) : p • x = 0 :=
  congrArg Additive.ofMul (exp x.toMul)

theorem splitAux (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive G)] (N : Subgroup G) :
    ∃ L : Subgroup G, IsCompl L N := by
  let e : Subgroup G ≃o Submodule (ZMod p) (Additive G) :=
    (Subgroup.toAddSubgroup (G := G)).trans (AddSubgroup.toZModSubmodule p)
  obtain ⟨L,hL⟩ := Submodule.exists_isCompl (e N)
  exact ⟨e.symm L, e.isCompl_iff.mpr (by rw [e.apply_symm_apply]; exact hL.symm)⟩

theorem split (exp : ∀ a : G, a ^ p = 1) (N : Subgroup G) :
    ∃ L : Subgroup G, IsCompl L N := by
  let _ : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (killed exp)
  exact splitAux p N

variable [Finite G] [Finite H]

theorem rankCard (G : Type) [CommGroup G] [Finite G] [Module (ZMod p) (Additive G)] :
    Nat.card G = p ^ Module.finrank (ZMod p) (Additive G) := by
  have e := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive G)
  rw [Nat.card_eq_fintype_card (α := ZMod p),ZMod.card] at e
  exact e

theorem elementary_aux (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive G)] [Module (ZMod p) (Additive H)]
    (same : Nat.card G = Nat.card H) : Nonempty (G ≃* H) := by
  have he : Module.finrank (ZMod p) (Additive G) = Module.finrank (ZMod p) (Additive H) := by
    apply Nat.pow_right_injective (show 1 < p from (Fact.out : p.Prime).one_lt)
    exact (rankCard G (p := p)).symm.trans (same.trans (rankCard H))
  let e := LinearEquiv.ofFinrankEq (R := ZMod p) (Additive G) (Additive H) he
  exact ⟨{ toFun := fun x => (e (Additive.ofMul x)).toMul
           invFun := fun y => (e.symm (Additive.ofMul y)).toMul
           left_inv := fun x => congrArg Additive.toMul (e.symm_apply_apply (Additive.ofMul x))
           right_inv := fun x => congrArg Additive.toMul (e.apply_symm_apply (Additive.ofMul x))
           map_mul' := fun x y => congrArg Additive.toMul (e.map_add (Additive.ofMul x) (Additive.ofMul y)) }⟩

theorem elementary_iso (expG : ∀ a : G, a ^ p = 1) (expH : ∀ a : H, a ^ p = 1)
    (same : Nat.card G = Nat.card H) : Nonempty (G ≃* H) := by
  let _ : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (killed expG)
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule (killed expH)
  exact elementary_aux p same

end WordTests.Reconstruct
