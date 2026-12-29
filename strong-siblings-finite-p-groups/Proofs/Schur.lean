module
public import Proofs.Quotients
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Trace
@[expose] public section
noncomputable section
namespace StrongSiblings
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [Fintype K]
variable [Algebra (ZMod p) K]
set_option linter.unusedSectionVars false
namespace Data
variable (D : Data p K)
namespace G
variable {D} {d e : K}

open Representation
variable {k U : Type} [Field k] [IsAlgClosed k] [AddCommGroup U] [Module k U]
  [FiniteDimensional k U] (ρ : Representation k (D.G d) U) [ρ.IsIrreducible]

theorem central_scalar (z : Z p) : ∃ a : k, ρ (cen D d z) = a • 1 := by
  let T : IntertwiningMap ρ ρ := ⟨ρ (cen D d z),fun g => by
    change ρ _ * ρ _ = ρ _ * ρ _
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp
      ((central_iff (cen D d z)).mpr rfl) g]⟩
  obtain ⟨a,ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 T
  rw [IntertwiningMap.algebraMap_apply] at ha
  exact ⟨a,congrArg IntertwiningMap.toLinearMap ha.symm⟩

theorem scalar_inj (a b : k) (h : a • (1 : Module.End k U) = b • 1) (v : U) (hv : v ≠ 0) : a = b := by
  exact (smul_left_injective k hv) (show a • v = b • v from DFunLike.congr_fun h v)

theorem low_pow (z : ZMod p × ZMod p) (n : ℕ) :
    low D d z ^ n = low D d (n • z) := by
  induction n with
  | zero => simp [low]
  | succ n ih => rw [pow_succ,ih,add_smul,one_smul,low,low,low,map_add,cen_add]

theorem kernel_nontrivial : ρ.ker ≠ ⊥ := by
  classical
  intro hk
  have hinj := ((MonoidHom.ker_eq_bot_iff ρ).mp hk)
  have hn : Nontrivial U := by
    by_contra! h
    have eq : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      ext x; simp [Subsingleton.elim x 0]
    exact bot_ne_top eq
  obtain ⟨v,hv⟩ := exists_ne (0 : U)
  choose a ha using fun w => central_scalar ρ (small p w)
  have ha' (w : ZMod p × ZMod p) : a w ^ p = 1 := by
    have he := map_pow ρ (low D d w) p
    have hh : p • w = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), CharP.cast_eq_zero, zero_smul]
    rw [low_pow,hh,low,map_zero,cen_zero,map_one,low,ha,smul_pow,one_pow] at he
    exact scalar_inj _ _ (he.symm.trans (one_smul k (1 : Module.End k U)).symm) v hv
  have hai : Function.Injective a := by
    intro w t hw
    have h := hinj ((ha w).trans (by rw [hw,← ha]))
    exact small_inj (congrArg G.z h)
  have hsub : Finset.univ.image a ⊆ (Polynomial.nthRoots p (1 : k)).toFinset := by
    intro b hb
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hb
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (Fact.out : p.Prime).pos).mpr (ha' w))
  have hc := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  rw [Finset.card_image_of_injective _ hai,Finset.card_univ,Fintype.card_prod,ZMod.card] at hc
  have hp := (Fact.out : p.Prime)
  exact (not_lt.mpr hc) (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos)

