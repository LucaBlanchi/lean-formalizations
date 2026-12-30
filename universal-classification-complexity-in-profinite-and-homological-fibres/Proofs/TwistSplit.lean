module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Index

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable (M : Type) [AddCommGroup M] [AddGroup.FG M]

lemma decomposition :
    ∃ (n : ℕ) (Z : Type) (_ : AddCommGroup Z) (_ : Finite Z),
      Nonempty (M ≃+ (Fin n →₀ ℤ) × Z) := by
  obtain ⟨n,I,_,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod M
  let Z := ∀ i, ZMod (p i ^ e i)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact ⟨n,Z,inferInstance,inferInstance,⟨f.trans
    ((AddEquiv.refl _).prodCongr (DirectSum.addEquivProd _))⟩⟩

abbrev multiples (m : ℕ) := (nsmulAddMonoidHom (α:=M) m).range
abbrev Modulo (m : ℕ) := M ⧸ multiples M m
abbrev modOut (m : ℕ) := QuotientAddGroup.mk' (multiples M m)

lemma mod_finite {m : ℕ} (hm : m ≠ 0) : Finite (Modulo M m) := by
  have := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg M hm
  infer_instance

def Separates (m : ℕ) := ∀ a : M, (∀ f : M →+ ℚ, f a = 0) → modOut M m a = 0 → a = 0

lemma separator : ∃ m : ℕ, m ≠ 0 ∧ Separates M m := by
  obtain ⟨n,Z,_,_,⟨f⟩⟩ := decomposition M
  refine ⟨Nat.card Z,Nat.card_pos.ne',?_⟩
  intro a hf ha
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff _).mp ha
  change Nat.card Z • b = a at hb
  apply f.injective
  rw [map_zero]
  apply Prod.ext
  · ext i
    let L : M →+ ℚ := {
      toFun := fun x => ((f x).1 i : ℚ)
      map_zero' := by simp
      map_add' := by intro x y; simp }
    exact Int.cast_injective (α:=ℚ) ((hf L).trans (Int.cast_zero).symm)
  rw [← hb,map_nsmul]
  change Nat.card Z • (f b).2 = 0
  exact card_nsmul_eq_zero'

end ProfiniteFibres.Ordinary.Twisted
