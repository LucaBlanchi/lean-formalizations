module

public import Proofs.CupPower

@[expose] public section

open scoped Simplicial
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

universe u
variable {X : SSet.{u}}

theorem detected (α : homology (ZMod 2) (⊥ : X.Subcomplex) m) (n : ℕ)
    (b : cocycles (ZMod 2) X m) (hb : EvenProduct (ZMod 2) X n b)
    (c : Chains (ZMod 2) X m) (hc : (relations (ZMod 2) ⊥ m).mkQ c = α.val)
    (hval : Finsupp.linearCombination (ZMod 2) b.val c = 1) :
    α ≠ 0 ∧ 2^n ≤ volume ⊥ α := by
  let z := evalCap ⊥ c b 0
  have hn : z ≠ 0 := by
    intro he
    have hh := aug_cap b c
    change augQ (ZMod 2) X z = _ at hh
    rw [he,map_zero,hval] at hh
    exact zero_ne_one hh
  have hα : α ≠ 0 := by
    intro hz
    have h : (relations (ZMod 2) ⊥ m).mkQ c = (relations (ZMod 2) ⊥ m).mkQ 0 := by
      rw [hc,hz,map_zero];rfl
    apply hn
    rw [show z = evalCap ⊥ c b 0 from rfl,evalCap_congr ⊥ c 0 b h (by omega)]
    simp [evalCap,readBack]
  have hz : z ∈ homology (ZMod 2) (⊥ : X.Subcomplex) 0 := by
    have hh (q : ℕ) (hq : q = m-m) :
        evalCap ⊥ c b q ∈ homology (ZMod 2) (⊥ : X.Subcomplex) q := by
      subst q
      exact cap_is_cycle _ _ (mem_homology_cycle _ _ _ hc) m le_rfl b
    exact hh 0 (by omega)
  let γ : homology (ZMod 2) (⊥ : X.Subcomplex) 0 := ⟨z,hz⟩
  have hp := product_path ⊥ α γ n b hb (by omega)
    (evalCap_congr _ _ _ _ ((represents _ α).2.trans hc.symm) (by omega))
  have h := path_bound ⊥ n α γ hp
  rw [ZMod.card, show 2-1=1 by decide, one_pow, one_mul] at h
  have hn' : γ ≠ 0 := fun h' => hn (congrArg Subtype.val h')
  exact ⟨hα, (Nat.le_mul_of_pos_right _ (volume_pos _ _ hn')).trans h⟩

end
end CapVolume.Projective
