module

public import Proofs.Coefficients
public import Proofs.Shorten

@[expose] public section

open scoped Simplicial
open Finset
namespace CapVolume

noncomputable section

universe u
variable {X : SSet.{u}} {m n : ℕ}

theorem even_support (c : Chains (ZMod 2) X n) (hc : RelativeCycle ⊥ c)
    (hn : 0 < n) (he : n % 2 = 0) : Even c.support.card := by
  cases n with
  | zero => omega
  | succ k =>
    have hz := cycle_test (⊥ : X.Subcomplex) c hc (fun _ => (1 : ZMod 2))
      (fun x hx => (show False from hx).elim)
    have hsum : ∑ i ∈ range (k+2), (-1:ZMod 2)^i • (1:ZMod 2) = 1 := by
      rw [← sum_smul, show k+2 = 2*((k+1)/2)+1 by omega, alt_sum_odd, one_smul]
    have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    have hu (j : c.support) : c j = 1 := hone _ (Finsupp.mem_support_iff.mp j.property)
    simp only [hsum, hu, one_smul, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one] at hz
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hz)

theorem rounded (s : ℕ) (α : homology (ZMod 2) (⊥ : X.Subcomplex) m)
    (γ : homology (ZMod 2) (⊥ : X.Subcomplex) n) (p : CapPath (ZMod 2) ⊥ s α γ)
    (hn : 0 < n) (he : n % 2 = 0) :
    let b := max (total ⊥ γ 0) (total ⊥ γ 1)
    2 ^ s * (b + b % 2) ≤ volume ⊥ α := by
  have hb := path_bound ⊥ s α γ p
  rw [ZMod.card, show 2-1=1 by decide, one_pow, one_mul] at hb
  obtain ⟨c,hc,_,hv⟩ := reduced ⊥ γ
  have hm := Nat.even_iff.mp (even_support c hc hn he)
  have hl := max_le (class_bound ⊥ γ 0) (class_bound ⊥ γ 1)
  exact (Nat.mul_le_mul_left _ (by omega)).trans hb

end
end CapVolume
