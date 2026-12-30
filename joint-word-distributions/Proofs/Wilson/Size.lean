module
public import Proofs.Wilson.Plane

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {p e : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
  {L : Dual (ZMod p) K} {a : K}

theorem notTwo (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast (show ((2:ℕ) : ZMod p) ≠ 0 by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h))

theorem sizes (hp : 3 ≤ p) (hK : Nat.card K = p^e) (hl : L ≠ 0) (ha : Outside (ZMod p) a) :
    Nat.card (Box (net L a)) = p^(2*e+2) ∧ commutator (Box (net L a)) =
      Subgroup.center (Box (net L a)) ∧ Nat.card (commutator (Box (net L a))) = p^2 ∧
      Nat.card (Box (net L a) ⧸ Subgroup.center (Box (net L a))) = p^(2*e) ∧
      ∀ g : Box (net L a), g^p = 1 := by
  have h2 := notTwo hp
  have hn := nd hl a
  have hd := derived h2 hn (full hl ha)
  have hc : Nat.card (Dual (ZMod p) (ZMod p × ZMod p)) = p^2 := by
    rw [card_space (ZMod p),Nat.card_zmod,Subspace.dual_finrank_eq,finrank_prod,finrank_self]
  have hz := (Nat.card_congr (centreEquiv h2 hn)).trans hc
  have ht : Nat.card (Box (net L a)) = p^(2*e+2) := by
    rw [Nat.card_congr (coords _),Nat.card_prod,hc,Nat.card_prod,hK,pow_add, two_mul,pow_add]
  refine ⟨ht,hd,hd.symm ▸ hz,?_,?_⟩
  · have eq := (Subgroup.center (Box (net L a))).card_eq_card_quotient_mul_card_subgroup
    rw [ht,hz,pow_add] at eq
    exact Nat.eq_of_mul_eq_mul_right (by positivity) eq.symm
  · intro g
    rw [pow_box]
    simp [← Nat.cast_smul_eq_nsmul (ZMod p)]
    rfl

end WordTests.Wilson
