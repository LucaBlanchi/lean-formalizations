module
public import Proofs.Hierarchy.Undetectable
public import Proofs.Hierarchy.Example
public import Proofs.Hierarchy.DetectScore
@[expose] public section
noncomputable section
namespace WordTests
open TwoProfiles
attribute [local instance] ZMod.algebra

/-- Strict hierarchy. Binary groups of fixed order suffice and the
separating test uses only r+2 variables. -/
theorem separation (r : ℕ) (hr : 0 < r) :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      Nat.card G = 2^(4*r+5) ∧ Nat.card H = 2^(4*r+5) ∧
      (∀ s, ∀ w : Words s r, prob G w = prob H w) ∧
      ∃ w : Words (r+2) (r+1), prob G w < prob H w := by

  obtain ⟨K,_,_,_,a,b,C,v,hK,hv,he,ha,hb⟩ := examples (r+1) (by omega)
  have hc (z : K) : Nat.card (Box z) = 2^(4*r+5) := by
    rw [Nat.card_congr (boxEquiv z),Nat.card_prod,Nat.card_prod,hK,
      show Nat.card F = 2 by simp [F,Nat.card_eq_fintype_card,ZMod.card]]
    rw [show 4*r+5 = 2*(r+1)+(2*(r+1)+1) by omega,pow_add,pow_succ]
  refine ⟨Box b,Box a,inferInstance,inferInstance,inferInstance,inferInstance,hc b,hc a,fun s w => ?_,relators C,detected C v hv he hb⟩
  exact undetected (by omega) (by omega) w

end WordTests
