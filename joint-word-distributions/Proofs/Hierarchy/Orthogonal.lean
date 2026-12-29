module
public import Proofs.Hierarchy.Dual
@[expose] public section
noncomputable section
namespace TwoProfiles
open Classical WordTests
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
attribute [local instance] ZMod.algebra
variable {a b : K} {s r n : ℕ}

open Module
def signBit (x : F) : ℝ := if x = 0 then 1 else -1

theorem flip_sign (x : F) : signBit (x+1) = -signBit x := by
  rcases bit x with rfl|rfl <;> simp [signBit,CharTwo.add_self_eq_zero]

def phase (L : Dual F K) (x : Fin r → Box a) (y : Fin r → K) :=
  if ∀ i, (x i).x = 0 ∧ (x i).s = 0 then signBit (∑ i, L (y i * (x i).z)) else 0

theorem inversion {L : Dual F K} (h : L ≠ 0) (x : Fin r → Box a) :
    δ x = avg (phase L x) := by
  by_cases hx : x = 1
  · subst x
    have e : phase L (1 : Fin r → Box a) = fun _ => 1 := by funext y;simp [phase,signBit]
    rw [e,avg_const,δ_one]
  rw [show δ x = 0 by simp [δ,hx]]
  by_cases hc : ∀ i, (x i).x = 0 ∧ (x i).s = 0
  swap
  · have e : phase L x = fun _ => 0 := by funext y;simp [phase,hc]
    rw [e,avg_const]
  have hw : ∃ i, (x i).z ≠ 0 := by
    by_contra! h'
    apply hx
    funext i
    exact Box.ext (hc i).1 (h' i) (hc i).2
  obtain ⟨i,hi⟩ := hw
  obtain ⟨t,ht⟩ := hits_one h
  let z : Fin r → K := Pi.single i (t / (x i).z)
  have he (y : Fin r → K) : phase L x y = -(phase L x (y+z)) := by
    have hz : (∑ j, L (z j * (x j).z)) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [z,div_mul_cancel₀ _ hi,ht]
      · intro j _ hj
        simp [z,Pi.single_eq_of_ne hj]
      simp
    unfold phase; rw [ite_eq_left hc,ite_eq_left hc];simp only [Pi.add_apply,add_mul,map_add,Finset.sum_add_distrib,hz,flip_sign,neg_neg]
  have eq := avg_equiv (Equiv.addRight z) (phase L x) (fun y => -phase L x y) he
  rw [avg_sum,avg_sum (fun y => -phase L x y),Finset.sum_neg_distrib,neg_div] at eq
  rw [avg_sum]
  linarith

end TwoProfiles
