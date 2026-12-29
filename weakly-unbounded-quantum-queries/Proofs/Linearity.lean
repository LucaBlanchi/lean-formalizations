module

public import Proofs.Directions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pure verifier for all required tables. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A J I : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  (p : I → Cube J → A) (hp : Function.Injective (Function.uncurry p))

include hp in
theorem partial_verifier (s : Finset J) :
    Verifies ((s.card+1)*(2*Fintype.card (I × Cube J)+1)) (4*s.card+1)
      (1/((Fintype.card (I × Cube J):ℝ)*2^s.card))
      (fun x => (∀ l, x (p l 0)=0) ∧ (∀ i ∈ s, direction p i x)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,mul_one,zero_add,one_mul,mul_zero,
      notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    have h : Function.Injective (fun i => p i 0) := by
      intro i j he
      have hh : (i,(0:Cube J)) = (j,0) := hp he
      exact (Prod.mk.inj hh).1
    have le : Fintype.card I ≤ Fintype.card (I × Cube J) :=
      Fintype.card_le_of_injective (fun i => (i,(0:Cube J))) (by intro i j e;exact (Prod.mk.inj e).1)
    exact (checks.first _ h).test.weaken
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)) (by omega) le_rfl
  | insert j s hj ih =>
    let k := Fintype.card (I × Cube J)
    let a := 1/((k:ℝ)*2^s.card)
    have h : a ≤ 1/(k:ℝ) := one_div_le_one_div_of_le (by unfold k;positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hh := ih.and ((direction_test p hp j).weaken h le_rfl le_rfl) (by positivity)
    rw [card_insert_of_notMem hj,Nat.succ_mul,show 4*(s.card+1)+1=4*s.card+1+4 by omega,
      pow_succ,← mul_assoc,← div_div]
    convert hh using 2
    simp [and_left_comm,and_comm]

include hp in
theorem linearity :
    Verifies ((Fintype.card J+1)*(2*Fintype.card (I × Cube J)+1)) (4*Fintype.card J+1)
      (4*probability I (Cube J)) ((dots J).valid p) := by
  have he : Fintype.card (Cube J) = 2^Fintype.card J := by simp
  have ha : 1/((Fintype.card (I × Cube J):ℝ)*2^Fintype.card J) =
      4*probability I (Cube J) := by
    rw [probability,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,he]
    push_cast
    field_simp
  have ht := partial_verifier p hp univ
  simp only [card_univ,ha,mem_univ,forall_const] at ht
  rw [show (dots J).valid p = (fun x => (∀ l, x (p l 0)=0) ∧ (∀ i, direction p i x)) from
    funext fun x => propext (valid_iff p x)]
  exact ht

end WeakQueries
