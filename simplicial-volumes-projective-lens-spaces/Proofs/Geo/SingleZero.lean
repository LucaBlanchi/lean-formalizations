module

public import Proofs.Geo.Growth

/-! In dimension three one word replaces the three shuffles of the zero pair. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}
variable (B : Batch (ZMod r × ZMod r))

def shortened := (cycleBatch B 1 1).add (Batch.point [1,0,1])

omit [NeZero r] in lemma expand_shuffle (f : Test (ZMod r)) :
    (cycleBatch (B.add (Batch.point (0,0))) 1 1).apply f =
    (cycleBatch B 1 1).apply f + (f [1,0,0] - (f [0,1,0] - f [0,0,1])) := by
  rw [cycle_apply,cycle_apply,divided_step,divided_step]
  simp only [divided,Batch.apply_point,lead,Batch.apply_add,ins,pre]

lemma shorten (u : 1 < r) (g : FillsLoop 1 r B) : Integral (shortened B) 1 := by
  have t := fill_to_boundary g
  have h := shuffle_integral _ t (carry_value u t) u 1
  constructor
  · intro i
    rcases i with i|i
    · exact cycle_degree B 1 1 i
    rfl
  · intro f
    have e := h.closed f
    rw [expand_shuffle] at e
    rw [shortened,Batch.apply_add,Batch.apply_point]
    simp only [signed,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.tail_cons,
      signedRest,zero_add,add_zero] at e ⊢
    linarith
  have e := h.once
  rw [expand_shuffle] at e
  rw [shortened,Batch.apply_add,Batch.apply_point]
  have z : digit (0 : ZMod r) 0 = 0 := by simp [digit,show ¬r ≤ 0 by omega]
  have w : digit (0 : ZMod r) 1 = 0 := by simp [digit,ZMod.val_one'' u.ne',show ¬r ≤ 1 by omega]
  have j : digit (1 : ZMod r) 0 = 0 := by simp [digit,ZMod.val_one'' u.ne',show ¬r ≤ 1 by omega]
  simpa only [product_step,w,j,z,Nat.cast_zero,zero_mul,sub_zero,add_zero] using e

omit [NeZero r] in lemma shorten_fee (ω : Fee) : (shortened B).fee ω ≤ 1 + 3*B.fee ω := by
  rw [shortened,Batch.fee_add,add_comm]
  apply add_le_add (Batch.fee_point _ _)
  simpa [pairings] using cycle_fee ω B 1 1

end CyclicBar.Geo
