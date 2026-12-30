module

public import Proofs.Cost.Skeleton
import Mathlib.Tactic.Positivity

/-! Masking an operand replaces its integer by one. Masking the scale of
a sum takes the larger remaining operand. Both changes preserve integrality. -/
@[expose] public noncomputable section
namespace AMC.Cost
open Finset

abbrev Mask := ℕ × ℕ → Bool

def update (w : Word) (K : Mask) (i k x y : ℕ) :=
  let u := if K (k,0) then x else 1
  let v := if K (k,1) then y else 1
  if w.mul i then u*v else if K (k,2) then u+v else max u v

def Masked (a b : ℕ → ℕ) (r : ℕ) (w : Word) (K : Mask) : Prop :=
  b 0 = 1 ∧ ∀ i < r, b (i+1) = if a (i+1) = a i^2 then b i^2 else
    update w K i (rank a i) (b (w.left i)) (b (w.right i))

variable {a b : ℕ → ℕ} {r i j k M : ℕ} {w : Word} {K : Mask}

lemma mask_exists (p : Plays a r w) (K : Mask) : ∃ b, Masked a b r w K := by
  induction r with
  | zero => exact ⟨fun _ => 1,rfl,by simp⟩
  | succ r ih =>
    obtain ⟨b,hb,h⟩ := ih (fun i hi => p i (by omega))
    let x := if a (r+1) = a r^2 then b r^2 else
      update w K r (rank a r) (b (w.left r)) (b (w.right r))
    let c := fun j => if j ≤ r then b j else x
    have co (j : ℕ) (hj : j ≤ r) : c j = b j := ite_eq_left hj
    refine ⟨c,(co _ (Nat.zero_le _)).trans hb,fun i hi => ?_⟩
    obtain ⟨u,v,_⟩ := p i hi
    rw [co i (by omega),co _ (by omega : w.left i ≤ r),co _ (by omega : w.right i ≤ r)]
    by_cases e : i = r
    · subst i;exact ite_eq_right (by omega)
    rw [co _ (by omega)]
    exact h i (by omega)

lemma Masked.squares (h : Masked a b r w K) (hi : i < r) (e : a (i+1) = a i^2) :
    b (i+1) = b i^2 := by rw [h.2 i hi,ite_eq_left e]

lemma Masked.le (h : Masked a b r w K) (ha : Chain a r) (p : Plays a r w)
    (hi : i ≤ r) : 0 < b i ∧ b i ≤ a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [h.1,ha.1]
    | succ i =>
      rw [h.2 i hi]
      split
      · rename_i e
        have u := ih i (by omega) (by omega)
        rw [e]
        exact ⟨Nat.pow_pos u.1,Nat.pow_le_pow_left u.2 _⟩
      obtain ⟨l,m,e⟩ := p i hi
      have u := ih (w.left i) (by omega) (by omega)
      have v := ih (w.right i) (by omega) (by omega)
      rw [e]
      have aux (c : Bool) (x y : ℕ) (hx : 0 < x ∧ x ≤ y) :
          0 < (if c then x else 1) ∧ (if c then x else 1) ≤ y := by split <;> omega
      have z := aux (K (rank a i,0)) _ _ u
      have t := aux (K (rank a i,1)) _ _ v
      unfold update;dsimp only
      split
      · exact ⟨Nat.mul_pos z.1 t.1,Nat.mul_le_mul z.2 t.2⟩
      split <;> omega

lemma Masked.shadow (h : Masked a b r w K) (ha : Chain a r) (p : Plays a r w)
    (mono : Monotone a) (late : ∀ i < r, a (i+1) ≠ a i^2 → M ≤ i → K (rank a i,2) = false) :
    Shadow a b r M := by
  refine ⟨fun _ hi => h.le ha p hi,fun i hi lo => ?_⟩
  by_cases e : a (i+1) = a i^2
  · exact .inr ⟨i,le_rfl,i,le_rfl,by rw [h.squares hi e,sq],by rw [e,sq]⟩
  obtain ⟨l,m,eq⟩ := p i hi
  have act := h.2 i hi
  rw [ite_eq_right e,update,late i hi e lo] at act
  have copy (j : ℕ) (hj : j ≤ i) (he : b (i+1) = b j) :=
    show ∃ u ≤ i, b (i+1) = b u ∧ a u ≤ a (i+1) from ⟨j,hj,he,mono (by omega)⟩
  have one (he : b (i+1) = 1) := copy 0 (Nat.zero_le _) (he.trans h.1.symm)
  cases x : w.mul i <;> cases y : K (rank a i,0) <;> cases z : K (rank a i,1) <;>
    simp only [x,y,z,ite_false,ite_true,Bool.false_eq_true,mul_one,one_mul,max_self] at act eq
  · exact .inl (one act)
  · exact .inl (copy _ m (act.trans (max_eq_right (h.le ha p (by omega : w.right i ≤ r)).1)))
  · exact .inl (copy _ l (act.trans (max_eq_left (h.le ha p (by omega : w.left i ≤ r)).1)))
  · rcases le_total (b (w.left i)) (b (w.right i)) with u|u
    · exact .inl (copy _ m (act.trans (max_eq_right u)))
    exact .inl (copy _ l (act.trans (max_eq_left u)))
  · exact .inl (one act)
  · exact .inl (copy _ m act)
  · exact .inl (copy _ l act)
  exact .inr ⟨_,l,_,m,act,eq⟩

end AMC.Cost
