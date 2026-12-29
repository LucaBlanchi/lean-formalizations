module
public import Proofs.Corona
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The reflection test gives the signed moments through degree 2a−2. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe

def basic (A : Type) [Fintype A] : Option A → Op (Cube A)
  | none => LinearMap.id
  | some i => reflect i

theorem self_adj (i : Option A) (u v : Vec (Cube A)) :
    inner u (basic A i v) = inner (basic A i u) v := by
  cases i with
  | none => rfl
  | some i => exact (adj i u v).symm

theorem isometry (i : Option A) (u : Vec (Cube A)) :
    inner (basic A i u) (basic A i u) = inner u u := by
  rw [self_adj]
  cases i with
  | none => rfl
  | some i => rw [basic,invol]

omit [Fintype A] in
theorem word_low (l : List (Option A)) : word l ∈ low A (l.length+1) := by
  induction l with
  | nil => exact low_constant _
  | cons i l ih =>
    cases i with
    | none =>
      rw [show word (none :: l) = word l by ext; simp [word,letter]]
      exact low_mono (Nat.le_succ _) ih
    | some i => exact low_more ih i

theorem short_word (l : List (Option A)) (h : l.length < Fintype.card A) :
    runWord (basic A) l (encode 1) = encode (word l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [show runWord (basic A) (i::l) (encode 1) = basic A i (runWord (basic A) l (encode 1)) from rfl,
      ih (by simp at h;omega)]
    cases i with
    | none => rw [show word (none :: l) = word l by ext; simp [word,letter]];rfl
    | some i =>
      exact honest i (low_mono (by simp at h;omega) (word_low l))
        (low_mono h (word_low (some i::l)))

theorem reverse_word (l : List (Option A)) (u v : Vec (Cube A)) :
    inner u (runWord (basic A) l v) = inner (runWord (basic A) l.reverse u) v := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    rw [show runWord (basic A) (i::l) v = basic A i (runWord (basic A) l v) from rfl,
      self_adj,ih]
    simp [runWord]

theorem signed_moments (hc : 2 ≤ Fintype.card A) (l : List (Option A))
    (h : l.length ≤ 2*Fintype.card A - 2) :
    inner (encode 1) (runWord (basic A) l (encode 1)) = inner (charge A) (word l) := by
  let a := l.take (Fintype.card A - 1)
  let b := l.drop (Fintype.card A - 1)
  have e : l = a ++ b := (List.take_append_drop _ _).symm
  have ha : a.reverse.length < Fintype.card A := by simp [a];omega
  have hb : b.length < Fintype.card A := by simp [b];omega
  have eq : word (a++b) = word a.reverse * word b := by ext; simp [word]
  rw [e,eq,show runWord (basic A) (a++b) (encode 1) =
    runWord (basic A) a (runWord (basic A) b (encode 1)) by simp [runWord],
    reverse_word,short_word _ ha,short_word _ hb]
  exact gram hc (low_mono ha (word_low _)) (low_mono hb (word_low _))

theorem charge_gap (hc : 2 ≤ Fintype.card A) :
    0 < inner (encode (1:Vec (Cube A))) (encode 1) ∧
    inner (encode (1:Vec (Cube A))) (encode 1) < inner (charge A) (fun x => sign (conjunction A x)) := by
  have h : (1:Vec (Cube A)) ∈ low A (Fintype.card A) :=
    low_mono (by omega : 0+1 ≤ Fintype.card A) (low_constant _)
  have hh : (2:ℝ) < count A := by
    unfold count Cube
    rw [Fintype.card_fun,Fintype.card_bool]
    have := Nat.pow_le_pow_right (by decide : 0<2) hc
    exact_mod_cast (show 2 < 2^Fintype.card A from by omega)
  have hα : 1 < alpha A := (lt_div_iff₀ (by linarith : 0 < count A - 1)).mpr (by linarith)
  have hβ : alpha A < count A :=
    (div_lt_iff₀ (by linarith : 0 < count A - 1)).mpr (by nlinarith)
  have e : (fun x => sign (conjunction A x)) = (1:Vec (Cube A)) - (2:ℝ) • basis (top A) := by
    ext x;by_cases hx : x = top A <;>unfold top at hx <;>norm_num [conjunction,basis,hx,top]
  have g : inner (1:Vec (Cube A)) 1 = count A := by simp [count,inner]
  rw [gram hc h h,mul_one,e,sub_right,scale_right,charge,sub_left,sub_left,g,
    scale_left,scale_left,basis_norm,basis_left,basis_right,Pi.one_apply]
  constructor <;> linarith

end Probe
end ParityComposition
