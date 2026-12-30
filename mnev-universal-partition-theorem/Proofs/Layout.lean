module

public import Proofs.Instructions

@[expose] public noncomputable section

namespace Mnev.Layout

variable {W N K : Type} [Fintype W] [Fintype K]

def scale (x : Mark W K → ℝ) : ℝ := x (M start 1) - x (M start 0)

def dis (x : Mark W K → ℝ) (i : Tag W K) (j : Fin 5) : ℝ :=
  (x (M i j) - x (M i 0)) / scale x

def memory (x : Mark W K → ℝ) (i : W) : ℝ := dis x (val i) 3

variable {x : Mark W K → ℝ} {c : Circuit W N K}

lemma scl_pos (h : Run (program c) x) : 0 < scale x :=
  sub_pos.mpr (h.mono (inside _ (by decide)))

lemma rule (h : Run (program c) x) (t : Tag W K) (s : Fin 5)
    {r : Rule (Mark W K)} (e : instructions c t s = r) : r.holds x := by
  rw [← e]
  exact h.follows (t,s)

lemma copy (h : Run (program c) x) {i j : Tag W K} (lt : num i < num j) (d a b : Fin 5)
    (hd : 0 < d) (ab : a < b) (s : Fin 5) (e : instructions c j s = cp lt d a b hd ab) :
    dis x j b - dis x j a = dis x i d := by
  have z : x (M j b) - x (M j a) = x (M i d) - x (M i 0) := rule h j s e
  unfold dis
  rw [← sub_div]
  congr 1
  linarith

lemma duplicate (h : Run (program c) x) {i j : Tag W K} (lt : num i < num j) (d b : Fin 5)
    (hd : 0 < d) (hb : 0 < b) (s : Fin 5) (e : instructions c j s = cp lt d 0 b hd hb) :
    dis x j b = dis x i d := by
  have := copy h lt d 0 b hd hb s e
  rwa [show dis x j 0 = 0 by simp [dis], sub_zero] at this

lemma ratio (h : Run (program c) x) (i : Tag W K) (d b : Fin 5)
    (hd : 1 < d) (db : d < b) (s : Fin 5) (e : instructions c i s = rp i d b hd db) :
    dis x i b * dis x i 1 = dis x i 2 * dis x i d := by
  have z : (x (M i b) - x (M i d))*(x (M i 0) - x (M i 1)) =
      (x (M i 2) - x (M i 1))*(x (M i 0)-x (M i d)) := rule h i s e
  unfold dis
  rw [div_mul_div_comm,div_mul_div_comm]
  congr 1
  linarith

lemma unit (h : Run (program c) x) : dis x start 1 = 1 := div_self (scl_pos h).ne'

lemma val_unit (h : Run (program c) x) (i : W) : dis x (val i) 2 = 1 :=
  (duplicate h (to_val i) 1 2 (by decide) (by decide) 0 rfl).trans (unit h)

lemma gt (h : Run (program c) x) (i : W) : 1 < memory x i := by
  rw [← val_unit h i,memory,dis,dis]
  exact (div_lt_div_iff_of_pos_right (scl_pos h)).mpr
    (sub_lt_sub_right (h.mono (inside _ (show (2 : Fin 5) < 3 by decide))) _)

lemma inv (h : Run (program c) x) (i : W) : memory x i * dis x (val i) 1 = 1 := by
  rw [memory,ratio h _ 2 3 (by decide) (by decide) 1 rfl,val_unit h,one_mul]

lemma next (h : Run (program c) x) (i : Tag W K) (a b : Fin 5) (ha : 0 < a) (ab : a < b)
    (e : instructions c i a = tick i a b ha ab) : dis x i b = dis x i a + 1 := by
  have z : x (M i b) - x (M i a) = scale x := rule h i a e
  unfold dis
  have := (scl_pos h).ne'
  field_simp
  linarith

lemma consts (h : Run (program c) x) (i : W) {last}
    (e : instructions c (gate i) = standard i last) :
    dis x (gate i) 1 = 1 ∧ dis x (gate i) 2 = 2 ∧ dis x (gate i) 3 = 3 ∧ dis x (gate i) 4 = 4 := by
  have g : num (start : Tag W K) < num (gate i : Tag W K) :=
    (to_val i).trans (to_gate i i)
  have one := duplicate h g 1 1 (by decide) (by decide) 0 (by rw [e]; rfl)
  have two := next h (gate i) 1 2 (by decide) (by decide) (by rw [e]; rfl)
  have three := next h (gate i) 2 3 (by decide) (by decide) (by rw [e]; rfl)
  have four := next h (gate i) 3 4 (by decide) (by decide) (by rw [e]; rfl)
  exact ⟨by linarith [unit h],by linarith [unit h],by linarith [unit h],by linarith [unit h]⟩

end Mnev.Layout
