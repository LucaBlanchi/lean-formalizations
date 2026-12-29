module

public import Proofs.Blocks

@[expose] public noncomputable section

namespace Mnev.Layout

variable {W N K : Type} [Fintype W] [Fintype K]

instance {X : Type} [LinearOrder X] [Finite X] : Finite (Rule X) :=
  Finite.of_injective (fun r => (r.l,r.r,r.u,r.v,r.mode)) (by
    rintro ⟨_,_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_,_⟩; simp)

def Allowed (c : Circuit W N K) (r : Rule (Mark W K)) :=
  ∀ y, c.Ok y → ∀ x, prints c y x → r.holds x

abbrev Rules (c : Circuit W N K) := {r // Allowed c r}

instance (c : Circuit W N K) : Fintype (Rules c) := Fintype.ofFinite _

def program (c : Circuit W N K) : Program (Mark W K) (Rules c) K where
  rule := Subtype.val
  test := probe c
  disjoint := by intro i j; simp [probe,M,test]

def scale (x : Mark W K → ℝ) : ℝ := x (M start 1) - x (M start 0)

def dis (x : Mark W K → ℝ) (i : Tag W K) (j : Fin 5) : ℝ :=
  (x (M i j) - x (M i 0)) / scale x

def memory (x : Mark W K → ℝ) (i : W) : ℝ := dis x (val i) 3

variable {x : Mark W K → ℝ} {c : Circuit W N K}

lemma scl_pos (h : Run (program c) x) : 0 < scale x :=
  sub_pos.mpr (h.mono (inside _ (by decide)))

lemma copy (h : Run (program c) x) {i j : Tag W K} (lt : num i < num j) (d a b : Fin 5)
    (hd : 0 < d) (ab : a < b)
    (e : ∀ y, c.Ok y → cells c y i d = cells c y j b - cells c y j a) :
    dis x j b - dis x j a = dis x i d := by
  let r : Rule (Mark W K) := ⟨M i 0,M i d,M j a,M j b,none,inside _ hd,inside _ ab,
    before lt _ _,by simp⟩
  have hr : Allowed c r := by
    intro y hy v hv
    change v (M j b) - v (M j a) = v (M i d) - v (M i 0)
    linarith [hv j a,hv j b,hv i d,e y hy]
  have z : x (M j b) - x (M j a) = x (M i d) - x (M i 0) := h.follows ⟨r,hr⟩
  unfold dis
  rw [← sub_div]
  congr 1
  linarith

lemma duplicate (h : Run (program c) x) {i j : Tag W K} (lt : num i < num j) (d b : Fin 5)
    (hd : 0 < d) (hb : 0 < b)
    (e : ∀ y, c.Ok y → cells c y i d = cells c y j b) : dis x j b = dis x i d := by
  have := copy h lt d 0 b hd hb (fun y hy => by rw [cells_zero,sub_zero,e y hy])
  rwa [show dis x j 0 = 0 by simp [dis], sub_zero] at this

lemma ratio (h : Run (program c) x) (i : Tag W K) (d b : Fin 5)
    (hd : 1 < d) (db : d < b)
    (e : ∀ y, c.Ok y → cells c y i b * cells c y i 1 = cells c y i 2 * cells c y i d) :
    dis x i b * dis x i 1 = dis x i 2 * dis x i d := by
  let r : Rule (Mark W K) := ⟨M i 1,M i 2,M i d,M i b,some (M i 0),
    inside _ (by decide),inside _ db,inside _ hd, by
      intro t ht; obtain rfl := Option.some.inj ht; exact inside _ (by decide)⟩
  have hr : Allowed c r := by
    intro y hy v hv
    have := e y hy
    rw [← hv,← hv,← hv,← hv] at this
    change (v (M i b) - v (M i d))*(v (M i 0) - v (M i 1)) =
      (v (M i 2) - v (M i 1))*(v (M i 0)-v (M i d))
    linarith
  have z : (x (M i b) - x (M i d))*(x (M i 0) - x (M i 1)) =
      (x (M i 2) - x (M i 1))*(x (M i 0)-x (M i d)) := h.follows ⟨r,hr⟩
  unfold dis
  rw [div_mul_div_comm,div_mul_div_comm]
  congr 1
  linarith

lemma unit (h : Run (program c) x) : dis x start 1 = 1 := div_self (scl_pos h).ne'

lemma val_unit (h : Run (program c) x) (i : W) : dis x (val i) 2 = 1 :=
  (duplicate h (to_val i) 1 2 (by decide) (by decide) (fun _ _ => rfl)).trans (unit h)

lemma gt (h : Run (program c) x) (i : W) : 1 < memory x i := by
  rw [← val_unit h i,memory,dis,dis]
  exact (div_lt_div_iff_of_pos_right (scl_pos h)).mpr
    (sub_lt_sub_right (h.mono (inside _ (show (2 : Fin 5) < 3 by decide))) _)

lemma inv (h : Run (program c) x) (i : W) : memory x i * dis x (val i) 1 = 1 := by
  rw [memory,ratio h _ 2 3 (by decide) (by decide),val_unit h,one_mul]
  intro y hy
  change y i * (1/y i) = 1*1
  have e : y i ≠ 0 := (zero_lt_one.trans (hy i).1).ne'
  field_simp

lemma consts (h : Run (program c) x) (i : W)
    (e : c.gate i = .two ∨ c.gate i = .three) : dis x (gate i) 2 = 2 ∧ dis x (gate i) 3 = 3 := by
  have g : num (start : Tag W K) < num (gate i : Tag W K) :=
    (to_val i).trans (to_gate i i)
  have f : ∀ y, c.Ok y → cells c y (gate i) = row5 1 2 3 4 := by
    intro y _
    rcases e with e|e <;> simp [gate,cells,e,gateRow]
  have one := duplicate h g 1 1 (by decide) (by decide) (fun y hy => by rw [f y hy]; rfl)
  have two := copy h g 1 1 2 (by decide) (by decide)
    (fun y hy => by rw [f y hy]; change (1 : ℝ) = 2 - 1; norm_num)
  have three := copy h g 1 2 3 (by decide) (by decide)
    (fun y hy => by rw [f y hy]; change (1 : ℝ) = 3 - 2; norm_num)
  constructor <;> linarith [unit h]

end Mnev.Layout
