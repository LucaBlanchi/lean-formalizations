module
public import Proofs.Transitive
public import Mathlib.Logic.Equiv.Fin.Rotate
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section
open Monoid.CoprodI
variable {d b : ℝ} {m : ℕ} {P : Fin m → Block d b}
namespace Rotor
variable {G H I : Type} [Group G] [Group H] [AddCommGroup I] {S : I → G} {n : ℕ}

abbrev Pos (n : ℕ) := Fin (n+1)
abbrev State (n : ℕ) (I G : Type) := Pos n → G × I
abbrev Choices (I : Type) := Bool × I × I

def zeroState : State n I G := fun _ => (1,0)

def change (a : I) (x : State n I G) : State n I G := fun i =>
  ((x i).1, (x i).2 + if i = 0 then a else 0)

def turn (S : I → G) (z : G × I) : G × I := (z.1 * S z.2,z.2)

def next (S : I → G) (x : State n I G) : State n I G :=
  fun i => if i = Fin.last n then turn S (x 0) else x (finRotate (n+1) i)

def prev (S : I → G) (x : State n I G) : State n I G :=
  fun i => if i = 0 then turn S (x (Fin.last n)) else x ((finRotate (n+1)).symm i)

def push (S : I → G) (t : Bool) : State n I G → State n I G := if t then next S else prev S

def action (S : I → G) (c : Choices I) (x : State n I G) : State n I G :=
  change c.2.2 (push S c.1 (change c.2.1 x))

def reverse (c : Choices I) : Choices I := (!c.1,-c.2.2,-c.2.1)

omit [AddCommGroup I] in
theorem turn_turn (hs : ∀ i, S i * S i = 1) (z : G × I) : turn S (turn S z) = z := by
  simp [turn,mul_assoc,hs]

omit [Group G] in
theorem cancel_change (a : I) (x : State n I G) : change (-a) (change a x) = x := by
  ext i <;> by_cases h : i = 0 <;> simp [change,h]

omit [AddCommGroup I] in
theorem push_push (hs : ∀ i, S i * S i = 1) (t : Bool) (x : State n I G) :
    push S (!t) (push S t x) = x := by
  funext i
  cases t
  · change next S (prev S x) i = _
    by_cases h : i = Fin.last n
    · simp [next,prev,h,turn_turn hs]
    have hn : finRotate (n+1) i ≠ 0 := by
      rw [← finRotate_last]
      exact (finRotate _).injective.ne h
    simp only [next,prev,ite_eq_right h,ite_eq_right hn,Equiv.symm_apply_apply]
  · change prev S (next S x) i = _
    by_cases h : i = 0
    · simp [next,prev,h,turn_turn hs]
    have hn : (finRotate (n+1)).symm i ≠ Fin.last n := by
      intro he
      apply h
      rw [← finRotate_last,← he,Equiv.apply_symm_apply]
    simp only [next,prev,ite_eq_right h,ite_eq_right hn,Equiv.apply_symm_apply]

theorem cancel_action (hs : ∀ i, S i * S i = 1) (c : Choices I) (x : State n I G) :
    action S (reverse c) (action S c x) = x := by
  simp only [action,reverse,cancel_change,push_push hs]

def move (n : ℕ) (hs : ∀ i, S i * S i = 1) (c : Choices I) : Equiv.Perm (State n I G) where
  toFun := action S (reverse c)
  invFun := action S c
  right_inv := cancel_action hs c
  left_inv := by
    intro x
    have e : reverse (reverse c) = c := by simp [reverse]
    simpa only [e] using cancel_action hs (reverse c) x

theorem flip_move (n : ℕ) (hs : ∀ i, S i * S i = 1) (c : Choices I) :
    (move n hs c)⁻¹ = move n hs (reverse c) := by
  have e : reverse (reverse c) = c := by simp [reverse]
  exact Equiv.ext fun x => (by change action S c x = action S (reverse (reverse c)) x;rw [e])

theorem last_ne (hn : 0 < n) : Fin.last n ≠ 0 := fun h =>
  hn.ne' (by simpa using congrArg Fin.val h)

theorem prev_zero (n : ℕ) : (finRotate (n+1)).symm 0 = Fin.last n :=
  (Equiv.symm_apply_eq _).mpr finRotate_last.symm

theorem move_nontriv (hn : 0 < n) (h : Mark S) (c : Choices I) : move n h.square c ≠ 1 := by
  intro he
  have e : action S c (zeroState (n := n)) = zeroState :=
    congrArg (fun f : Equiv.Perm (State n I G) => f⁻¹ zeroState) he
  rcases c with ⟨_|_,a,b⟩
  · have := congrArg Prod.fst (congrFun e 0)
    simp [action,push,change,prev,zeroState,turn,last_ne hn,h.nontriv] at this
  · have := congrArg Prod.fst (congrFun e (Fin.last n))
    simp [action,push,change,next,zeroState,turn,last_ne hn,h.nontriv] at this

theorem move_inj (hn : 1 < n) (h : Mark S) : Injective (move n h.square) := by
  rintro ⟨t,a,b⟩ ⟨u,c,d⟩ he
  have e : action S (t,a,b) (zeroState (n := n)) = action S (u,c,d) zeroState :=
    congrArg (fun f : Equiv.Perm (State n I G) => f⁻¹ zeroState) he
  have e0 := congrFun e 0
  have en := congrFun e (Fin.last n)
  have hn0 : 0 < n := by omega
  have f0 : finRotate (n+1) 0 ≠ 0 := by
    intro hh
    exact (last_ne hn0) ((finRotate _).injective (finRotate_last.trans hh.symm))
  have e1 := congrFun e (finRotate (n+1) 0)
  cases t <;> cases u <;>
    simp [action,push,change,next,prev,zeroState,turn,last_ne hn0,(last_ne hn0).symm,
      h.nontriv,Ne.symm (h.nontriv _),h.inj.eq_iff] at e0 en ⊢
  · have hh := congrArg Prod.snd e1
    simp only [action,push,change,prev,zeroState,Bool.false_eq_true,ite_false,ite_eq_right f0,
      Equiv.symm_apply_apply,ite_true,add_zero,zero_add] at hh
    aesop
  all_goals aesop

abbrev Shift (n : ℕ) (h : Mark S) := Subgroup.closure (range (move n h.square))
def shiftMark (n : ℕ) (h : Mark S) := small (move n h.square)

theorem shift_sym (hn : 1 < n) (h : Mark S) : Sym (shiftMark n h) := by
  refine ⟨fun _ _ he => move_inj hn h (congrArg Subtype.val he),
    fun c he => move_nontriv (by omega) h c (congrArg Subtype.val he),fun c => ?_,?_⟩
  · exact ⟨reverse c,Subtype.ext (by
      change move n h.square c * move n h.square (reverse c) = 1
      rw [← flip_move,mul_inv_cancel])⟩
  apply top_unique
  intro x _
  let M := Subgroup.closure (range (shiftMark n h))
  have hh : Shift n h ≤ M.map (Shift n h).subtype := by
    change Subgroup.closure (range (move n h.square)) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨c,rfl⟩
    exact ⟨shiftMark n h c,Subgroup.subset_closure ⟨c,rfl⟩,rfl⟩
  obtain ⟨a,ha,he⟩ := hh x.property
  exact (show a = x from Subtype.ext he) ▸ ha

end Rotor
end
end SpectralRadii.Walk
