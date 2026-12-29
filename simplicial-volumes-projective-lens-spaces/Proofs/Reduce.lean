module

public import Proofs.Impossible

@[expose] public section
namespace CyclicBar

variable {G : Type*} {z : Weighted G}

def red : R →+* F := ZMod.castHom (by decide : 2 ∣ 4) F

theorem red_cast (x : F) : red ↑x.val = x := by rw [map_natCast,ZMod.natCast_zmod_val]

theorem cases4 (x : R) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide

@[simp] theorem eval4_cons (p : R) (a : Word G) (z : Weighted G) (f : Word G → R) :
    eval4 ((p,a)::z) f = p * f a + eval4 z f := rfl
@[simp] theorem eval4_nil (f : Word G → R) : eval4 [] f = 0 := rfl

theorem split_terms (z : Weighted G) (f : Word G → R) :
    eval4 z f = eval4 (units z) f + eval4 (twos z) f := by
  induction z with
  | nil => simp [units,twos]
  | cons v z ih =>
    obtain ⟨p,w⟩ := v
    unfold units twos at ih ⊢
    rcases cases4 p with rfl|rfl|rfl|rfl <;>
      simp [ih,show (0:R) ≠ 1 by decide,show (1:R) ≠ 2 by decide,show (2:R) ≠ 1 by decide,show (3:R) ≠ 2 by decide,
        show (2:R) ≠ 3 by decide, show (0:R) ≠ 2 by decide, show (0:R) ≠ 3 by decide,
        add_assoc,add_comm,add_left_comm]

theorem red_eval (z : Weighted G) (f : Word G → R) :
    red (eval4 z f) = eval (reduction z) (fun w => red (f w)) := by
  induction z with
  | nil => rfl
  | cons v z ih =>
    obtain ⟨p,w⟩ := v
    unfold reduction units at ih ⊢
    rcases cases4 p with rfl|rfl|rfl|rfl <;>
      simp [ih,show (0:R) ≠ 1 by decide,show (2:R) ≠ 1 by decide,show (2:R) ≠ 3 by decide,show (0:R) ≠ 3 by decide,
        show red 2 = 0 by decide,show red 3 = 1 by decide]

variable [Add G]

theorem red_alt (w : Word G) (f : Word G → R) :
    red (alt f w) = rest (fun v => red (f v)) w := by
  induction w generalizing f with
  | nil => simp [alt,rest]
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w => simp only [alt,rest,map_sub,ih,CharTwo.sub_eq_add]

theorem red_cycle (h : Cycle4 z) : Cycle (reduction z) := by
  intro f
  have e := congrArg red (h (fun w => ↑(f w).val))
  rw [red_eval,map_zero] at e
  rw [← e]
  refine eval_congr fun w _ => ?_
  unfold delta delta4
  split
  · simp
  simp only [map_sub,red_alt,red_cast,CharTwo.sub_eq_add]

omit [Add G] in
theorem red_uniform {n : ℕ} (u : Uniform4 z n) : Uniform (reduction z) n := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact u v (List.mem_filter.mp hv).1

end CyclicBar
