module

public import Proofs.Toggle

@[expose] public section
namespace CyclicBar
variable {G : Type*} [AddCommGroup G]

def lens (u : Bool → G) (h : G) (k : ℕ) :=
  tape u h [] (k+1) false ++ (tape u h [h] k false).map (List.cons h)

def projEven (u : Bool → G) (h : G) (k : ℕ) := allTape u h [h] k

def projOdd (u : Bool → G) (h : G) (k : ℕ) := (allTape u h [h] k).map (List.cons h)

variable {u : Bool → G} {h : G} (t : ∀ s, h + u s = u (!s))

theorem delta_tape (z : Word G) (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h z k s) (delta f) = eval (tape u h z k s) (fun w => f w.tail) +
      eval (tape u h z k s) (rest f) := by
  rw [← eval_add]; exact tape_congr u h z k s _ _ (by intros; rfl)

omit [AddCommGroup G] in
theorem lens_uniform (k : ℕ) : Uniform (lens u h k) (2*(k+1)+1) := by
  intro w hw
  rcases List.mem_append.mp hw with e|e
  · exact tape_uniform _ _ _ _ false w e
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
    rw [List.length_cons,tape_uniform _ _ _ _ false _ hv]
    simp; omega

omit [AddCommGroup G] in
theorem lens_length (k : ℕ) : (lens u h k).length = 3*2^k := by
  simp [lens,tape_length,pow_succ]; omega

omit [AddCommGroup G] in
theorem projEven_uniform (k : ℕ) : Uniform (projEven u h k) (2*(k+1)) := by
  rw [show 2*(k+1) = 2*k+1+[h].length by simp; omega]
  exact all_uniform _ _ _ _

omit [AddCommGroup G] in
theorem projOdd_uniform (k : ℕ) : Uniform (projOdd u h k) (2*(k+1)+1) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  rw [List.length_cons,projEven_uniform _ _ hv]

include t
theorem delta_head (z : Word G) (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h z k s) (fun w => delta f (h::w)) =
    eval (tape u h z k s) f + (eval (tape u h z k (!s)) f +
      eval (tape u h z k s) (rest (fun v => f (h::v)))) := by
  rw [← rest_prefix t,← eval_add]
  rfl

theorem lens_cycle (k : ℕ) : Cycle (lens u h k) := by
  intro f
  rw [lens,eval_append,delta_tape,tip,rest_short t,eval_map,delta_head t,rest_long t]
  simp only [allTape,eval_append,Bool.not_false]
  grind

theorem projEven_cycle (k : ℕ) : Cycle (projEven u h k) := by
  intro f
  rw [projEven,allTape,eval_append,delta_tape,delta_tape,tip,tip,rest_long t,rest_long t]
  grind

theorem projOdd_cycle (k : ℕ) : Cycle (projOdd u h k) := by
  intro f
  rw [projOdd,eval_map,allTape,eval_append,delta_head t,delta_head t,rest_long t,rest_long t]
  simp only [Bool.not_true,Bool.not_false]
  grind

end CyclicBar
