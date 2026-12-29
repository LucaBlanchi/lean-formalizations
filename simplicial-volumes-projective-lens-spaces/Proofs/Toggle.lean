module

public import Proofs.Tape

@[expose] public section
namespace CyclicBar
variable {G : Type*} [AddCommGroup G]

def toggle (h : G) : Word G → Word G
  | [] => []
  | a::w => (h+a)::w

variable {u : Bool → G} {h : G} (t : ∀ s, h + u s = u (!s))
include t

theorem flip_first (z : Word G) (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h z k s) (fun w => f (toggle h w)) = eval (tape u h z k (!s)) f := by
  cases k with
  | zero => simp [tape,toggle,t]
  | succ k =>
    simp [tape,toggle,join,t,add_comm]

theorem rest_prefix (z : Word G) (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h z k s) (fun w => rest f (h::w)) =
    eval (tape u h z k (!s)) f + eval (tape u h z k s) (rest (fun v => f (h::v))) := by
  rw [← flip_first t,← eval_add]
  exact tape_congr u h z k s _ _ (fun a w => by rw [rest,toggle])

theorem rest_join (z : Word G) (k : ℕ) (s b : Bool) (f : Word G → F) :
    eval (tape u h z k s) (fun w => rest f (join (u b) h w)) =
      eval (tape u h z k s) (fun w => f (u (!b)::w)) +
      (eval (tape u h z k (!s)) (fun w => f (u b::w)) +
      eval (tape u h z k s) (rest (fun v => f (join (u b) h v)))) := by
  unfold join
  rw [← rest_prefix t _ _ _ (fun w => f (u b::w)),← eval_add]
  exact eval_congr fun w _ => by rw [rest,add_comm (u b),t]

/-- All merges at an interior half-turn cancel by flipping the two adjacent bits. -/
theorem rest_step (z : Word G) (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h z (k+1) s) (rest f) =
      eval (tape u h z k s) (rest (fun v => f (join (u false) h v))) +
      eval (tape u h z k (!s)) (rest (fun v => f (join (u true) h v))) := by
  rw [tape,eval_append,eval_map,eval_map,rest_join t,rest_join t]
  simp only [Bool.not_false,Bool.not_true,Bool.not_not]
  grind

/-- Deleting the final variable leaves all bit assignments. -/
theorem rest_short (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h [] (k+1) s) (rest f) = eval (allTape u h [h] k) f := by
  induction k generalizing s f with
  | zero => rw [rest_step t]; simp [tape,allTape,rest,join]
  | succ k ih => rw [rest_step t,ih,ih,eval_all]

/-- At the final half-turn, deletion and merging give both parities. -/
theorem rest_long (k : ℕ) (s : Bool) (f : Word G → F) :
    eval (tape u h [h] k s) (rest f) = eval (allTape u h [] k) f := by
  induction k generalizing s f with
  | zero =>
    cases s <;> simp [allTape,tape,rest,add_comm (u _) h,t,add_comm]
  | succ k ih => rw [rest_step t,ih,ih,eval_all]

end CyclicBar
