module

public import Proofs.Cap

@[expose] public section
namespace CyclicBar
variable {G : Type*}

def join (a h : G) (w : Word G) := a::h::w

/-- Lists with k+1 variable letters separated by h, parity s, followed
by a fixed suffix. -/
def tape (u : Bool → G) (h : G) (z : Word G) : ℕ → Bool → Chain G
  | 0, s => [u s :: z]
  | k+1,s =>
      (tape u h z k s).map (join (u false) h) ++
      (tape u h z k (!s)).map (join (u true) h)

def allTape (u : Bool → G) (h : G) (z : Word G) (k : ℕ) :=
  tape u h z k false ++ tape u h z k true

variable (u : Bool → G) (h : G) (z : Word G) (k : ℕ)

theorem tape_length (s : Bool) : (tape u h z k s).length = 2^k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [tape,ih,pow_succ]; omega

theorem all_length : (allTape u h z k).length = 2^(k+1) := by
  simp [allTape,tape_length,pow_succ]; omega

theorem tape_uniform (s : Bool) : Uniform (tape u h z k s) (2*k+1+z.length) := by
  induction k generalizing s with
  | zero => simp [Uniform,tape]; omega
  | succ k ih =>
    intro w hw
    rw [tape,List.mem_append] at hw
    rcases hw with e|e <;> obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
    · simp [join,ih s v hv]; omega
    · simp [join,ih (!s) v hv]; omega

theorem all_uniform : Uniform (allTape u h z k) (2*k+1+z.length) := by
  intro w hw
  rcases List.mem_append.mp hw with e|e
  · exact tape_uniform _ _ _ _ false w e
  · exact tape_uniform _ _ _ _ true w e

theorem tip (s : Bool) (f : Word G → F) : eval (tape u h z k s) (fun w => f w.tail) =
    match k with
    | 0 => f z
    | j+1 => eval (allTape u h z j) (fun w => f (h::w)) := by
  cases k with
  | zero => simp [tape]
  | succ k =>
    cases s <;> simp [tape,allTape,join,add_comm]

theorem tape_congr (s : Bool) (f g : Word G → F)
    (e : ∀ a w, f (a::w) = g (a::w)) :
    eval (tape u h z k s) f = eval (tape u h z k s) g := by
  refine eval_congr ?_
  intro w hw
  have v := tape_uniform u h z k s w hw
  rcases w with _|⟨a,w⟩
  · simp at v; omega
  exact e _ _

theorem tip_all (f : Word G → F) :
    eval (allTape u h z k) (fun w => f w.tail) = 0 := by
  rw [allTape,eval_append,tip,tip,CharTwo.add_self_eq_zero]

theorem eval_all (f : Word G → F) :
    eval (allTape u h z (k+1)) f =
    eval (allTape u h z k) (fun w => f (join (u false) h w)) +
    eval (allTape u h z k) (fun w => f (join (u true) h w)) := by
  simp only [allTape,tape,eval_append,eval_map,Bool.not_false,Bool.not_true]
  grind

end CyclicBar
