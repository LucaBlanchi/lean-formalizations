module

public import Proofs.Presentation
public import Proofs.Compiler

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine

variable {X T V K : Type} [Field K] [AddCommGroup V] [Module K V]

structure Letters (T : Type) where
  horiz : T
  vert : T
  cutoff : T
  atPower : ℕ → T

def relabel (d : ℕ → ℕ) : Step → Step
  | .invert => .invert
  | .project n => .project (d n)

structure Marks (A : T → Module.End K V) (a h : Module.End K V) (p : ℕ)
    (L : Letters T) (d : ℕ → ℕ) : Prop where
  horiz : A L.horiz = h
  vert : A L.vert = a
  cutoff : A L.cutoff = a^(p^4)
  atPower : ∀ i, A (L.atPower i) = a^(d i)

namespace Letters

variable (L : Letters T)

def diff (t : T) (u : Expr X T) := (Expr.shift t u).sub u

def feed (s : Step) (x u : Expr X T) : Expr X T :=
  match s with
  | .invert => diff L.vert u
  | .project v => (Expr.shift (L.atPower v) x).sub (diff L.horiz u)

def rule (s : Step) (x u : Expr X T) : Expr X T :=
  match s with
  | .invert => diff L.vert ((diff L.vert (feed L .invert x u)).sub x)
  | .project v => diff L.horiz (feed L (.project v) x u)

/-- One equation per operation, and the final symbolic output. -/
def execute : (l : List Step) → Expr X T → (Fin l.length → Expr X T) →
    Set (Expr X T) × Expr X T
  | [], x, _ => (∅,x)
  | s::l, x, u =>
    let w := execute l (feed L s x (u 0)) (fun i => u i.succ)
    (insert (rule L s x (u 0)) w.1,w.2)

theorem execute_finite (l : List Step) (x : Expr X T) (u : Fin l.length → Expr X T) :
    (execute L l x u).1.Finite := by
  induction l generalizing x with
  | nil => exact Set.finite_empty
  | cons s l ih => exact (ih _ _).insert _

variable {L} {A : T → Module.End K V} {a h : Module.End K V} {p : ℕ}
  {d : ℕ → ℕ} (hm : Marks A a h p L d) (f : X → V)

include hm

theorem feed_spec (s : Step) (x u : Expr X T) :
    Expr.eval A f (feed L s x u) =
      Step.wire a h (relabel d s) (Expr.eval A f x) (Expr.eval A f u) := by
  cases s <;> simp [feed,Expr.eval,diff,Step.wire,relabel,hm.vert,hm.atPower,hm.horiz]

theorem rule_spec (s : Step) (x u : Expr X T) :
    Expr.eval A f (rule L s x u) =
      Step.check a h (relabel d s) (Expr.eval A f x) (Expr.eval A f u) := by
  cases s <;> simp [rule,diff,Expr.eval,feed_spec hm,Step.check,relabel,hm.vert,hm.horiz]

theorem execute_spec (l : List Step) (x : Expr X T) (u : Fin l.length → Expr X T) (y : V) :
    Step.run a h (l.map (relabel d)) (Expr.eval A f x)
      (fun i => Expr.eval A f (u (Fin.cast (List.length_map (relabel d)) i))) y ↔
    (∀ e ∈ (execute L l x u).1, Expr.eval A f e = 0) ∧ y = Expr.eval A f (execute L l x u).2 := by
  induction l generalizing x with
  | nil => change y = Expr.eval A f x ↔ _; simp [execute]
  | cons s l ih =>
    change Step.run a h (relabel d s :: l.map (relabel d)) _ _ _ ↔ _
    rw [Step.run]
    have r := ih (feed L s x (u 0)) (fun i => u i.succ)
    rw [feed_spec hm] at r
    simp only [execute,Set.forall_mem_insert,rule_spec hm,and_assoc]
    exact and_congr Iff.rfl r

end Letters

end PadicBetti.Covers
