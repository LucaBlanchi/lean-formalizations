module

public import Proofs.Step

@[expose] public noncomputable section

namespace PadicBetti.Affine.Step

open Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (a H : Module.End K V)

/-- The wires, equations and final output for one word. -/
def run : (l : List Step) → V → (Fin l.length → V) → V → Prop
  | [], x, _, y => y=x
  | s::l, x, u, y => check a H s x (u 0)=0 ∧
      run l (wire a H s x (u 0)) (fun i => u i.succ) y

variable (N : ℕ)

def eval : List Step → Module.End K V
  | [] => 1
  | s::l => eval l * ideal a H N s

def canon : (l : List Step) → Fin l.length → Module.End K V
  | [], i => Fin.elim0 i
  | s::l, i => Fin.cases (drive a H N s) (fun j => canon l j * ideal a H N s) i

variable {N a H} [NeZero (N : K)] (ha : a^N=1) (hh : H^N=1)

include ha hh in
theorem run_iff (l : List Step) (x : V) (u : Fin l.length → V) (y : V) :
    run a H l x u y ↔
      y=eval a H N l x ∧ ∀ i, diff a H (l.get i) (u i)=diff a H (l.get i) (canon a H N l i x) := by
  induction l generalizing x with
  | nil =>
    rw [run,eval,Module.End.one_apply]
    exact (and_iff_left (fun i => Fin.elim0 i)).symm
  | cons s l ih =>
    rw [run,ih,eval,Module.End.mul_apply]
    constructor
    · rintro ⟨h,hy,hu⟩
      rw [unique ha hh _ _ _ h] at hy hu
      refine ⟨hy,fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact (criterion ha hh s x _).mp h
      | succ i => exact hu i
    · rintro ⟨hy,hu⟩
      have h := (criterion ha hh s x (u 0)).mpr (hu 0)
      rw [unique ha hh s x _ h]
      exact ⟨h,hy,fun i => hu i.succ⟩

def sWord (v : ℕ) : List Step := [invert,project v]
def rWord (v : ℕ) : List Step := [invert,invert,project (v+1)]

def sPower (v : ℕ) : ℕ → List Step
  | 0 => []
  | n+1 => sWord v ++ sPower v n

omit [NeZero (N : K)] in
theorem eval_append (l m : List Step) : eval a H N (l++m) = eval a H N m * eval a H N l := by
  induction l with
  | nil => simp [eval]
  | cons s l ih => simp only [List.cons_append,eval,ih,mul_assoc]

omit [NeZero (N : K)] in
theorem eval_s (v : ℕ) :
    eval a H N (sWord v) = S a (cyc N H) (invOn N a) v := by
  simp [sWord,eval,ideal,S]

omit [NeZero (N : K)] in
theorem eval_r (v : ℕ) :
    eval a H N (rWord v) = R a (cyc N H) (invOn N a) v := by
  simp [rWord,eval,ideal,R,mul_assoc]

omit [NeZero (N : K)] in
theorem eval_pow (v n : ℕ) :
    eval a H N (sPower v n) = S a (cyc N H) (invOn N a) v ^ n := by
  induction n with
  | zero => simp [sPower,eval]
  | succ n ih => rw [sPower,eval_append,ih,eval_s,pow_succ]

end PadicBetti.Affine.Step
