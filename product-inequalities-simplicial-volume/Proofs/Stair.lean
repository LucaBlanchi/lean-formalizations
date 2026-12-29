module

public import Proofs.Alexander

@[expose] public section
open Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

/-- Arity p and q. A generator is a list of visited grid points. -/
abbrev Grid (p q : ℕ) := standard (Fin p × Fin q)
abbrev Path (p q n : ℕ) := Fin n → Fin p × Fin q
abbrev Box (p q n : ℕ) := C (Grid p q) n

variable {p q n : ℕ}

def dX (i : Fin (p+1)) (q n : ℕ) : Box p q n →ₗ[ℝ] Box (p+1) q n :=
  Chain.bind (fun f => basis (fun j => (i.succAbove (f j).1,(f j).2) : Path (p+1) q n))

def dY (j : Fin (q+1)) (p n : ℕ) : Box p q n →ₗ[ℝ] Box p (q+1) n :=
  Chain.bind (fun f => basis (fun i => ((f i).1,j.succAbove (f i).2) : Path p (q+1) n))

def DX (p q n : ℕ) : Box p q n →ₗ[ℝ] Box (p+1) q n :=
  ∑ i : Fin (p+1), (-1:ℝ)^i.val • dX i q n

def DY (p q n : ℕ) : Box p q n →ₗ[ℝ] Box p (q+1) n :=
  ∑ j : Fin (q+1), (-1:ℝ)^j.val • dY j p n

def pathX (f : Path p (q+1) n) : Path (p+1) (q+1) (n+1) :=
  Fin.cons (0,0) (fun j => ((f j).1.succ,(f j).2))

def pathY (f : Path (p+1) q n) : Path (p+1) (q+1) (n+1) :=
  Fin.cons (0,0) (fun j => ((f j).1,(f j).2.succ))

def X (p q n : ℕ) : Box p (q+1) n →ₗ[ℝ] Box (p+1) (q+1) (n+1) :=
  Chain.bind (fun f => basis (pathX f))

def Y (p q n : ℕ) : Box (p+1) q n →ₗ[ℝ] Box (p+1) (q+1) (n+1) :=
  Chain.bind (fun f => basis (pathY f))

/-- The signed shuffle chain. Each path begins at the origin. A vertical
first step crosses p future horizontal steps, giving the factor (-1)^p.
When a grid has an empty axis its chain is zero. -/
def stair : (p q n : ℕ) → Box p q n
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | _+1, _+1, 0 => 0
  | p+1, q+1, 1 => basis (fun _ => (0,0) : Path (p+1) (q+1) 1)
  | p+1, q+1, n+2 =>
    X p q (n+1) (stair p (q+1) (n+1)) +
      (-1:ℝ)^p • Y p q (n+1) (stair (p+1) q (n+1))

theorem DX_apply (x : Box p q n) :
    DX p q n x = ∑ i : Fin (p+1), (-1:ℝ)^i.val • dX i q n x := by
  simp [DX,LinearMap.sum_apply]

theorem DY_apply (x : Box p q n) :
    DY p q n x = ∑ i : Fin (q+1), (-1:ℝ)^i.val • dY i p n x := by
  simp [DY,LinearMap.sum_apply]

@[simp] theorem X_basis (f : Path p (q+1) n) :
    X p q n (basis f) = basis (pathX f) := bind_basis _ _

@[simp] theorem Y_basis (f : Path (p+1) q n) :
    Y p q n (basis f) = basis (pathY f) := bind_basis _ _

@[simp] theorem dX_basis (i : Fin (p+1)) (f : Path p q n) :
    dX i q n (basis f) = basis (fun j => (i.succAbove (f j).1,(f j).2) : Path (p+1) q n) :=
  bind_basis _ _

@[simp] theorem dY_basis (j : Fin (q+1)) (f : Path p q n) :
    dY j p n (basis f) = basis (fun i => ((f i).1,j.succAbove (f i).2) : Path p (q+1) n) :=
  bind_basis _ _

theorem stair_x (p : ℕ) : stair (p+1) 1 (p+1) = basis (fun i => (i,0) : Path (p+1) 1 (p+1)) := by
  induction p with
  | zero =>
    rw [stair]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  | succ p ih =>
    rw [stair,ih,stair,map_zero,smul_zero,add_zero,X_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [pathX]

theorem stair_y (q : ℕ) : stair 1 (q+1) (q+1) = basis (fun i => (0,i) : Path 1 (q+1) (q+1)) := by
  induction q with
  | zero =>
    rw [stair]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  | succ q ih =>
    rw [stair,ih,stair,map_zero,zero_add,pow_zero,one_smul,Y_basis]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [pathY]

end
end ProductVolume.Singular
