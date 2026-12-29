module

public import Proofs.LiftSwitch

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Join

abbrev Letter (n : ℕ) := Fin n → Bool
abbrev Vert (n : ℕ) := Fin (2*n+1)
def pre (j : Fin n) : Vert n := ⟨2*j.val, by omega⟩
def left (j : Fin n) : Vert n := ⟨2*j.val+1, by omega⟩
def right (j : Fin n) : Vert n := ⟨2*j.val+2, by omega⟩
def flip (j : Fin n) (a : Letter n) : Letter n :=
  fun i => if i = j then !(a i) else a i
def toggle (x : Bool) : ℂ := if x then -1 else 1

theorem toggle_ne (b : Bool) : toggle b ≠ 0 := by cases b <;> simp [toggle]
theorem toggle_not (b : Bool) : toggle (!b) = -toggle b := by cases b <;> simp [toggle]
@[simp] theorem flip_flip (j : Fin n) (a : Letter n) : flip j (flip j a) = a := by
  funext k
  by_cases h : k = j <;> simp [flip,h]

/-- The two squared complex arcs lie on opposite sides of the real axis.
Keeping their radial lengths homogeneous allows direct evaluation at faces. -/
def arc (x y : ℝ) : ℂ := ((x:ℂ) + y * Complex.I)^2

theorem arc_zero (x y : ℝ) (h : arc x y = 0) : x = 0 ∧ y = 0 := by
  have he : (x:ℂ) + y * Complex.I = 0 := sq_eq_zero_iff.mp h
  exact ⟨by simpa using congrArg Complex.re he, by simpa using congrArg Complex.im he⟩

theorem arc_swap (x y : ℝ) (h : x = 0 ∨ y = 0) : arc y x = -arc x y := by
  rcases h with rfl | rfl <;> simp [arc, mul_pow]

def joinVec (a : Letter n) (t : Body (2*n)) : Vec n :=
  WithLp.toLp 2 (Fin.cases ((t.weights 0 : ℂ)^2)
    (fun j => toggle (a j) * arc (t.weights (left j)) (t.weights (right j))))

@[simp] theorem first (a : Letter n) (t : Body (2*n)) :
    joinVec a t 0 = (t.weights 0 : ℂ)^2 := rfl
@[simp] theorem later (a : Letter n) (t : Body (2*n)) (j : Fin n) :
    joinVec a t j.succ = toggle (a j) * arc (t.weights (left j)) (t.weights (right j)) := by
  simp [joinVec]

theorem join_ne (a : Letter n) (t : Body (2*n)) : joinVec a t ≠ 0 := by
  intro hz
  have h (i : Fin (n+1)) : joinVec a t i = 0 := by rw [hz]; rfl
  have h0 := h 0
  simp only [first, sq_eq_zero_iff, Complex.ofReal_eq_zero] at h0
  have hh (j : Fin n) : t.weights (left j) = 0 ∧ t.weights (right j) = 0 := by
    have hj := h j.succ
    rw [later] at hj
    exact arc_zero _ _ ((mul_eq_zero.mp hj).resolve_left (toggle_ne _))
  have he : t.weights = 0 := by
    ext i
    by_cases hi : i.val = 0
    · rw [show i = 0 from Fin.ext hi]
      exact h0
    let j : Fin n := ⟨(i.val-1)/2, by omega⟩
    have he : i = left j ∨ i = right j := by
      simp only [Fin.ext_iff, left,right,j]
      omega
    rcases he with he | he
    · rw [he]; exact (hh j).1
    · rw [he]; exact (hh j).2
  have ht := t.total
  simp [he] at ht

theorem join_cont (a : Letter n) : Continuous (joinVec a) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℂ)).comp (f := fun t => (joinVec a t).ofLp) ?_
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => change Continuous (fun t => joinVec a t 0); simp only [first]; fun_prop
  | succ j => change Continuous (fun t => joinVec a t j.succ); simp only [later,arc]; fun_prop

def top (a : Letter n) : Lift n (2*n) := ⟨joinVec a, join_cont a, join_ne a⟩

theorem omitted (f : Fin (k+1) → Fin (m+1)) (i : Fin (m+1)) (h : ∀ l, f l ≠ i)
    (t : Body k) : (StdSimplex.map f t).weights i = 0 := by
  rw [StdSimplex.weights_map]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x,hx⟩; exact h x hx)

end Join

end
end CapVolume.Projective
