module

public import Proofs.Compare

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F X : Type*} [DecidableEq F]

/-- Number of even-indexed facets. -/
def slots (n : ℕ) := n/2 + 1

/-- In even dimension the last positive face has no negative partner. -/
def pairs (n : ℕ) := if n%2 = 0 then n/2 else 0

def threshold (n s : ℕ) : ℤ :=
  if n%2 = 0 then (slots n:ℤ)^s - (n/2:ℕ)^s else (slots n:ℤ)^s

/-- Only indices 0 through n are used. -/
def alternating (n : ℕ) (f : X → ℕ → F) : Matrix X F ℤ :=
  Matrix.of (fun x y => ∑ i ∈ Finset.range (n+1), (-1:ℤ)^i * dot (some (f x i)) y)

theorem signs (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (2*k), (-1:ℤ)^i * g i =
      ∑ i ∈ Finset.range k, (g (2*i) - g (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, Finset.sum_range_succ,Finset.sum_range_succ,ih,
        Finset.sum_range_succ,pow_succ,pow_mul]
    norm_num
    ring

theorem alternating_bound (n : ℕ) (f : X → ℕ → F) :
    Boundary (slots n) (pairs n) (alternating n f) := by
  let a : X → Fin (slots n) → F := fun x j => f x (2*j.val)
  let b : X → Fin (slots n) → Option F :=
    fun x j => if 2*j.val < n then some (f x (2*j.val+1)) else none
  refine ⟨a,b,?_,?_⟩
  · intro i j
    simp [pairs,b]
    split <;> omega
  intro x y
  let g (i : ℕ) := dot (some (f x i)) y
  change (∑ i ∈ Finset.range (n+1), (-1:ℤ)^i * g i) = _
  erw [Fin.sum_univ_castSucc (n:=n/2)]
  have e : (∑ j : Fin (n/2), (dot (some (a x j.castSucc)) y - dot (b x j.castSucc) y)) =
      ∑ j ∈ Finset.range (n/2), (g (2*j) - g (2*j+1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => g (2*j) - g (2*j+1))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : 2*j.val < n := by omega
    simp [g,a,b,h]
  rw [e]
  by_cases hn : n%2 = 0
  · conv => lhs; arg 1; arg 1; rw [show n+1=2*(n/2)+1 by omega]
    rw [Finset.sum_range_succ, signs, pow_mul]
    simp [dot,a,b,g,slots,show 2*(n/2)=n by omega]
  · have j := signs g (n/2+1)
    rw [show 2*(n/2+1)=n+1 by omega,Finset.sum_range_succ (n:=n/2)] at j
    rw [j]
    simp [a,b,g,slots,show 2*(n/2)<n by omega]

theorem threshold_le (n s : ℕ) : D (slots n) (pairs n) s ≤ threshold n s := by
  unfold D pairs threshold
  split
  · simp
  · exact sub_le_self _ (by positivity)

end BoundaryMinors
