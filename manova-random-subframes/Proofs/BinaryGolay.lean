module

public import Proofs.BinaryWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Binary
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n d r k : ℕ}

def Sign (z : ℤ) := z=1 ∨ z= -1

def DisjointSigns (x y : ℤ) := (Sign x ∧ y=0) ∨ (x=0 ∧ Sign y)

def Golay (n : ℕ) :=
  ∃ a b : Word, (∀ j, j<n → DisjointSigns (a j) (b j)) ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Mat I), T*Tᴴ=1 →
    wave T n a * (wave T n a)ᴴ + wave T n b * (wave T n b)ᴴ = (n:ℂ) • (1:Mat I)

def compute (a b : Word) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => compute a b d n + dot a b n (n+d)

theorem corr_eq (a b : Word) (n d : ℕ) : corr n a b d = compute a b d (n-d) := by
  unfold corr
  generalize n-d=k
  induction k with
  | zero => simp [compute]
  | succ k ih => rw [sum_range_succ,compute,ih]

theorem check (n : ℕ) (a b : Word)
    (h : ∀ i : Fin n,
      ((a i=1 ∨ a i= -1) ∧ b i=0 ∨ a i=0 ∧ (b i=1 ∨ b i= -1)) ∧
      (0 < i.val → compute a b i (n-i.val)=0)) : Golay n := by
  have he (j) (hj : j<n) : DisjointSigns (a j) (b j) := (h ⟨j,hj⟩).1
  refine ⟨a,b,he,fun I _ _ T ht => wave_orth T ht a b n ?_ ?_⟩
  · intro j hj hpos
    rw [corr_eq]
    exact (h ⟨j,mem_range.mp hj⟩).2 hpos
  intro j hj
  rcases he j (mem_range.mp hj) with ⟨h1|h1,h2⟩|⟨h1,h2|h2⟩ <;> norm_num [dot,h1,h2]

def seq (s : List ℤ) (i : ℕ) := s[i]?.getD 0

theorem single : Golay 1 := check 1 (fun _ => 1) (fun _ => 0) (by decide +kernel)

theorem ten : Golay 10 := check 10
  (seq [1,1,-1,1,0,1,0,0,0,0])
  (seq [0,0,0,0,-1,0,-1,-1,1,1]) (by decide +kernel)

theorem twenty_six : Golay 26 := check 26
  (seq [1,1,1,1,-1,1,1,-1,-1,1,-1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0])
  (seq [0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,-1,1,-1,1,1,1,-1,-1,1,1,1])
  (by decide +kernel)

end Binary

end ManovaMoments
