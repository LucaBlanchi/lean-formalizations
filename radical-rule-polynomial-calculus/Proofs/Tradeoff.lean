module
public import Proofs.ReplaySize

@[expose] public section
noncomputable section
namespace RadicalPC.Size
open MvPolynomial Finset
variable {σ K : Type} [Field K] {F : Set (MvPolynomial σ K)}
variable {P Q : MvPolynomial σ K} {L : List (MvPolynomial σ K)} {n D : ℕ}

theorem pc_lower [CharZero K] {m k : ℕ} (hk : 2 ≤ k) (hm : 2*k ≤ m+1)
    {A : List (MvPolynomial (Var m false) K)}
    (hl : Valid (inputs K m false) false A) (one : 1 ∈ A) :
    2^k ≤ cost A := by
  have hh : (4 : ℕ)^k ≤ cost A * 2^k := size_lower hk hm hl one
  rw [show (4:ℕ) = 2*2 by decide,mul_pow] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos (by decide) _)

theorem input_degree {m : ℕ} (f : MvPolynomial (Var m false) K)
    (hf : f ∈ inputs K m false) : f.totalDegree ≤ 2 := by
  have hd (i : Fin m) : (pairSum K false i).totalDegree ≤ 1 := by
    unfold pairSum
    apply totalDegree_finsetSum_le
    intro j _
    apply totalDegree_finsetSum_le
    intro b _
    simp
  rcases hf with ⟨i,rfl⟩|⟨i,hi,rfl⟩|⟨i,rfl⟩|rfl
  · exact bool_degree _ 2 (by decide)
  · have he := i.2.2.property; simp [hi] at he
  · rw [deg_square]; exact Nat.mul_le_mul_left 2 (hd i)
  apply (totalDegree_sub ..).trans
  exact max_le ((totalDegree_finsetSum_le fun i _ => hd i).trans (by decide)) (by simp)

theorem size_steps [CharZero K] {m : ℕ} (hm : 3 ≤ m)
    {A : List (MvPolynomial (Var m false) K)}
    (h : Trace (inputs K m false) A n) (one : 1 ∈ A) :
    2^((m+1)/2) ≤ cost A * (4 + cost A * (2 + cost A + cost A))^n := by
  obtain ⟨T,ht,he,hc⟩ := pc_cost h one (trace_degree h input_degree)
  exact (pc_lower (by omega) (by omega) ht he).trans hc

end RadicalPC.Size
