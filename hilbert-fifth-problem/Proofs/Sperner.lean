module
public import Proofs.Stokes
@[expose] public section
noncomputable section
namespace Gleason.Grid
open Finset Classical
variable {N k n i : ℕ} {S : A} {x : V}

theorem fixed {y z : V} (a : Base N n S x y) (b : Cell S y z) (m : i ∉ S) : z i = x i := by
  specialize a i; specialize b i
  simp [m] at a b
  exact b.trans a

theorem sperner (c : V → ℕ) (D : ℕ) (bound : ∀ y, c y ≤ D)
    (low : ∀ y i, i < D → y i = 0 → c y ≤ i)
    (high : ∀ y i, i < D → y i = N → c y ≠ i) (h : k ≤ D) :
    total N (range k) (paint c k (range k)) k 0 = 1 := by
  induction k with
  | zero =>
    have t : c 0 ≤ 0 := if a : 0 < D then low 0 0 a rfl else le_trans (bound 0) (by omega)
    simp [total,paint,Nat.eq_zero_of_le_zero t]
  | succ k ih =>
    let S := range (k+1)
    have b : total N S (paint c (k+1) S) (k+1) 0 = total N S (B (paint c k) S) (k+1) 0 := by
      apply agree
      intro y hy
      rw [paint]
      apply ite_eq_left
      intro z hz
      by_cases a : k+1 < D
      · exact low z _ a (fixed hy hz (by simp [S]))
      exact le_trans (bound z) (by omega)
    rw [b,stokes N _ (Subset.refl S)]
    have r (i : ℕ) (hi : i ∈ S) :
        total N (S.erase i) (paint c k (S.erase i)) (k+1) (0+shift i N) = 0 := by
      apply blast
      intro y hy
      by_contra e
      obtain ⟨z,hz,t⟩ := bright e i (Nat.le_of_lt_succ (mem_range.mp hi))
      exact high z i (lt_of_lt_of_le (mem_range.mp hi) h)
        ((fixed hy hz (notMem_erase i S)).trans (by simp [shift])) t
    rw [sum_eq_single_of_mem k (show k ∈ S by simp [S])]
    · rw [r k (by simp [S]),add_zero]
      have m : S.erase k = range k := by simp [S,range_add_one]
      rw [m,upto _ (Subset.refl _) (by omega : k ≤ k+1)]
      exact ih (by omega)
    intro i hi e
    rw [r i hi,add_zero]
    apply blast
    intro y hy
    by_contra w
    obtain ⟨z,hz,t⟩ := bright w k le_rfl
    have a := mem_range.mp hi
    have := low z i (by omega) (fixed hy hz (notMem_erase i S))
    omega

theorem rainbow (c : V → ℕ) (D : ℕ) (bound : ∀ y, c y ≤ D)
    (low : ∀ y i, i < D → y i = 0 → c y ≤ i)
    (high : ∀ y i, i < D → y i = N → c y ≠ i) :
    ∃ x : V, ∀ i ≤ D, ∃ y, Cell (range D) x y ∧ c y = i := by
  by_contra p
  have q := sperner c D bound low high le_rfl
  rw [blast _ (fun x _ => by by_contra h; exact p ⟨x,bright h⟩)] at q
  exact zero_ne_one q
end Gleason.Grid
