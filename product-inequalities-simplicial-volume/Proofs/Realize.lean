module

public import Proofs.Sample

@[expose] public section
open Equiv Finset
namespace ProductVolume.Singular
noncomputable section
open Chain

variable {K L : Family} {k p q n : ℕ}

theorem shiftRows (u : Path (p+1) q n) (hu : ∀ a, (u a).1 ≠ 0) :
    ∃ w : Path p q n, reindexRows Fin.succ w = u := by
  choose v hv using fun a => Fin.exists_succAbove_eq (hu a)
  refine ⟨fun i => (v i,(u i).2),?_⟩
  funext i
  have E := hv i
  rw [Fin.succAbove_zero] at E
  exact Prod.ext E rfl

theorem swapRows (i j : Fin p) (u : Path p q n) :
    reindexRows (swap i.succ j.succ) (reindexRows Fin.succ u) =
    reindexRows Fin.succ (reindexRows (swap i j) u) := by
  funext a
  refine Prod.ext ?_ rfl
  change swap i.succ j.succ (u a).1.succ = (swap i j (u a).1).succ
  by_cases e : (u a).1 = i
  · rw [e,swap_apply_left,swap_apply_left]
  by_cases e' : (u a).1 = j
  · rw [e',swap_apply_right,swap_apply_right]
  rw [swap_apply_of_ne_of_ne (by simpa using e) (by simpa using e'),
    swap_apply_of_ne_of_ne e e']

theorem sample_table (h : Co (product K L) n) (hc : Closed h) (hb : BoundedBy h 1)
    (x : C K (p+2)) (z : C K (p+3))
    (hz : rest K (0 : Fin (p+3)).succAbove z = alt K (p+2) x)
    (hs : rest K (swap 0 1) z = -z) (hn : ‖z‖ ≤ ‖x‖)
    (y : C L (q+2)) (hy : bd L (q+1) y = 0) :
    Table (sample (alternating h) z (alt L (q+2) y)) (‖x‖ * ‖y‖) where
  bound u := (sample_bound _ (alt_bound _ hb) _ _ _).trans
    (mul_le_mul hn (norm_alt_le y) (norm_nonneg _) (norm_nonneg _))
  skew u := by rw [sample_rows,hs]; simp [sample]
  perm i j hij hi hj _ _ u hu := by
    obtain ⟨w,rfl⟩ := shiftRows u hu
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hj
    have ne : a ≠ b := by intro e; exact hij (congrArg _ e)
    rw [Fin.succAbove_zero] at hz
    rw [Fin.succAbove_zero,swapRows,sample_rows,sample_rows,hz,sample_rows,rest_alt_swap x a b ne]
    rw [hz]; simp [sample]
  col i j ne u := by rw [sample_cols,rest_alt_swap y i j ne]; simp [sample]
  absent i u hu := sample_omit _ _ _ _ (rest_alt_missing y hy _ i hu)
  alt i j ne u := sample_swap _ _ _ i j ne u
  closed u := sample_closed _ (alt_closed _ hc) _ _ u

theorem half_sample (h : Co (product K L) n)
    (x : C K (p+2)) (z : C K (p+3))
    (hz : rest K (0 : Fin (p+3)).succAbove z = alt K (p+2) x) (y : C L q)
    (u : Box (p+2) q n) :
    readHalf (sample h z y) u = -h (fromGrid K L u (alt K (p+2) x) y) := by
  have E : readHalf (sample h z y) = -lin (sample h (alt K (p+2) x) y) := by
    refine lin_ext ?_
    intro v
    rw [half_basis,sample_rows,anchor,←rest_comp,LinearMap.neg_apply,lin_basis]
    rw [Fin.succAbove_zero] at hz
    rw [hz,rest_alt_swap _ _ _ (by simp)]
    simp [sample]
  rw [E,LinearMap.neg_apply,sample_lin]

/-- Every table estimate transports to the corresponding estimate on
alternated singular cycles. -/
theorem apply_table {X : Type*} [TopologicalSpace X]
    (h : Co (product (singular X) L) n) (hc : Closed h) (hb : BoundedBy h 1)
    (x : C (singular X) (p+2)) (hx : bd (singular X) (p+1) x = 0)
    (y : C L (q+2)) (hy : bd L (q+1) y = 0)
    {D : ℝ} (ht : ∀ g : Path (p+3) (q+2) n → ℝ,
      Table g (‖x‖ * ‖y‖) → |readHalf g (stair (p+2) (q+2) n)| ≤ D) :
    |alternating h (fromGrid (singular X) L (stair (p+2) (q+2) n)
      (alt (singular X) (p+2) x) (alt L (q+2) y))| ≤ D := by
  obtain ⟨z,hz,hs,hn⟩ := skew_lift _ (rest_alt_face x hx 0)
  have he := ht _ (sample_table h hc hb x z hz hs (hn.le.trans (norm_alt_le x)) y hy)
  rwa [half_sample _ x _ hz,abs_neg] at he

end
end ProductVolume.Singular
