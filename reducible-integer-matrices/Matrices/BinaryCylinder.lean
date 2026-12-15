module

public import Matrices.BinaryArea
public import Matrices.IntegerMinimum
public import Mathlib.Data.ZMod.Basic

@[expose] public section


namespace Matrices
open Real
variable {n : ℕ}

private theorem residue_eq_of_width {a b : ℤ} {r : ℝ} (hd : |(a:ℝ)-b| ≤ r)
    (he : (a : ZMod (⌊r⌋₊+1)) = ↑b) : a = b := by
  by_contra hn
  have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.symm
  have hl : (↑(⌊r⌋₊+1) : ℤ) ≤ |a-b| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn)) (by
      rcases le_or_gt 0 (a-b) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg h,dvd_neg])
  have hr := (Int.cast_le (R := ℝ)).mpr hl
  rw [Int.cast_natCast,Nat.cast_add,Nat.cast_one,Int.cast_abs,Int.cast_sub] at hr
  exact (Nat.lt_floor_add_one r).not_ge (hr.trans hd)

theorem integer_box_width {I : Type*} [Fintype I] (v : I → EuclideanSpace ℝ (Fin n))
    (hi : Function.Injective v) (hv : ∀ a, v a ∈ euclideanIntegerLattice n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ a b, (∀ i, |v a i - v b i| ≤ w i ∨
      ∃ j, v a j ≠ v b j ∧ |v a j - v b j| ≤ w j)) :
    (Fintype.card I : ℝ) ≤ ∏ i, (w i + 1) := by
  choose z hz using fun a => mem_realIntegerLattice.mp
    (show euclideanCoordinates n (v a) ∈ realIntegerLattice n from hv a)
  have heq (a : I) (i : Fin n) : v a i = (z a i : ℝ) :=
    (congrFun (hz a) i).symm.trans (castRealVec_apply _ _)
  let f : I → ((i : Fin n) → ZMod (⌊w i⌋₊+1)) := fun a i => ↑(z a i)
  have hf : Function.Injective f := by
    intro a b hab
    have hh (i : Fin n) (h : |v a i - v b i| ≤ w i) : v a i = v b i := by
      rw [heq,heq] at h ⊢
      rw [residue_eq_of_width h (congrFun hab i)]
    apply hi
    ext i
    rcases he a b i with h|⟨j,hj,h⟩
    · exact hh i h
    · exact (hj (hh j h)).elim
  have hn := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_pi,ZMod.card] at hn
  have hr := (Nat.cast_le (α := ℝ)).mpr hn
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at hr
  exact hr.trans (Finset.prod_le_prod₀ (fun i _ => by positivity)
    (fun i _ => add_le_add (Nat.floor_le (hw i)) le_rfl))

theorem BinaryReduced.slice_width {u v w : EuclideanSpace ℝ (Fin n)}
    (h : BinaryReduced u v) (h' : BinaryReduced u w) (i : Fin n)
    (hi : ∀ j, |u j| ≤ |u i|) (he : ∀ j, j ≠ i → v j = w j) :
    |v i - w i| ≤ n * ‖u‖ := by
  have hp : 0 < |u i| := by
    by_contra! hz
    exact h.nz (by ext j; exact abs_nonpos_iff.mp ((hi j).trans hz))
  have hs : inner ℝ u v - inner ℝ u w = (v i-w i)*u i := by
    rw [← inner_sub_right,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      simp [he j hj]
  have hl : |v i-w i| * |u i| ≤ ‖u‖^2 := by
    rw [← abs_mul,← hs]
    linarith [abs_sub (inner ℝ u v) (inner ℝ u w),h.strip,h'.strip]
  apply (mul_le_mul_iff_left₀ hp).mp
  apply hl.trans
  rw [mul_assoc,EuclideanSpace.real_norm_sq_eq]
  have hb (j) : u j ^ 2 ≤ ‖u‖ * |u i| := by
    rw [← sq_abs,sq]
    exact mul_le_mul (by simpa using PiLp.norm_apply_le u j) (hi j) (abs_nonneg _) (norm_nonneg _)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)

theorem binary_first_card {I : Type*} [Fintype I] (u : I → EuclideanSpace ℝ (Fin n))
    (hi : Function.Injective u) (hu : ∀ a, u a ∈ euclideanIntegerLattice n)
    {R : ℝ} (hr : 1 ≤ R) (h : ∀ a, ‖u a‖ ≤ 2*R) :
    (Fintype.card I : ℝ) ≤ (5*R)^n := by
  apply (integer_box_width u hi hu (fun _ => 4*R) (fun _ => by linarith) ?_).trans
  · rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · intro a b i
    left
    have hh (t) : |u t i| ≤ 2*R := (show |u t i| ≤ ‖u t‖ by simpa using PiLp.norm_apply_le (u t) i).trans (h t)
    linarith [abs_sub (u a i) (u b i),hh a,hh b]

theorem binary_second_card [NeZero n] {I : Type*} [Fintype I] (u : EuclideanSpace ℝ (Fin n))
    (v : I → EuclideanSpace ℝ (Fin n)) (hi : Function.Injective v)
    (hv : ∀ a, v a ∈ euclideanIntegerLattice n)
    {R X : ℝ} (hr : 1 ≤ R) (hX : 0 ≤ X) (hu : R ≤ ‖u‖) (hu' : ‖u‖ ≤ 2*R)
    (h : ∀ a, BinaryReduced u (v a)) (hx : ∀ a, binaryArea u (v a) ≤ X) :
    (Fintype.card I : ℝ) ≤ ((2*n+1 : ℝ)*R) * (6*X/R)^(n-1) := by
  have hp := zero_lt_one.trans_le hr
  rcases isEmpty_or_nonempty I with he|ha
  · simp only [Fintype.card_eq_zero,Nat.cast_zero]; positivity
  obtain ⟨a₀⟩ := ha
  have hs := ((h a₀).norm_bounds hp hu (hx a₀)).1
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|) Finset.univ_nonempty
  let w := fun j => if j = i then n * (2*R) else 4*X/R
  have hw (j) : 0 ≤ w j := by unfold w; split <;> positivity
  apply (integer_box_width v hi hv w hw ?_).trans
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, (w j + 1)) = (4*X/R + 1)^(n-1) := by
      have hec : (Finset.univ.erase i).card = n-1 := by simp
      rw [← hec,← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro j hj
      simp [w,(Finset.mem_erase.mp hj).1]
    rw [he,show w i = n * (2*R) from ite_eq_left rfl]
    refine mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    rw [div_add_one hp.ne',div_le_div_iff_of_pos_right hp]
    linarith [mul_le_mul_of_nonneg_left hr hp.le]
  · intro a b j
    have hd (k) (hk : k ≠ i) : |v a k - v b k| ≤ w k := by
      have hh (t) : |v t k| ≤ 2*X/R := (show |v t k| ≤ ‖v t‖ by simpa using PiLp.norm_apply_le (v t) k).trans ((h t).norm_bounds hp hu (hx t)).2
      rw [show w k = 4*X/R from ite_eq_right hk]
      exact (abs_sub _ _).trans ((add_le_add (hh a) (hh b)).trans_eq (by ring))
    by_cases hji : j = i
    · subst j
      by_cases he : ∀ k, k ≠ i → v a k = v b k
      · left
        rw [show w i = n * (2*R) from ite_eq_left rfl]
        exact ((h a).slice_width (h b) i (fun k => hmax k (Finset.mem_univ _)) he).trans
          (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _))
      · push Not at he
        obtain ⟨k,hk,hne⟩ := he
        exact .inr ⟨k,hne,hd k hk⟩
    · exact .inl (hd j hji)

end Matrices
