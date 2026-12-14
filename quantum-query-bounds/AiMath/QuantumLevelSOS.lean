module

public import AiMath.QuantumSOSBipolar
public import AiMath.QuantumMatrixProjection

@[expose] public section

namespace AiMath.Quantum
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Dual diagonal correction. Weight the columns at negative dual coordinates twice. -/
theorem level_sos_of_columns (P : Matrix ι ι ℝ) (hPt : P.transpose=P) (hP : P*P=P)
    (A : Finset ι) (v : ι → ι → ℝ)
    (hv : ∀ i, v i ∈ LinearMap.range P.mulVecLin)
    (hs : ∀ i, ∑ j, (v j i)^2 = v i i)
    (hd : ∀ i ∈ A, 3/4 ≤ v i i)
    (hz : ∀ i ∉ A, v i i = 0) :
    isSOS (LinearMap.range P.mulVecLin) (fun i => if i ∈ A then 1 else 0) := by
  apply (isSOS_range_iff_dualInequalities P hPt hP _).mpr
  intro l hl
  have ht := (dual_sos_iff_squares (LinearMap.range P.mulVecLin) l).mp hl
  let w := fun i => if l i < 0 then (2:ℝ) else 1
  have hw (i) : 0 ≤ w i ∧ w i ≤ 2 := by unfold w; split <;> norm_num
  have hb (i) : l i * (∑ j, w j * (v j i)^2) ≤ l i * (if i ∈ A then 1 else 0) := by
    have hu : ∑ j, w j * (v j i)^2 ≤ 2 * v i i - (2-w i)*(v i i)^2 := by
      have hh := Finset.single_le_sum (s:=Finset.univ)
        (f:=fun j => (2-w j)*(v j i)^2)
        (fun j _ => mul_nonneg (sub_nonneg.mpr (hw j).2) (sq_nonneg _)) (Finset.mem_univ i)
      simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hs] at hh
      linarith
    have hlw := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => w j*(v j i)^2)
      (fun j _ => mul_nonneg (hw j).1 (sq_nonneg _)) (Finset.mem_univ i)
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi]
      by_cases h : l i < 0
      · apply mul_le_mul_of_nonpos_left _ h.le
        simp only [w,h,ite_true] at hlw
        nlinarith [hd i hi]
      · apply mul_le_mul_of_nonneg_left _ (le_of_not_gt h)
        have hwi : w i = 1 := ite_eq_right h
        rw [hwi] at hu
        nlinarith [sq_nonneg (1-v i i)]
    · rw [ite_eq_right hi]
      have he : ∑ j, w j*(v j i)^2 = 0 := by
        rw [hz i hi] at hu hlw
        linarith
      rw [he]
  have hh : 0 ≤ ∑ j, w j * ∑ i, l i*(v j i)^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).1 (ht _ (hv j))
  simp_rw [Finset.mul_sum] at hh
  rw [Finset.sum_comm] at hh
  apply hh.trans
  apply Finset.sum_le_sum
  intro i _
  apply le_trans _ (hb i)
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

/-- Invert the restriction on the missing subspace, extending by the
identity on its orthogonal complement. -/
theorem level_solve (R D : Matrix ι ι ℝ) (ht : R.transpose=R) (hr : R*R=R)
    (hgap : ∀ y, R *ᵥ y = y → y ⬝ᵥ y ≤ 4 * (y ⬝ᵥ (D *ᵥ y)))
    (b : ι → ℝ) : ∃ y, R *ᵥ y = y ∧ R *ᵥ (D *ᵥ y) = R *ᵥ b := by
  let M := R*D+(1-R)
  have he (y : ι → ℝ) (h : M *ᵥ y = R *ᵥ b) :
      R *ᵥ y = y ∧ R *ᵥ (D *ᵥ y) = R *ᵥ b := by
    simp only [M,add_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec] at h
    have hh := congrArg (fun z => R *ᵥ z) h
    simp only [mulVec_add,mulVec_sub,show ∀ z, R *ᵥ (R *ᵥ z) = R *ᵥ z from fun z => by rw [mulVec_mulVec,hr],sub_self,add_zero] at hh
    
    rw [hh] at h
    exact ⟨(sub_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))).symm,hh⟩
  have hi : Function.Injective M.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    change M *ᵥ y = 0 at hy
    have ha := congrArg (fun z => R *ᵥ z) hy
    simp only [M,add_mulVec,sub_mulVec,one_mulVec,mulVec_add,mulVec_sub,
      ← mulVec_mulVec,show ∀ z, R *ᵥ (R *ᵥ z) = R *ᵥ z from fun z => by rw [mulVec_mulVec,hr],sub_self,add_zero,mulVec_zero] at ha
    have hmy := hy
    simp only [M,add_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec,ha,zero_add] at hmy
    have hry := (sub_eq_zero.mp hmy).symm
    have hs := hgap y hry
    have hz := Matrix.dotProduct_transpose_mulVec R y (D *ᵥ y)
    rw [ht,ha,dotProduct_zero,hry,dotProduct_comm] at hz
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (by linarith) (by simp [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi (R *ᵥ b)
  exact ⟨y,he y hy⟩


/-- A lower frame bound of 1/4 on the level set suffices when every
missing leverage score is at most 1/16. No randomness is required here. -/
theorem level_sos_of_frame_bound (R : Matrix ι ι ℝ) (ht : R.transpose=R) (hr : R*R=R)
    (hdiag : ∀ i, R i i ≤ 1/16) (A : Finset ι)
    (hgap : ∀ y, R *ᵥ y = y → y ⬝ᵥ y ≤ 4 * (y ⬝ᵥ
      (diagonal (fun i => if i ∈ A then (1:ℝ) else 0) *ᵥ y))) :
    isSOS (LinearMap.range (1-R).mulVecLin) (fun i => if i ∈ A then 1 else 0) := by
  let D : Matrix ι ι ℝ := diagonal (fun i => if i ∈ A then 1 else 0)
  have hd : D.transpose = D := by simp [D]
  have hid : D*D = D := by
    ext i j
    by_cases h : i=j <;> simp [D,h]
  let e : ι → ι → ℝ := fun i => Pi.single i 1
  choose y hy hy' using fun i => level_solve R D ht hr hgap (D *ᵥ e i)
  let v := fun i => D *ᵥ e i - D *ᵥ y i
  have hv (i) : R *ᵥ v i = 0 := by unfold v; rw [mulVec_sub,hy',sub_self]
  have hdv (i) : D *ᵥ v i = v i := by simp only [v,mulVec_sub,mulVec_mulVec,hid]
  have hs (i j) : v i ⬝ᵥ v j = v j i := by
    have hz : y i ⬝ᵥ v j = 0 := by
      have hh := Matrix.dotProduct_transpose_mulVec R (y i) (v j)
      rw [ht,hv,dotProduct_zero,hy,dotProduct_comm] at hh
      exact hh.symm
    change (D *ᵥ e i - D *ᵥ y i) ⬝ᵥ v j = _
    rw [sub_dotProduct,dotProduct_comm (D *ᵥ e i),dotProduct_comm (D *ᵥ y i),
      ← Matrix.dotProduct_transpose_mulVec D (e i) (v j),
      ← Matrix.dotProduct_transpose_mulVec D (y i) (v j),hd,hdv,hz,sub_zero]
    simp [e,single_dotProduct]
  have hpt : (1-R).transpose = 1-R := by simp [ht]
  have hp : (1-R)*(1-R) = 1-R := by
    simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hr,sub_self,sub_zero]
  apply level_sos_of_columns (1-R) hpt hp A v
  · intro i
    exact ⟨v i,show (1-R) *ᵥ v i = v i by rw [sub_mulVec,one_mulVec,hv,sub_zero]⟩
  · intro i
    have hsym (j) : v j i = v i j := by rw [← hs i j,dotProduct_comm,hs]
    simp_rw [hsym,pow_two]
    exact hs i i
  · intro i hi
    have he : D *ᵥ e i = e i := by
      funext j
      by_cases h : j=i <;> simp [D,e,mulVec_diagonal,h,hi]
    have heq : y i ⬝ᵥ (D *ᵥ y i) = y i i := by
      have hf (z) : y i ⬝ᵥ (R *ᵥ z) = y i ⬝ᵥ z := by
        have hh := Matrix.dotProduct_transpose_mulVec R (y i) z
        rw [ht,hy,dotProduct_comm z] at hh
        exact hh
      rw [← hf,hy',he,hf,dotProduct_comm]
      simp [e,single_dotProduct]
    have hg : y i ⬝ᵥ y i ≤ 4 * (y i i) := by rw [← heq]; exact hgap (y i) (hy i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => R j i) (y i)
    rw [projection_column_square_sum R ht hr i] at hcs
    have hval : ∑ j, R j i*y i j = y i i := by
      change (R.transpose *ᵥ y i) i = _
      rw [ht,hy]
    rw [hval] at hcs
    have hh := hcs.trans (mul_le_mul_of_nonneg_right (hdiag i) (Finset.sum_nonneg fun j _ => sq_nonneg (y i j)))
    have hh' : (y i i)^2 ≤ 1/16 * (y i ⬝ᵥ y i) := by simpa [dotProduct,pow_two] using hh
    simp [v,D,e,mulVec_diagonal,hi]
    nlinarith
  · intro i hi
    simp [v,D,mulVec_diagonal,hi]

end AiMath.Quantum
