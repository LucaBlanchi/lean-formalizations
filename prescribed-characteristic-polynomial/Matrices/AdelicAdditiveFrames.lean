module

public import Matrices.AdelicAdditiveTorusMatrix

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] {n a : ℕ}

abbrev RationalFrame (K : Type*) [Field K] (n a : ℕ) :=
  {M : Matrix (Fin n) (Fin a) K // ∃ L, L * M = (1 : Matrix (Fin a) (Fin a) K)}

theorem RationalFrame.first_ne_zero (M : RationalFrame K (n+1) (a+1)) :
    M.val.col 0 ≠ 0 := by
  intro h
  obtain ⟨L,hL⟩ := M.property
  have he := congrArg (fun m : Matrix (Fin (a+1)) (Fin (a+1)) K => m 0 0) hL
  change (∑ i, L 0 i * M.val i 0) = (1 : Matrix (Fin (a+1)) (Fin (a+1)) K) 0 0 at he
  have hz (i) : M.val i 0 = 0 := congrFun h i
  simp [hz] at he

def extendFrame (q : Fin a → K) (Y : RationalFrame K n a) :
    Matrix (Fin (n+1)) (Fin (a+1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 q) (fun i => Fin.cons 0 (Y.val i)))

@[simp] theorem extendFrame_top (q : Fin a → K) (Y : RationalFrame K n a) (j : Fin a) :
    extendFrame q Y 0 j.succ = q j := by simp [extendFrame]
@[simp] theorem extendFrame_core (q : Fin a → K) (Y : RationalFrame K n a)
    (i : Fin n) (j : Fin a) :
    extendFrame q Y i.succ j.succ = Y.val i j := by simp [extendFrame]
@[simp] theorem extendFrame_bottom (q : Fin a → K) (Y : RationalFrame K n a) (i : Fin n) :
    extendFrame q Y i.succ 0 = 0 := by simp [extendFrame]
@[simp] theorem extendFrame_corner (q : Fin a → K) (Y : RationalFrame K n a) :
    extendFrame q Y 0 0 = 1 := rfl

theorem RationalFrame.split (M : RationalFrame K (n+1) (a+1)) (g : GL (Fin (n+1)) K)
    (h : g.val.col 0 = M.val.col 0) :
    ∃ (Y : RationalFrame K n a) (q : Fin a → K), g.val * extendFrame q Y = M.val := by
  let Z := g.inv * M.val
  have hl : ∃ L : Matrix (Fin (a+1)) (Fin (n+1)) K, L * Z = 1 := by
    obtain ⟨L,hL⟩ := M.property
    exact ⟨L*g.val,by unfold Z; rw [← Matrix.mul_assoc,Matrix.mul_assoc L g.val g.inv,g.val_inv,Matrix.mul_one,hL]⟩
  have hz : Z.col 0 = (1 : Matrix (Fin (n+1)) (Fin (n+1)) K).col 0 := by
    unfold Z
    rw [Matrix.col_mul_eq_mulVec_col,← h,← Matrix.col_mul_eq_mulVec_col,g.inv_val]
  have h0 (i : Fin n) : Z i.succ 0 = 0 := by simpa [Matrix.col] using congrFun hz i.succ
  have h1 : Z 0 0 = 1 := by simpa [Matrix.col] using congrFun hz 0
  obtain ⟨L,hL⟩ := hl
  have h2 (i : Fin a) : L i.succ 0 = 0 := by
    have hh := congrArg (fun M : Matrix (Fin (a+1)) (Fin (a+1)) K => M i.succ 0) hL
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,h0,h1] using hh
  have h3 : L.submatrix Fin.succ Fin.succ * Z.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin (a+1)) (Fin (a+1)) K => M i.succ j.succ) hL
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,h2,Matrix.one_apply] using hh
  let Y : RationalFrame K n a := ⟨_,_,h3⟩
  let q := fun j : Fin a => Z 0 j.succ
  refine ⟨Y,q,?_⟩
  have he : extendFrame q Y = Z := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [h0,h1,Y,q]
  rw [he,show Z = g.inv * M.val from rfl,← Matrix.mul_assoc,g.val_inv,Matrix.one_mul]

end
end Matrices
