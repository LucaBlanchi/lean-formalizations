module

public import Proofs.Split

@[expose] public section
open Matrix
namespace JSJLocal.Minors
variable {F I : Type*} [Fintype F] [Fintype I] [DecidableEq F] {n J : ℕ}

omit [Fintype F] [DecidableEq F] in
theorem det_row_zero (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (A : Matrix I (Fin (n+1)) ℤ)
    (h : ∀ i, (M.updateRow 0 (A i)).det = 0) (x : I → ℤ) :
    (M.updateRow 0 (x ᵥ* A)).det = 0 := by
  rw [vecMul_eq_sum]
  suffices ∀ S : Finset I, (M.updateRow 0 (∑ i ∈ S, x i • A i)).det = 0 from this _
  intro S
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact det_eq_zero_of_row_eq_zero 0 (by simp)
  | insert i S hi ih => rw [Finset.sum_insert hi,det_updateRow_add,det_updateRow_smul,h,ih,mul_zero,add_zero]

theorem recover [Nonempty I] (B : Matrix I F ℤ) (s : Fin n → I)
    (c : F → Option (Fin n)) (g : Good J c) (d : (minor B s c).det ≠ 0)
    (mx : ¬ feasible B J (n+1)) (x : I → ℤ)
    (h : x ᵥ* (B * paint c) = 0) : x ᵥ* B = 0 := by
  ext t
  let A := extend B c t
  let M := A.submatrix (Fin.cons (Classical.arbitrary I) s) id
  have z (i : I) : (M.updateRow 0 (A i)).det = 0 := by
    have e : M.updateRow 0 (A i) = A.submatrix (Fin.cons i s) id := by
      ext k j; cases k using Fin.cases <;> simp [M,updateRow_apply]
    rw [e,split_det]
    by_contra v
    exact mx ⟨_,_,refineGood g t,v⟩
  have e := det_row_zero M A z x
  let T := M.updateRow 0 (x ᵥ* A)
  change T.det = 0 at e
  have start : T 0 0 = (x ᵥ* B) t := by simp [T,A,vecMul,dotProduct,border_apply]
  have next (j : Fin n) : T 0 j.succ = 0 := by
    simp only [T, updateRow_self,A,vecMul,dotProduct,border_succ]
    exact congrFun h j
  have rest : T.submatrix Fin.succ (Fin.succAbove 0) = minor B s c := by
    ext i j
    simp [T,M,minor,A,border_succ,updateRow_apply]
  rw [det_succ_row_zero,Fin.sum_univ_succ] at e
  simp only [start,next,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    Fin.val_zero,pow_zero,one_mul,rest] at e
  exact (mul_eq_zero.mp e).resolve_right d

end JSJLocal.Minors
