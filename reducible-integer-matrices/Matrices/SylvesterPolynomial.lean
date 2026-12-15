module

public import Matrices.Resultant
public import Matrices.SylvesterGcd
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


namespace Matrices
open Matrix Polynomial
open scoped Kronecker
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (M : Matrix ι ι R) (z : ι → R)

def orderPoly : R[X] := (-M).charpoly

def orderMinor : R[X] := ∑ i, ((charmatrix (-M)).updateCol i (fun j => C (z j))).det

theorem orderPoly_monic : (orderPoly M).Monic := Matrix.charpoly_monic _

theorem orderPoly_degree [Nontrivial R] :
    (orderPoly M).natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim _

theorem orderMinor_degree : (orderMinor M z).natDegree ≤ Fintype.card ι := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  have he : (charmatrix (-M)).updateCol i (fun j => C (z j)) =
      (X : R[X]) • ((1 : Matrix ι ι R).updateCol i 0).map C + (M.updateCol i z).map C := by
    ext a b
    by_cases h : a = b
    · subst b
      by_cases hi : a = i <;> simp [hi]
    · by_cases hi : b = i <;> simp [hi, h]
  rw [he]
  exact natDegree_det_X_add_C_le _ _

theorem orderPoly_eval (t : R) :
    (orderPoly M).eval t = (M + t • (1 : Matrix ι ι R)).det := by
  rw [orderPoly, Matrix.eval_charpoly,sub_neg_eq_add, add_comm, Matrix.smul_one_eq_diagonal,
    Matrix.scalar_apply]

theorem orderMinor_eval (t : R) :
    (orderMinor M z).eval t = adjugateSum (M + t • (1 : Matrix ι ι R)) z := by
  rw [orderMinor,adjugateSum,← Matrix.cramer_eq_adjugate_mulVec,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.cramer_apply, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have he : (charmatrix (-M)).map (evalRingHom t) = M + t • (1 : Matrix ι ι R) := by
    ext a b
    by_cases h : a = b
    · subst b; simp [add_comm]
    · simp [h]
  rw [RingHom.mapMatrix_apply,Matrix.map_updateCol,he]
  simp [Function.comp_def]

theorem sylvesterMatrix_shift {k l : ℕ} (B : Matrix (Fin k) (Fin k) R)
    (D : Matrix (Fin l) (Fin l) R) (t : R) :
    sylvesterMatrix B (D + t • (1 : Matrix (Fin l) (Fin l) R)) =
      sylvesterMatrix B D + t • (1 : Matrix (Fin l × Fin k) (Fin l × Fin k) R) := by
  rw [sylvesterMatrix,sylvesterMatrix,transpose_add,transpose_smul,transpose_one,
    add_kronecker,smul_kronecker,one_kronecker_one]
  abel

end
end Matrices

namespace Matrices
open Matrix Polynomial
open scoped Kronecker
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k l : ℕ}

theorem orderMinor_diagonal (a : ι → ℤ) (ha : Function.Injective a) (i : ι) :
    (orderMinor (diagonal a) (fun _ => 1)).eval (-a i) ≠ 0 := by
  rw [orderMinor_eval, Matrix.smul_one_eq_diagonal,Matrix.diagonal_add,adjugateSum,
    Matrix.adjugate_diagonal,Finset.sum_eq_single i]
  · rw [mulVec_diagonal,mul_one]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    change a j + -a i ≠ 0
    rw [← sub_eq_add_neg]
    exact sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1)
  · intro j _ hj
    rw [mulVec_diagonal,mul_one]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
      (show a i + -a i = 0 from add_neg_cancel _)
  · simp

theorem order_resultant_diagonal (a : ι → ℤ) (ha : Function.Injective a) :
    (orderPoly (diagonal a)).resultant (orderMinor (diagonal a) (fun _ => 1))
      (Fintype.card ι) (Fintype.card ι) ≠ 0 := by
  let f := orderPoly (diagonal a)
  let g := orderMinor (diagonal a) (fun _ => 1)
  have he : f = ∏ i, (X - C (-a i)) := by
    unfold f
    rw [orderPoly,Matrix.diagonal_neg,charpoly_diagonal]
  have hs : f.Splits := by
    rw [he]
    exact Splits.prod fun i _ => Splits.X_sub_C _
  have hn := resultant_eq_prod_eval f g _ (orderMinor_degree _ _) hs
  rw [show f.natDegree = Fintype.card ι from orderPoly_degree _,
    show f.leadingCoeff = 1 from orderPoly_monic _,one_pow,one_mul] at hn
  rw [hn]
  intro hz
  obtain ⟨x,hx,hg⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  have hx' := (mem_roots (show f ≠ 0 from (orderPoly_monic _).ne_zero)).mp hx
  rw [he,IsRoot.def,eval_prod] at hx'
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hx'
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hi
  exact orderMinor_diagonal a ha i (hi ▸ hg)

theorem sylvesterMatrix_diagonal (a : Fin k → ℤ) (b : Fin l → ℤ) :
    sylvesterMatrix (diagonal a) (diagonal b) =
      diagonal (fun i : Fin l × Fin k => b i.1 - a i.2) := by
  rw [sylvesterMatrix, diagonal_transpose,← Matrix.diagonal_one,← Matrix.diagonal_one,
    diagonal_kronecker_diagonal,diagonal_kronecker_diagonal,← diagonal_sub]
  simp

theorem sylvester_resultant_witness (k l : ℕ) :
    ∃ (B : Matrix (Fin k) (Fin k) ℤ) (D : Matrix (Fin l) (Fin l) ℤ)
        (Z : Matrix (Fin k) (Fin l) ℤ), (∀ j : Fin l, j.val = 0 → D j j = 0) ∧
        let M := sylvesterMatrix B D
        (orderPoly M).resultant (orderMinor M (vec Z)) (k*l) (k*l) ≠ 0 := by
  let a (i : Fin k) := -(i.val:ℤ)
  let b (j : Fin l) := (j.val:ℤ) * k
  refine ⟨diagonal a,diagonal b,Matrix.of (fun _ _ => 1),by simp [b]; aesop,?_⟩
  let c (i : Fin l × Fin k) := b i.1 - a i.2
  have hi : Function.Injective c := by
    intro i j h
    have hh : i.1.val*k + i.2.val = j.1.val*k + j.2.val := by
      simp only [c,b,a,sub_neg_eq_add] at h
      exact_mod_cast h
    have hf := congrArg (fun x => x % k) hh
    simp [Nat.add_mod,Nat.mod_eq_of_lt i.2.isLt,Nat.mod_eq_of_lt j.2.isLt] at hf
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2.isLt
    have he := Nat.eq_of_mul_eq_mul_right hk (show i.1.val * k = j.1.val * k by omega)
    exact Prod.ext (Fin.ext he) (Fin.ext hf)
  dsimp only
  rw [sylvesterMatrix_diagonal, Nat.mul_comm k l]
  have hh := order_resultant_diagonal c hi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hh

end
end Matrices

namespace Matrices
open Matrix
variable {k l : ℕ}

theorem sylvester_interval_large_gcd {D Q : ℕ} (a : ℤ) (T : ℕ)
    (B : Matrix (Fin k) (Fin k) ℤ) (C : Matrix (Fin l) (Fin l) ℤ)
    (Z : Matrix (Fin k) (Fin l) ℤ) (hm : 0 < k*l)
    (hD : D ^ ((k*l+1).choose 2) < Q) :
    let M := sylvesterMatrix B C
    let R := (orderPoly M).resultant (orderMinor M (vec Z)) (k*l) (k*l)
    R ≠ 0 → ∀ s : Finset ℤ, s ⊆ Finset.Icc a (a + T) →
      (∀ t ∈ s, ∃ d : ℕ, 0 < d ∧
        d * Q ≤ (sylvesterMatrix B (C + t • (1 : Matrix (Fin l) (Fin l) ℤ))).det.natAbs ∧
        ∃ X : Matrix (Fin k) (Fin l) ℤ,
          X * (C + t • (1 : Matrix (Fin l) (Fin l) ℤ)) - B * X = d • Z) →
      s.card ≤ R.natAbs.divisors.card * ((T / (D+1) + 1) * (k*l)) := by
  intro M R hR s hs h
  have he : Fintype.card (Fin l × Fin k) = k*l := by simp [Nat.mul_comm]
  apply le_trans _ (card_large_gcd_interval a T (orderPoly_monic M) ((orderPoly_degree M).trans he)
    ((orderMinor_degree M (vec Z)).trans he.le) (Or.inl hm.ne') hR hD)
  apply Finset.card_le_card
  intro t ht
  obtain ⟨d,hp,hd,X,hx⟩ := h t ht
  refine Finset.mem_filter.mpr ⟨hs ht,?_⟩
  have hh := Nat.le_of_mul_le_mul_left (hd.trans (sylvester_gcd_bound hp hx)) hp
  rw [orderPoly_eval,orderMinor_eval,← sylvesterMatrix_shift]
  exact hh

end Matrices

namespace Matrices
open Matrix Polynomial
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k l : ℕ}
    {R S : Type*} [CommRing R] [CommRing S]

theorem orderPoly_map (M : Matrix ι ι R) (φ : R →+* S) :
    orderPoly (M.map φ) = (orderPoly M).map φ := by
  rw [orderPoly,orderPoly,← Matrix.charpoly_map]
  congr 1
  ext
  simp

theorem orderMinor_map (M : Matrix ι ι R) (z : ι → R) (φ : R →+* S) :
    orderMinor (M.map φ) (φ ∘ z) = (orderMinor M z).map φ := by
  rw [orderMinor,orderMinor,← Polynomial.coe_mapRingHom,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hn : -(M.map φ) = (-M).map φ := by ext; simp
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_updateCol,hn,charmatrix_map]
  simp [Function.comp_def]

theorem sylvesterMatrix_map (B : Matrix (Fin k) (Fin k) R)
    (D : Matrix (Fin l) (Fin l) R) (φ : R →+* S) :
    sylvesterMatrix (B.map φ) (D.map φ) = (sylvesterMatrix B D).map φ := by
  ext a b
  simp [sylvesterMatrix,Matrix.kroneckerMap_apply, Matrix.one_apply,apply_ite φ]

def sylvesterResultant (B : Matrix (Fin k) (Fin k) R)
    (D : Matrix (Fin l) (Fin l) R) (Z : Matrix (Fin k) (Fin l) R) :=
  let M := sylvesterMatrix B D
  (orderPoly M).resultant (orderMinor M (vec Z)) (k*l) (k*l)

theorem sylvesterResultant_map (B : Matrix (Fin k) (Fin k) R)
    (D : Matrix (Fin l) (Fin l) R) (Z : Matrix (Fin k) (Fin l) R) (φ : R →+* S) :
    sylvesterResultant (B.map φ) (D.map φ) (Z.map φ) = φ (sylvesterResultant B D Z) := by
  unfold sylvesterResultant
  dsimp only
  rw [sylvesterMatrix_map,orderPoly_map,show vec (Z.map φ) = φ ∘ vec Z from rfl,
    orderMinor_map,resultant_map_map]

end
end Matrices
