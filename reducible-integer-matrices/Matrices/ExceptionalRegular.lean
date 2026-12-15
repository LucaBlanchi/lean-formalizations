module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Matrices.ExceptionalDifference
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace Matrices

open MvPolynomial Finset

variable {ι K : Type*} [Fintype ι] [Field K]

lemma exceptional_interpolation_bound {I : Type*} [Fintype I] (x : I → ι → K)
    (F : I → MvPolynomial ι K) {d : ℕ} (hd : ∀ i, (F i).totalDegree ≤ d)
    (h0 : ∀ i, eval (x i) (F i) ≠ 0)
    (hneq : ∀ i j, i ≠ j → eval (x j) (F i) = 0) :
    Fintype.card I ≤ (d+1)^Fintype.card ι := by
  classical
  let v (k : ι → Fin (d+1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (k i).val)
  let A (i : I) (k : ι → Fin (d+1)) := (F i).coeff (v k)
  have he : LinearIndependent K A := by
    refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
    have hf : ∑ i, C (c i) * F i = 0 := by
      ext t
      rw [AddMonoidAlgebra.coeff_zero, coeff_sum]
      simp only [coeff_C_mul]
      by_cases ht : ∀ a, t a ≤ d
      · let k : ι → Fin (d+1) := fun a => ⟨t a, Nat.lt_succ_of_le (ht a)⟩
        have hv : v k = t := by ext a; simp [v,k]
        have h := congrFun hc k
        simpa [Finset.sum_apply, A, hv] using h
      · push Not at ht
        obtain ⟨a,ha⟩ := ht
        refine sum_eq_zero fun i _ => ?_
        have h : (F i).coeff t = 0 := by
          by_contra hn
          exact (not_le.mpr ha) ((le_degreeOf_of_mem_support a (mem_support_iff.mpr hn)).trans
            ((degreeOf_le_totalDegree _ _).trans (hd i)))
        rw [h, mul_zero]
    have hi := congrArg (eval (x j)) hf
    rw [map_sum, map_zero, sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hij
      rw [map_mul, hneq i j hij, mul_zero]), map_mul, eval_C] at hi
    exact (mul_eq_zero.mp hi).resolve_right (h0 j)
  simpa [Module.finrank_pi] using he.fintype_card_le_finrank

variable [DecidableEq ι]

/-- At each regular zero, the determinant of the divided differences gives an
interpolating polynomial supported on that single zero among all the zeros. -/
theorem exceptional_regular_bound (f : ι → MvPolynomial ι K) {D : ℕ}
    (hd : ∀ i, (f i).totalDegree ≤ D) (S : Finset (ι → K))
    (h0 : ∀ x ∈ S, ∀ i, eval x (f i) = 0)
    (hJ : ∀ x ∈ S, (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    S.card ≤ (Fintype.card ι * D + 1)^Fintype.card ι := by
  classical
  choose M hm he hp using fun (x : ↥S) (i : ι) => exceptional_difference (f i) x.val
  let B (x : ↥S) := Matrix.of (M x)
  rw [← Fintype.card_coe]
  apply exceptional_interpolation_bound (fun x : ↥S => x.val) (fun x => (B x).det)
  · intro x
    rw [Matrix.det_apply']
    refine totalDegree_finsetSum_le fun σ _ => ?_
    rw [← map_intCast (C : K →+* MvPolynomial ι K)]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    exact (sum_le_sum (g := fun _ => D)
      (fun i _ => (hm x (σ i) i).trans (hd (σ i)))).trans_eq (by simp)
  · intro x
    rw [RingHom.map_det]
    have hx : (eval x.val).mapMatrix (B x) =
        Matrix.of (fun i j => eval x.val (pderiv j (f i))) := by
      ext i j
      exact hp x i j
    rw [hx]
    exact hJ x x.property
  · intro x y hxy
    rw [RingHom.map_det]
    by_contra hn
    have hz : ((B x).map (eval y.val)).mulVec (y.val - x.val) = 0 := by
      ext i
      have hh := congrArg (eval y.val) (he x i)
      simp only [map_sub, eval_C, h0 x x.property i, h0 y y.property i,
        sub_zero, map_sum, map_mul, eval_X] at hh
      exact hh.symm
    exact hxy (Subtype.ext (sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hn hz)).symm)

end Matrices
