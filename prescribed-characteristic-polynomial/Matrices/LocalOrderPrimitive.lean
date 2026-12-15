module

public import Matrices.LocalOrderScalar
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Matrices.LocalOrder
noncomputable section

open MvPolynomial Finset

variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]

theorem scalar_matrix {K : Type} [Field K] [IsAlgClosed K]
    (M B : ι → Matrix n n K) (hm : ∀ i j,Commute (M i) (B j))
    (hb : ∀ i j,Commute (B i) (B j)) (he : ∑ i,M i * B i = 1) :
    ∃ t : ι → K,(∑ i,t i • M i).det ≠ 0 := by
  have hh : Function.Bijective ((0 : Module.End K (n → K)) +
      ∑ i,(M i).toLin'.comp (B i).toLin') := by
    simp only [← Matrix.toLin'_mul,← map_sum,he,Matrix.toLin'_one,zero_add]
    exact Function.bijective_id
  obtain ⟨t,ht⟩ := scalar_sum (fun i => (M i).toLin') (fun i => (B i).toLin')
    (fun i j x => by rw [← Matrix.toLin'_mul_apply,(hm i j).eq,Matrix.toLin'_mul_apply])
    (fun i j x => by rw [← Matrix.toLin'_mul_apply,(hb i j).eq,Matrix.toLin'_mul_apply])
    univ 0 (fun _ _ _ => by simp) hh
  rw [zero_add] at ht
  have hi : Function.Injective (∑ i,t i • M i).toLin' := by
    simp only [map_sum,map_smul]
    exact ht.1
  refine ⟨t,fun h => ?_⟩
  obtain ⟨x,hx,hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  exact hx (hi (hx'.trans (map_zero _).symm))

def determinantForm (M : ι → Matrix n n ℤ) : MvPolynomial ι ℤ :=
  (∑ i,(X i : MvPolynomial ι ℤ) • (C : ℤ →+* MvPolynomial ι ℤ).mapMatrix (M i)).det

theorem determinantForm_eval {K : Type} [CommRing K] (M : ι → Matrix n n ℤ) (t : ι → K) :
    eval₂Hom (Int.castRingHom K) t (determinantForm M) =
      (∑ i,t i • (Int.castRingHom K).mapMatrix (M i)).det := by
  unfold determinantForm
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun c _ => congrArg (t c * ·) (map_intCast (eval₂Hom (Int.castRingHom K) t) _)

theorem determinantForm_primitive (M B : ι → Matrix n n ℤ)
    (hm : ∀ i j,Commute (M i) (B j)) (hb : ∀ i j,Commute (B i) (B j))
    (he : ∑ i,M i * B i = 1) {p : ℕ} (hp : p.Prime) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (determinantForm M) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let f : Matrix n n ℤ →+* Matrix n n K := (Int.castRingHom K).mapMatrix
  obtain ⟨t,ht⟩ := scalar_matrix (fun i => f (M i)) (fun i => f (B i))
    (fun i j => (hm i j).map f) (fun i j => (hb i j).map f) (by rw [← sum_congr rfl
      (fun i (_ : i ∈ univ) => map_mul f (M i) (B i)),← map_sum,he,map_one])
  intro hz
  apply ht
  rw [← determinantForm_eval]
  let g := eval₂Hom (algebraMap (ZMod p) K) t
  have e : eval₂Hom (Int.castRingHom K) t =
      g.comp (MvPolynomial.map (Int.castRingHom (ZMod p))) := by
    ext i <;> simp [g]
  rw [e,RingHom.comp_apply,hz,map_zero]

end
end Matrices.LocalOrder
