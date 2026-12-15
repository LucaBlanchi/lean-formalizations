module

public import Matrices.QRInvariantTriangular
public import Matrices.TriangularLogDensity
public import Matrices.MatrixMeasure

@[expose] public section


/-! The QR integral over real matrices in logarithmic and unitriangular coordinates. -/
namespace Matrices
open MeasureTheory Matrix Module
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {n : ℕ}

theorem transpose_volume_preserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun A : ι → ι → ℝ => fun i j => A j i) := by
  let T : Module.End ℝ (ι → ι → ℝ) :=
    { toFun := fun A i j => A j i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hh : T.comp T = LinearMap.id := by ext; rfl
  have hd : (LinearMap.det T)^2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hh, LinearMap.det_id]
  have ha : |LinearMap.det T| = 1 := by
    rcases sq_eq_one_iff.mp hd with h|h <;> simp [h]
  have hn : LinearMap.det T ≠ 0 := abs_ne_zero.mp (ha.trans_ne one_ne_zero)
  refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map T volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, ha, inv_one,
    ENNReal.ofReal_one, one_smul]

def qrMatrix (x : Fin n → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x j i

theorem qrMatrix_preserving (n : ℕ) :
    MeasurePreserving (qrMatrix (n := n)) volume (matrixVolume (Fin n) (Fin n)) :=
  (transpose_volume_preserving (Fin n)).comp
    (volume_preserving_pi (α' := fun _ : Fin n => EuclideanSpace ℝ (Fin n))
      (β' := fun _ => Fin n → ℝ) (fun _ => PiLp.volume_preserving_ofLp (Fin n)))

theorem qrMatrix_isometry (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ Q ∈ orthogonalGroup (Fin n) ℝ, ∀ x, qrMatrix (e ∘ x) = Q * qrMatrix x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ⟨_, b.toMatrix_orthonormalBasis_mem_orthogonal (b.map e), ?_⟩
  intro x
  ext i j
  change e (x j) i = _
  rw [← EuclideanSpace.basisFun_inner]
  conv_lhs => rw [← b.sum_repr (x j)]
  rw [Matrix.mul_apply, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, inner_smul_right, Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply b ((b.map e) k) i, mul_comm]
  rfl

def unitUpper (u : UpperPair n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (qrEntry (fun _ => 1) u)

theorem qrMatrix_triangular (a : Fin n → ℝ) (u : UpperPair n → ℝ) :
    qrMatrix (qrTriColumns (EuclideanSpace.basisFun (Fin n) ℝ) a
      (fun p => a p.val.1 * u p)) = diagonal a * unitUpper u := by
  ext i j
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let c := fun p : UpperPair n => a p.val.1 * u p
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k => qrEntry a c k j)
  have he : qrTriColumns b a c j = v := b.sum_repr v
  change qrTriColumns b a c j i = _
  rw [he, diagonal_mul]
  change qrEntry a c i j = a i * qrEntry (fun _ => 1) u i j
  unfold qrEntry
  split_ifs <;> simp [c]


theorem matrix_qr_integral {F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hF : Measurable F) (hinv : ∀ Q ∈ orthogonalGroup (Fin n) ℝ, ∀ A, F (Q * A) = F A) :
    (∫⁻ A, F A ∂matrixVolume (Fin n) (Fin n)) = qrSphereMass n *
      ∫⁻ t : Fin n → ℝ, ENNReal.ofReal ((∏ i, Real.exp (t i)) ^ n *
        ∏ i, ∏ j with i < j, Real.exp (t i) / Real.exp (t j)) *
      ∫⁻ u : UpperPair n → ℝ, F (diagonal (Real.exp ∘ t) * unitUpper u) := by
  let G := F ∘ qrMatrix
  have hm : Measurable G := hF.comp (qrMatrix_preserving n).measurable
  have hi : ∀ (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) x,
      G (e ∘ x) = G x := by
    intro e x
    obtain ⟨Q,hQ,h⟩ := qrMatrix_isometry e
    exact (congrArg F (h x)).trans (hinv Q hQ _)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [← (qrMatrix_preserving n).lintegral_comp hF]
  change (∫⁻ x, G x) = _
  rw [qr_triangular_integral b b.orthonormal hd hm hi, qrFlat]
  unfold qrWeight
  rw [triangular_log_density (fun a c => G (qrTriColumns b a c))]
  congr 1
  apply lintegral_congr
  intro t
  congr 1
  apply lintegral_congr
  intro u
  exact congrArg F (qrMatrix_triangular (Real.exp ∘ t) u)

end
end Matrices
