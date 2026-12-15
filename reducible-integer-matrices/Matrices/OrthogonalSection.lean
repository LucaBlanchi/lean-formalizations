module

public import Matrices.FlagEntryCell
public import Matrices.FrobCube
public import Matrices.Region
public import Matrices.QRSphereMass

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section

variable {n : ℕ}

def matrixBody (b : Body) (T : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  match b with
  | .box => {A | ∀ i j, |A i j| ≤ T}
  | .ball => {A | frob A ≤ T}

theorem inRegion_iff_matrixBody (b : Body) {T : ℝ} (ht : 0 ≤ T)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    InRegion b T (A.map (Int.castRingHom ℚ)) ↔ A.map (Int.castRingHom ℝ) ∈ matrixBody b T := by
  have he : (∀ i j, ∃ z : ℤ, (A.map (Int.castRingHom ℚ)) i j = z ∧ |(z : ℝ)| ≤ T) ↔
      ∀ i j, |(A.map (Int.castRingHom ℝ)) i j| ≤ T := by simp
  rw [InRegion,he]
  cases b with
  | box => simp [matrixBody]
  | ball =>
    have hh : frob (A.map (Int.castRingHom ℝ)) ≤ T ↔
        (∑ i, ∑ j, ((A.map (Int.castRingHom ℚ)) i j : ℝ)^2) ≤ T^2 := by
      rw [← sq_le_sq₀ (frob_nonneg _) ht,frob_sq]
      simp
    simp only [matrixBody,Set.mem_ofPred_eq,true_implies,← hh]
    exact ⟨And.right,fun h => ⟨fun i j => (frob_entry _ i j).trans h,h⟩⟩

abbrev SectionSpace (l : Fin n → Fin 2) := EuclideanSpace ℝ (FlagEntry l)

def sectionMatrix (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) :
    SectionSpace l →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun z := Q * entryMat l (fun a => z a) * Qᵀ
  map_add' x y := by
    have hh : entryMat l (fun a => (x+y) a) = entryMat l (fun a => x a) + entryMat l (fun a => y a) := by
      ext i j
      by_cases h : l i ≤ l j <;> simp [entryMat,h]
    rw [hh,mul_add,add_mul]
  map_smul' c x := by
    have hh : entryMat l (fun a => (c • x) a) = c • entryMat l (fun a => x a) := by
      ext i j
      by_cases h : l i ≤ l j <;> simp [entryMat,h]
    rw [hh,Matrix.mul_smul,Matrix.smul_mul]
    rfl

theorem sectionMatrix_frob (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (z : SectionSpace l) : frob (sectionMatrix l Q z) = ‖z‖ := by
  change frob (Q * entryMat l (fun a => z a) * Qᵀ) = _
  rw [frob_orthogonal_conj _ hq,entryMat_norm]

def orthogonalSection (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) (b : Body) (T : ℝ) :=
  (sectionMatrix l Q) ⁻¹' matrixBody b T

theorem orthogonalSection_ball (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (T : ℝ) :
    orthogonalSection l Q .ball T = closedBall 0 T := by
  ext z
  simp [orthogonalSection,matrixBody,sectionMatrix_frob l hq]

theorem ball_subset_orthogonalSection (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (b : Body) (T : ℝ) :
    closedBall 0 T ⊆ orthogonalSection l Q b T := by
  intro z hz
  have hh : frob (sectionMatrix l Q z) ≤ T := by
    simpa [sectionMatrix_frob l hq] using hz
  cases b with
  | ball => exact hh
  | box => exact fun i j => (frob_entry _ i j).trans hh

theorem orthogonalSection_subset_ball (l : Fin n → Fin 2) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hq : Qᵀ * Q = 1) (b : Body) {T : ℝ} (ht : 0 ≤ T) :
    orthogonalSection l Q b T ⊆ closedBall 0 ((n+1:ℝ)*T) := by
  intro z hz
  rw [mem_closedBall,dist_zero_right,← sectionMatrix_frob l hq]
  cases b with
  | ball => exact le_trans (show frob (sectionMatrix l Q z) ≤ T from hz) (le_mul_of_one_le_left ht (by simp))
  | box =>
    have hh := frob_le_of_entries (A := sectionMatrix l Q z) ht hz
    simp only [Fintype.card_fin,← sq,sqrt_sq (Nat.cast_nonneg _)] at hh
    linarith

theorem orthogonalSection_measurable (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : Body) (T : ℝ) : MeasurableSet (orthogonalSection l Q b T) := by
  have hm := (sectionMatrix l Q).continuous_of_finiteDimensional.measurable
  apply MeasurableSet.preimage _ hm
  cases b with
  | ball => exact measurableSet_le (by unfold frob; fun_prop) measurable_const
  | box =>
    simp only [matrixBody,Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const

end
end Matrices
