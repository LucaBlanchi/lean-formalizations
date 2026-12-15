module

public import Matrices.OrthogonalSection

@[expose] public section


namespace Matrices
open Matrix Module Submodule Metric MeasureTheory Real
noncomputable section

variable {n : ℕ}

def sectionSpan (l : Fin n → Fin 2) (Q : Matrix (Fin n) (Fin n) ℝ) :=
  span ℝ ((fun i => WithLp.toLp 2 (Q.col i)) '' {i | l i = 0} :
    Set (EuclideanSpace ℝ (Fin n)))

def sectionVolume (l : Fin n → Fin 2) (b : Body)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ := by
  classical
  exact if h : ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ*Q = 1 ∧ sectionSpan l Q = W then
    volume.real (orthogonalSection l h.choose b 1) else 0

theorem section_block_triangular (l : Fin n → Fin 2)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hp : Pᵀ * P = 1)
    (hs : sectionSpan l Q = sectionSpan l P) :
    (Pᵀ*Q).BlockTriangular l := by
  intro i j hij
  have hh (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ sectionSpan l P) :
      (Pᵀ.toEuclideanLin z) i = 0 := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,hk,rfl⟩ := hx
      change l k = 0 at hk
      change (Pᵀ * P) i k = 0
      rw [hp,Matrix.one_apply_ne (by intro h; subst i; omega)]
    | zero => simp
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]
  apply hh (WithLp.toLp 2 (Q.col j))
  rw [← hs]
  exact subset_span ⟨j,show l j = 0 by omega,rfl⟩

theorem section_change (l : Fin n → Fin 2)
    {P Q : Matrix (Fin n) (Fin n) ℝ} (hp : Pᵀ * P = 1) (hq : Qᵀ * Q = 1)
    (hs : sectionSpan l Q = sectionSpan l P) :
    ∃ e : SectionSpace l ≃ₗᵢ[ℝ] SectionSpace l, ∀ z, sectionMatrix l P (e z) = sectionMatrix l Q z := by
  have hp' : P * Pᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp ((mem_orthogonalGroup_iff' _ ℝ).mpr hp)
  let A := fun z : SectionSpace l => Pᵀ * sectionMatrix l Q z * P
  let f := fun z : SectionSpace l => WithLp.toLp 2 (fun a : FlagEntry l => A z a.val.1 a.val.2)
  have he (z : SectionSpace l) : sectionMatrix l P (f z) = sectionMatrix l Q z := by
    have hh : (entryMat l (fun a => z a)).BlockTriangular l := by
      intro i j hij
      simp [entryMat,hij.not_ge]
    have ht : (A z).BlockTriangular l := by
      change (Pᵀ * (Q * entryMat l _ * Qᵀ) * P).BlockTriangular l
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᵀ Q]
      exact (section_block_triangular l hp hs).mul (hh.mul (section_block_triangular l hq hs.symm))
    have ha : entryMat l (fun a => f z a) = A z := by
      ext i j
      rcases le_or_gt (l i) (l j) with h|h
      · simp [entryMat,f,h]
      · simp [entryMat,h.not_ge,ht h]
    change P * entryMat l (fun a => f z a) * Pᵀ = _
    rw [ha]
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp',Matrix.one_mul,Matrix.mul_assoc,hp',Matrix.mul_one]
  let g : SectionSpace l →ₗᵢ[ℝ] SectionSpace l :=
    { toFun := f
      map_add' := by
        intro x y
        ext a
        simp [f,A,add_mul,mul_add]
      map_smul' := by
        intro c x
        ext a
        simp [f,A]
      norm_map' := by
        intro z
        change ‖f z‖ = ‖z‖
        rw [← sectionMatrix_frob l hp (f z),he,sectionMatrix_frob l hq] }
  have hg : Function.Surjective g := LinearMap.surjective_of_injective
    (f := g.toLinearMap) g.injective
  exact ⟨LinearIsometryEquiv.ofSurjective g hg,he⟩

theorem sectionVolume_eq (l : Fin n → Fin 2) (b : Body)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hq : Qᵀ*Q = 1) :
    sectionVolume l b (sectionSpan l Q) = volume.real (orthogonalSection l Q b 1) := by
  classical
  let h : ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ*P = 1 ∧ sectionSpan l P = sectionSpan l Q :=
    ⟨Q,hq,rfl⟩
  rw [sectionVolume,dite_eq_left h]
  obtain ⟨e,he⟩ := section_change l h.choose_spec.1 hq h.choose_spec.2.symm
  have hh : orthogonalSection l Q b 1 = e ⁻¹' orthogonalSection l h.choose b 1 := by
    ext z
    simp [orthogonalSection,he]
  rw [hh,measureReal_def,measureReal_def,e.measurePreserving.measure_preimage
    (orthogonalSection_measurable _ _ _ _).nullMeasurableSet]

end
end Matrices
