module

public import Matrices.WeightedSylvester
public import Matrices.PrimarySylvesterDimension
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Matrix.Basis

@[expose] public section


namespace Matrices
open Matrix Submodule Module
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def realMatrixCast : Matrix ι κ ℚ →ₗ[ℚ] Matrix ι κ ℝ where
  toFun X := X.map (algebraMap ℚ ℝ)
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp [Rat.smul_def]

omit [DecidableEq ι] [DecidableEq κ] in
theorem realMatrixCast_sylvester (B : Matrix ι ι ℚ) (C : Matrix κ κ ℚ) (X : Matrix ι κ ℚ) :
    realMatrixCast (sylvester B C X) = sylvester (realMatrixCast B) (realMatrixCast C)
      (realMatrixCast X) := by
  change (X*C-B*X).map (algebraMap ℚ ℝ) = _ * _ - _ * _
  rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_mul]
  rfl
  exact map_sub _

theorem realMatrixCast_span :
    span ℝ (Set.range (realMatrixCast (ι := ι) (κ := κ))) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  rw [matrix_eq_sum_single X]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have h : realMatrixCast (single i j 1) = (single i j 1 : Matrix ι κ ℝ) := by
    ext a b
    simp [realMatrixCast, Matrix.single_apply, apply_ite]
  have he : single i j (X i j) = X i j • realMatrixCast (single i j 1) := by
    rw [h, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  exact smul_mem _ _ (subset_span (Set.mem_range_self _))

def extendMatrixFunctional (f : Matrix ι κ ℚ →ₗ[ℚ] ℚ) :
    Matrix ι κ ℝ →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, X i j * f (single i j 1)
  map_add' X Y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_assoc]

theorem extendMatrixFunctional_cast (f : Matrix ι κ ℚ →ₗ[ℚ] ℚ) (X : Matrix ι κ ℚ) :
    extendMatrixFunctional f (realMatrixCast X) = (f X : ℝ) := by
  have he : f X = ∑ i, ∑ j, X i j * f (single i j 1) := by
    conv => lhs; rw [matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  simp [extendMatrixFunctional, realMatrixCast]

variable (B : Matrix ι ι ℚ) (C : Matrix κ κ ℚ)
local notation "Fq" => sylvester B C
local notation "Fr" => sylvester (realMatrixCast B) (realMatrixCast C)

theorem extendMatrixFunctional_range (f : Matrix ι κ ℚ →ₗ[ℚ] ℚ)
    (hf : LinearMap.range Fq ≤ LinearMap.ker f) :
    LinearMap.range Fr ≤ LinearMap.ker (extendMatrixFunctional f) := by
  have hz : ⊤ ≤ LinearMap.ker ((extendMatrixFunctional f).comp Fr) := by
    rw [← realMatrixCast_span]
    refine span_le.mpr ?_
    rintro _ ⟨X,rfl⟩
    change extendMatrixFunctional f (Fr (realMatrixCast X)) = 0
    rw [← realMatrixCast_sylvester, extendMatrixFunctional_cast,
      show f (Fq X) = 0 from hf ⟨_,rfl⟩, Rat.cast_zero]
  rintro _ ⟨X,rfl⟩
  exact hz (mem_top (x := X))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E)
local notation "πr" => sylvesterProjection e (realMatrixCast B) (realMatrixCast C)

theorem real_sylvester_basis {d : ℕ} (Y : Fin d → Matrix ι κ ℚ)
    (b : Basis (Fin d) ℚ (Matrix ι κ ℚ ⧸ LinearMap.range Fq))
    (hb : ∀ i, b i = (LinearMap.range Fq).mkQ (Y i)) :
    LinearIndependent ℝ (fun i => πr (realMatrixCast (Y i))) ∧
    span ℝ (Set.range fun i => πr (realMatrixCast (Y i))) = ⊤ := by
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh : ∑ j, c j • realMatrixCast (Y j) ∈ LinearMap.range Fr := by
      rw [← sylvesterProjection_zero_iff e, map_sum]
      simpa only [map_smul] using hc
    let f := (b.coord i).comp (LinearMap.range Fq).mkQ
    have hf : LinearMap.range Fq ≤ LinearMap.ker f := by
      intro X hX
      change b.coord i ((LinearMap.range Fq).mkQ X) = 0
      rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hX, map_zero]
    have hz := extendMatrixFunctional_range B C f hf hh
    have hv (j : Fin d) : f (Y j) = if j = i then 1 else 0 := by
      simp [f, ← hb, Basis.coord_apply, Finsupp.single_apply]
    rw [LinearMap.mem_ker] at hz
    simpa [map_sum, map_smul, extendMatrixFunctional_cast, hv, apply_ite, mul_ite] using hz
  · let U := span ℝ (Set.range fun i => πr (realMatrixCast (Y i)))
    have htop : ⊤ ≤ U.comap πr := by
      rw [← realMatrixCast_span]
      refine span_le.mpr ?_
      rintro _ ⟨X,rfl⟩
      let c := b.repr ((LinearMap.range Fq).mkQ X)
      have hd : X - ∑ i, c i • Y i ∈ LinearMap.range Fq := by
        apply (Submodule.Quotient.mk_eq_zero _).mp
        change (LinearMap.range Fq).mkQ _ = 0
        rw [map_sub, map_sum, sub_eq_zero]
        simpa only [map_smul, ← hb] using (b.sum_repr ((LinearMap.range Fq).mkQ X)).symm
      have hh : πr (realMatrixCast X) = πr (realMatrixCast (∑ i, c i • Y i)) := by
        rw [← sub_eq_zero, ← map_sub, ← map_sub, sylvesterProjection_zero_iff]
        obtain ⟨W,hW⟩ := hd
        rw [← hW, realMatrixCast_sylvester]
        exact ⟨_,rfl⟩
      change πr (realMatrixCast X) ∈ U
      rw [hh, map_sum, map_sum]
      refine sum_mem fun i _ => ?_
      have he : realMatrixCast (c i • Y i) = (c i : ℝ) • realMatrixCast (Y i) := by
        ext u v
        simp [realMatrixCast, Rat.smul_def]
      rw [he, map_smul]
      exact U.smul_mem _ (subset_span (Set.mem_range_self i))
    rw [eq_top_iff]
    intro x _
    have h := htop (mem_top (x := e.symm (x : E)))
    change (sylvesterImage e (realMatrixCast B) (realMatrixCast C))ᗮ.orthogonalProjectionOnto
      (e (e.symm (x : E))) ∈ U at h
    rw [e.apply_symm_apply, orthogonalProjectionOnto_mem_subspace_eq_self] at h
    exact h

omit [Fintype κ] [DecidableEq κ] in
theorem realMatrixCast_pow_mul (Z : Matrix ι κ ℚ) (i : ℕ) :
    realMatrixCast (B ^ i * Z) = (realMatrixCast B) ^ i * realMatrixCast Z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ' (realMatrixCast B), Matrix.mul_assoc,
      Matrix.mul_assoc (realMatrixCast B), ← ih]
    change (B * (B ^ i * Z)).map (algebraMap ℚ ℝ) = _
    rw [Matrix.map_mul]
    rfl

variable {B C}

theorem primary_real_sylvester_orbit {f : Polynomial ℚ} {m : ℕ} {Z : Matrix ι κ ℚ}
    (hf : Irreducible f) (hB : B.charpoly = f)
    (hC : C.charpoly = f ^ (m+1))
    (hA : minpoly ℚ (fromBlocks B Z 0 C) = f ^ (m+2)) :
    LinearIndependent ℝ (fun i : Fin f.natDegree =>
      πr ((realMatrixCast B) ^ i.val * realMatrixCast Z)) ∧
    finrank ℝ (sylvesterImage e (realMatrixCast B) (realMatrixCast C))ᗮ = f.natDegree := by
  let b := basisOfLinearIndependentOfCardEqFinrank' _
    (primary_sylvester_orbit hf hB hC hA)
    ((Fintype.card_fin _).trans (primary_sylvester_finrank hf hB hC hA).symm)
  obtain ⟨hi,hs⟩ := real_sylvester_basis B C e (fun i : Fin f.natDegree => B ^ i.val * Z)
    b (by intro i; simp [b])
  simp only [realMatrixCast_pow_mul] at hi hs
  have hd := finrank_span_eq_card hi
  rw [hs, finrank_top, Fintype.card_fin] at hd
  exact ⟨hi,hd⟩

end
end Matrices
