module

public import Matrices.RealSylvesterBasis
public import Matrices.OrbitLatticeCount
public import Matrices.IntegralBlock
public import Matrices.LatticeFiber
public import Mathlib.LinearAlgebra.Matrix.StdBasis

@[expose] public section


namespace Matrices
open Matrix Submodule Module
noncomputable section

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Matrix ι κ ℝ ≃ₗ[ℝ] E)

def weightedBlockLattice : Submodule ℤ E :=
  span ℤ (Set.range ((Matrix.stdBasis ℝ ι κ).map e))

instance weightedBlockLattice_discrete : DiscreteTopology (weightedBlockLattice e) := by
  unfold weightedBlockLattice
  infer_instance

instance weightedBlockLattice_full : IsZLattice ℝ (weightedBlockLattice e) := by
  unfold weightedBlockLattice
  infer_instance

omit [FiniteDimensional ℝ E] in
theorem mem_weightedBlockLattice (X : Matrix ι κ ℝ) :
    e X ∈ weightedBlockLattice e ↔ X ∈ integralBlock ι κ := by
  have he (i : ι) (j : κ) : (Matrix.stdBasis ℝ ι κ).repr X (i,j) = X i j := by
    have hh := congrArg (fun M : Matrix ι κ ℝ => M i j) ((Matrix.stdBasis ℝ ι κ).sum_repr X)
    simpa [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.stdBasis_eq_single,
      Matrix.single_apply, ite_and] using hh
  rw [weightedBlockLattice, Basis.mem_span_iff_repr_mem]
  simp only [Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply, Set.mem_range, Prod.forall, he]
  rfl

variable (B : Matrix ι ι ℝ) (C : Matrix κ κ ℝ)

def weightedSylvesterMap : E →ₗ[ℝ] sylvesterImage e B C :=
  (e.toLinearMap.comp ((sylvester B C).comp e.symm.toLinearMap)).codRestrict
    (sylvesterImage e B C) (fun x => ⟨_,⟨e.symm x,rfl⟩,rfl⟩)

omit [DecidableEq ι] [DecidableEq κ] [FiniteDimensional ℝ E] in
theorem weightedSylvesterMap_surjective : Function.Surjective (weightedSylvesterMap e B C) := by
  rintro ⟨_,Y,⟨X,rfl⟩,rfl⟩
  refine ⟨e X, Subtype.ext ?_⟩
  change e (sylvester B C (e.symm (e X))) = _
  rw [e.symm_apply_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem weightedSylvesterMap_integral (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ)
    (x : E) (hx : x ∈ weightedBlockLattice e) :
    (weightedSylvesterMap e B C x : E) ∈ weightedBlockLattice e := by
  obtain ⟨X,rfl⟩ := e.surjective x
  change e (sylvester B C (e.symm (e X))) ∈ _
  rw [e.symm_apply_apply, mem_weightedBlockLattice]
  exact sylvester_integral hb hc X ((mem_weightedBlockLattice e X).mp hx)

def weightedCokerLattice : Submodule ℤ (sylvesterImage e B C)ᗮ :=
  (weightedBlockLattice e).map
    ((sylvesterImage e B C)ᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

theorem weightedCokerLattice_discrete (hb : B ∈ integralBlock ι ι) (hc : C ∈ integralBlock κ κ) :
    DiscreteTopology (weightedCokerLattice e B C) := by
  let Γ := weightedBlockLattice e
  let P := sylvesterImage e B C
  have : DiscreteTopology (Γ.comap (P.subtype.restrictScalars ℤ)) := section_discrete Γ P
  exact projection_discrete Γ P (section_full Γ P IsZLattice.span_top (weightedSylvesterMap e B C)
    (weightedSylvesterMap_surjective e B C) (weightedSylvesterMap_integral e B C hb hc))


section Primary
variable {R : Matrix ι ι ℝ} {S : Matrix κ κ ℝ}
    (hR : IsUnit R.det) (hS : IsUnit S.det)
    {A : Matrix ι ι ℚ} {D : Matrix κ κ ℚ} {Z : Matrix ι κ ℚ}
    {f : Polynomial ℚ} {m : ℕ} {L : ℝ}

local notation "w" => weightedMatrixEquiv hR hS
local notation "Ar" => realMatrixCast A
local notation "Dr" => realMatrixCast D
local notation "Zr" => realMatrixCast Z

/-- The covolume-weighted point count of §4, with the exact exponent.
The right coordinate S denotes the actual right multiplier. -/
theorem primary_weighted_lattice_count (hf : Irreducible f) (hA : A.charpoly = f)
    (hD : D.charpoly = f ^ (m+1))
    (hmin : minpoly ℚ (fromBlocks A Z 0 D) = f ^ (m+2))
    (ha : Ar ∈ integralBlock ι ι) (hd : Dr ∈ integralBlock κ κ)
    (hz : Zr ∈ integralBlock ι κ)
    (hL : 1 ≤ L) (h : frob (R * Ar * R⁻¹) ≤ L)
    (hy : ‖sylvesterProjection w Ar Dr Zr‖ ≤ L)
    (s : Finset (sylvesterImage w Ar Dr)ᗮ)
    (hs : ∀ x ∈ s, x ∈ weightedCokerLattice w Ar Dr ∧ ‖x‖ ≤ L) :
    ZLattice.covolume (weightedCokerLattice w Ar Dr) * (s.card : ℝ) ≤
      orbitCountConstant f.natDegree * L ^ (f.natDegree + f.natDegree*(f.natDegree-1)/2) := by
  have : DiscreteTopology (weightedCokerLattice w Ar Dr) :=
    weightedCokerLattice_discrete w Ar Dr ha hd
  obtain ⟨hi,hr⟩ := primary_real_sylvester_orbit w hf hA hD hmin
  refine count_orbit_lattice _ hr hL hi ?_ (fun i =>
    weighted_sylvester_orbit_bound hR hS Dr h hy i.val) s hs
  intro i
  have hu (j : ℕ) : Ar ^ j * Zr ∈ integralBlock ι κ := by
    induction j with
    | zero => simpa using hz
    | succ j ih =>
      rw [pow_succ', Matrix.mul_assoc]
      exact integralBlock_mul ha ih
  exact ⟨_,(mem_weightedBlockLattice w _).mpr (hu i.val),rfl⟩

end Primary
end
end Matrices
