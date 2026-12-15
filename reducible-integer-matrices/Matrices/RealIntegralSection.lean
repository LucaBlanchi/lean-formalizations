module

public import Matrices.RationalToReal
public import Matrices.RationalSectionSpan
public import Matrices.SectionFull
public import Mathlib.Algebra.Module.ZLattice.Basic

@[expose] public section


namespace Matrices
open Submodule Module

variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))

/-- Extension to real scalars introduces no new rational vectors. -/
@[simp] theorem rationalToReal_mem_realSpan {x : Fin n → ℚ} :
    rationalToReal n x ∈ realSpan P ↔ x ∈ P := by
  let Q := ((realSpan P).restrictScalars ℚ).comap (rationalToReal n)
  have hp : P ≤ Q := fun y hy => subset_span (Set.mem_range_self (⟨y,hy⟩ : P))
  have hq : realSpan Q ≤ realSpan P := by
    apply span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact y.property
  have he : P = Q := Submodule.eq_of_le_of_finrank_le hp (by
    rw [← realSpan_finrank Q, ← realSpan_finrank P]
    exact Submodule.finrank_mono hq)
  change x ∈ Q ↔ x ∈ P
  rw [he]

noncomputable def castRealVec (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ) :=
  ((rationalToReal n).restrictScalars ℤ).comp (castRatVec (Fin n))

@[simp] theorem castRealVec_apply (z : Fin n → ℤ) (i : Fin n) :
    castRealVec n z i = (z i : ℝ) := by
  change ((z i : ℚ) : ℝ) = _
  simp

def realIntegerLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

instance realIntegerLattice_discrete (n : ℕ) : DiscreteTopology (realIntegerLattice n) := by
  unfold realIntegerLattice
  infer_instance

theorem mem_realIntegerLattice {y : Fin n → ℝ} :
    y ∈ realIntegerLattice n ↔ ∃ z, castRealVec n z = y := by
  rw [realIntegerLattice, Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range]
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, funext fun i => (castRealVec_apply z i).trans (hz i)⟩
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i, (castRealVec_apply z i).symm⟩

def realIntegralSection : Submodule ℤ (realSpan P) :=
  (realIntegerLattice n).comap ((realSpan P).subtype.restrictScalars ℤ)

instance realIntegralSection_discrete : DiscreteTopology (realIntegralSection P) :=
  section_discrete _ _

theorem realIntegralSection_map :
    (realIntegralSection P).map ((realSpan P).subtype.restrictScalars ℤ) =
      (rationalSection P).map (castRealVec n) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := mem_realIntegerLattice.mp (show x.val ∈ realIntegerLattice n from hx)
    exact ⟨z, (mem_rationalSection P).mpr ((rationalToReal_mem_realSpan P).mp
      (show castRealVec n z ∈ realSpan P by rw [hz]; exact x.property)), hz⟩
  · rintro ⟨z, hz, rfl⟩
    have hm : castRealVec n z ∈ realSpan P := (rationalToReal_mem_realSpan P).mpr hz
    exact ⟨⟨_, hm⟩, mem_realIntegerLattice.mpr ⟨z,rfl⟩, rfl⟩

theorem realIntegralSection_span :
    span ℝ (realIntegralSection P : Set (realSpan P)) = ⊤ := by
  apply Submodule.map_injective_of_injective (realSpan P).injective_subtype
  rw [map_span, Submodule.map_top, range_subtype]
  change span ℝ (((realIntegralSection P).map ((realSpan P).subtype.restrictScalars ℤ)) :
    Set (Fin n → ℝ)) = _
  rw [realIntegralSection_map P]
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact (rationalToReal_mem_realSpan P).mpr hz
  · apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨d,hd,z,he⟩ := clear_vector_denominators x.val
    have hz : z ∈ rationalSection P :=
      (mem_rationalSection P).mpr (he.symm ▸ P.smul_mem (d : ℚ) x.property)
    apply (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ) |>.mpr hd)).mp
    apply subset_span
    refine ⟨z,hz,?_⟩
    change rationalToReal n (castRatVec _ z) = _
    rw [he, map_smul]
    ext i
    simp [Rat.smul_def]

instance realIntegralSection_isZLattice : IsZLattice ℝ (realIntegralSection P) :=
  ⟨realIntegralSection_span P⟩

end Matrices
