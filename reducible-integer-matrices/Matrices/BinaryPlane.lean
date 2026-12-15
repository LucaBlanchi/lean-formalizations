module

public import Matrices.BinaryCovolume
public import Matrices.BinaryPairs
public import Matrices.RationalProjectionLift

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ}

abbrev RationalPlane (n : ℕ) := {W : Submodule ℚ (Fin n → ℚ) // finrank ℚ W = 2}

def binaryPlane (p : PlanePair n) :=
  rationalCore (span ℝ ({p.1,p.2} : Set (EuclideanSpace ℝ (Fin n))))

def binarySpan (p : PlanePair n) := span ℤ ({p.1,p.2} : Set (EuclideanSpace ℝ (Fin n)))

theorem binaryPlane_span {p : PlanePair n}
    (hu : p.1 ∈ euclideanIntegerLattice n) (hv : p.2 ∈ euclideanIntegerLattice n) :
    euclideanSpan (binaryPlane p) = span ℝ ({p.1,p.2} : Set (EuclideanSpace ℝ (Fin n))) := by
  apply le_antisymm (euclideanSpan_rationalCore_le _)
  apply span_le.mpr
  intro x hx
  have h : x ∈ euclideanIntegerLattice n := by
    rcases hx with rfl|hx
    · exact hu
    · exact (show x = _ from hx).symm ▸ hv
  exact integral_mem_euclideanSpan_core h (subset_span hx)

theorem binaryArea_rank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (h : 0 < binaryArea u v) : finrank ℝ (span ℝ ({u,v} : Set E)) = 2 := by
  have he : Set.range (![u,v] : Fin 2 → E) = ({u,v} : Set E) := by
    ext x; simp [eq_comm,or_comm]
  have hl : LinearIndependent ℝ (![u,v] : Fin 2 → E) := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    rw [binaryArea_gram]
    exact (sq_pos_of_pos h).ne'
  rw [← he,finrank_span_eq_card hl,Fintype.card_fin]

theorem binaryPlane_rank {p : PlanePair n}
    (hu : p.1 ∈ euclideanIntegerLattice n) (hv : p.2 ∈ euclideanIntegerLattice n)
    (h : 0 < binaryArea p.1 p.2) : finrank ℚ (binaryPlane p) = 2 := by
  rw [← euclideanSpan_finrank,binaryPlane_span hu hv,binaryArea_rank h]

theorem binaryPlane_of_mem {p : PlanePair n} (W : RationalPlane n)
    (hu : p.1 ∈ euclideanSpan W.val) (hv : p.2 ∈ euclideanSpan W.val)
    (h : 0 < binaryArea p.1 p.2) : binaryPlane p = W.val := by
  have he : span ℝ ({p.1,p.2} : Set (EuclideanSpace ℝ (Fin n))) = euclideanSpan W.val := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      exact Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
    · rw [binaryArea_rank h, euclideanSpan_finrank,W.property]
  unfold binaryPlane
  rw [he]
  ext x
  exact euclideanRat_mem_iff _ _

def planeSection (W : RationalPlane n) :=
  euclideanIntegerLattice n ⊓ (euclideanSpan W.val).restrictScalars ℤ

theorem primitive_pair_exists (W : RationalPlane n) :
    ∃ p : PlanePair n, BinaryReduced p.1 p.2 ∧ binarySpan p = planeSection W ∧
      binaryArea p.1 p.2 = rationalHeight W.val := by
  let V := euclideanSpan W.val
  have hd : finrank ℝ V = 2 := (euclideanSpan_finrank _).trans W.property
  obtain ⟨x,y,h,he⟩ := exists_binary_reduced (euclideanSection W.val)
    (euclideanSection_span _) hd
  refine ⟨(x.val,y.val),⟨fun hz => h.nz (Subtype.ext hz),h.strip,h.length⟩,?_,
    binaryArea_covolume _ hd he⟩
  let f := V.subtype.restrictScalars ℤ
  have hh := congrArg (Submodule.map f) he
  rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton] at hh
  apply hh.trans
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht,t.property⟩
  · rintro ⟨hz,hz'⟩
    exact ⟨⟨z,hz'⟩,hz,rfl⟩

def primitivePair (W : RationalPlane n) := (primitive_pair_exists W).choose

theorem primitivePair_spec (W : RationalPlane n) :
    BinaryReduced (primitivePair W).1 (primitivePair W).2 ∧
      binarySpan (primitivePair W) = planeSection W ∧
      binaryArea (primitivePair W).1 (primitivePair W).2 = rationalHeight W.val :=
  (primitive_pair_exists W).choose_spec

end
end Matrices
