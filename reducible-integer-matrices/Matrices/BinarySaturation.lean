module

public import Matrices.BinaryPlane
public import Matrices.BinaryIndex

@[expose] public section


namespace Matrices
open Submodule Module
noncomputable section
variable {n : ℕ}

abbrev PlaneLattice (n : ℕ) := Submodule ℤ (EuclideanSpace ℝ (Fin n))

def latticePlane (L : PlaneLattice n) := rationalCore (span ℝ (L : Set (EuclideanSpace ℝ (Fin n))))

theorem latticePlane_binarySpan (p : PlanePair n) : latticePlane (binarySpan p) = binaryPlane p := by
  rw [latticePlane,binarySpan,span_span_of_tower]
  rfl

open scoped Classical in
def binaryLattices (n : ℕ) (X : ℝ) : Finset (PlaneLattice n) := (binaryPairs n X).image binarySpan

theorem mem_binaryLattices_of_basis {p : PlanePair n} {X : ℝ}
    (hu : p.1 ∈ euclideanIntegerLattice n) (hv : p.2 ∈ euclideanIntegerLattice n)
    (hp : 0 < binaryArea p.1 p.2) (hx : binaryArea p.1 p.2 ≤ X) :
    binarySpan p ∈ binaryLattices n X := by
  classical
  have hs : binarySpan p ≤ euclideanIntegerLattice n :=
    span_le.mpr (Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))
  have hd : finrank ℝ (span ℝ ((binarySpan p) : Set (EuclideanSpace ℝ (Fin n)))) = 2 := by
    rw [binarySpan,span_span_of_tower,binaryArea_rank hp]
  have hdis : IsDiscrete ((euclideanIntegerLattice n) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [SetLike.isDiscrete_iff_discreteTopology]
    infer_instance
  have : DiscreteTopology (binarySpan p) := SetLike.isDiscrete_iff_discreteTopology.mp (hdis.mono hs)
  obtain ⟨q,hq,he⟩ := exists_binary_basis (binarySpan p) hd
  refine Finset.mem_image.mpr ⟨q,mem_binaryPairs.mpr ⟨?_,?_,hq,?_⟩,he⟩
  · apply hs
    rw [← he]
    exact subset_span (by simp)
  · apply hs
    rw [← he]
    exact subset_span (by simp)
  · exact (binaryArea_eq_of_span hq.area_pos he).le.trans hx

def hermitePair (W : RationalPlane n) (a b : ℕ) (c : Fin a) : PlanePair n :=
  ((a:ℤ) • (primitivePair W).1, (c.val:ℤ) • (primitivePair W).1 + (b:ℤ) • (primitivePair W).2)

theorem hermitePair_area (W : RationalPlane n) (a b : ℕ) (c : Fin a) :
    binaryArea (hermitePair W a b c).1 (hermitePair W a b c).2 =
      (a:ℝ)*b * rationalHeight W.val := by
  unfold hermitePair
  rw [hermite_area,(primitivePair_spec W).2.2]

theorem hermitePair_mem (W : RationalPlane n) (a b : ℕ) (c : Fin a) :
    (hermitePair W a b c).1 ∈ planeSection W ∧ (hermitePair W a b c).2 ∈ planeSection W := by
  have hu : (primitivePair W).1 ∈ planeSection W := by
    rw [← (primitivePair_spec W).2.1]
    exact subset_span (by simp)
  have hv : (primitivePair W).2 ∈ planeSection W := by
    rw [← (primitivePair_spec W).2.1]
    exact subset_span (by simp)
  exact ⟨smul_mem _ _ hu,add_mem (smul_mem _ _ hu) (smul_mem _ _ hv)⟩

theorem hermitePair_plane (W : RationalPlane n) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : Fin a) :
    latticePlane (binarySpan (hermitePair W a b c)) = W.val := by
  rw [latticePlane_binarySpan]
  have hp := rationalHeight_pos W.val
  exact binaryPlane_of_mem W (hermitePair_mem W a b c).1.2 (hermitePair_mem W a b c).2.2
    (by rw [hermitePair_area]; positivity)

theorem hermitePair_mem_iff (W : RationalPlane n) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (c : Fin a) (X : ℝ) : binarySpan (hermitePair W a b c) ∈ binaryLattices n X ↔
      rationalHeight W.val ≤ X / ((a:ℝ)*b) := by
  classical
  rw [le_div_iff₀ (by positivity),mul_comm,← hermitePair_area W a b c]
  have hp : 0 < binaryArea (hermitePair W a b c).1 (hermitePair W a b c).2 := by
    have := rationalHeight_pos W.val
    rw [hermitePair_area]
    positivity
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
    exact (binaryArea_eq_of_span hp he.symm).le.trans (mem_binaryPairs.mp hq).2.2.2
  · exact mem_binaryLattices_of_basis (hermitePair_mem W a b c).1.1 (hermitePair_mem W a b c).2.1 hp

theorem binaryLattices_exhaust {L : PlaneLattice n} {X : ℝ} (h : L ∈ binaryLattices n X) :
    ∃ (W : RationalPlane n) (a b : ℕ), 0 < a ∧ 0 < b ∧ ∃ c : Fin a,
      L = binarySpan (hermitePair W a b c) := by
  classical
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hu,hv,hr,_⟩ := mem_binaryPairs.mp hp
  let W : RationalPlane n := ⟨_,binaryPlane_rank hu hv hr.area_pos⟩
  have hx : p.1 ∈ binarySpan (primitivePair W) := by
    rw [(primitivePair_spec W).2.1]
    refine ⟨hu,?_⟩
    change p.1 ∈ euclideanSpan (binaryPlane p)
    rw [binaryPlane_span hu hv]
    exact subset_span (by simp)
  have hy : p.2 ∈ binarySpan (primitivePair W) := by
    rw [(primitivePair_spec W).2.1]
    refine ⟨hv,?_⟩
    change p.2 ∈ euclideanSpan (binaryPlane p)
    rw [binaryPlane_span hu hv]
    exact subset_span (by simp)
  exact ⟨W,hermite_exists_of_area _ _ hr.area_pos hx hy⟩

end
end Matrices
