module

public import Matrices.PrimitiveNormalize
public import Matrices.PrimitiveLineHeight
public import Matrices.ImageHeight
public import Matrices.IntegerHyperplane
public import Matrices.HeightMinima
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section


namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n : ℕ}

def shortSpan (s : Set (Fin n → ℤ)) := span ℚ ((castRatVec (Fin n)) '' s)

theorem shortSpan_extend (s : Set (Fin n → ℤ)) (hs : s.Finite)
    {R : ℝ} (hR : 1 ≤ R) (hb : ∀ z ∈ s,∀ i, |(z i:ℝ)| ≤ R)
    {d : ℕ} (hd : finrank ℚ (shortSpan s) ≤ d) (hd' : d ≤ n) :
    ∃ t : Set (Fin n → ℤ), t.Finite ∧ s ⊆ t ∧
      (∀ z ∈ t, ∀ i, |(z i:ℝ)| ≤ R) ∧ finrank ℚ (shortSpan t) = d := by
  induction d with
  | zero => exact ⟨s,hs,Set.Subset.rfl,hb,by omega⟩
  | succ d ih =>
    rcases hd.eq_or_lt with he|hl
    · exact ⟨s,hs,Set.Subset.rfl,hb,he⟩
    obtain ⟨t,ht,hu,hb',htd⟩ := ih (Nat.le_of_lt_succ hl) (by omega)
    have hne : ∃ i, Pi.basisFun ℚ (Fin n) i ∉ shortSpan t := by
      by_contra! h
      have hh : span ℚ (Set.range (Pi.basisFun ℚ (Fin n))) ≤ shortSpan t :=
        span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)
      rw [Basis.span_eq,top_le_iff] at hh
      rw [hh,finrank_top,finrank_pi,Fintype.card_fin] at htd
      omega
    obtain ⟨i,hi⟩ := hne
    let x : Fin n → ℤ := Pi.single i 1
    have he : castRatVec (Fin n) x = Pi.basisFun ℚ (Fin n) i := by
      funext j
      by_cases hj : i = j
      · simp [castRatVec,x,hj]
      · simp [castRatVec,x,Ne.symm hj]
    refine ⟨insert x t,ht.insert _,hu.trans (Set.subset_insert _ _),?_,?_⟩
    · rintro z (rfl|hz) j
      · by_cases hj : i = j
        · simpa [x,hj] using hR
        · simpa [x,Pi.single_apply,Ne.symm hj] using zero_le_one.trans hR
      · exact hb' _ hz j
    · rw [shortSpan,Set.image_insert_eq,span_insert,he,sup_comm]
      exact (finrank_sup_span_singleton hi).trans (congrArg (· + 1) htd)

theorem shortSpan_perpendicular {s : Set (Fin n → ℤ)} (hs : s.Finite)
    (hd : finrank ℚ (shortSpan s) < n) :
    ∃ x : Fin n → ℚ,x ≠ 0 ∧ ∀ z ∈ s,dotProduct (castRatVec (Fin n) z) x = 0 := by
  let : Fintype s := hs.fintype
  let M : Matrix s (Fin n) ℚ := Matrix.of fun z => castRatVec _ z.val
  have he : Set.range M.row = castRatVec (Fin n) '' s := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hr
  rw [Matrix.rank_eq_finrank_span_row,he,finrank_pi,Fintype.card_fin] at hr
  change finrank ℚ (shortSpan s) + _ = n at hr
  have hpos : 0 < finrank ℚ (LinearMap.ker M.mulVecLin) := by omega
  let : Nontrivial (LinearMap.ker M.mulVecLin) := Module.finrank_pos_iff.mp hpos
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker M.mulVecLin)
  exact ⟨x.val,fun h => hx (Subtype.ext h),fun z hz =>
    congrFun (LinearMap.mem_ker.mp x.property) ⟨z,hz⟩⟩

theorem shortSpan_minimum {s : Set (Fin n → ℤ)} {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ z ∈ s,∀ i, |(z i:ℝ)| ≤ R) {v : Fin n → ℤ} (hv : PrimitiveVector v)
    (hn : 2 ≤ n) (he : shortSpan s = integerHyperplane v) :
    orthogonalLastMinimum v ≤ Real.sqrt n * R ∧
      rationalHeight (integerHyperplane v) ≤ (Real.sqrt n * R)^(n-1) := by
  let P := integerHyperplane v
  obtain ⟨f,hm,hs,hi⟩ := exists_fun_fin_finrank_span_eq ℚ (castRatVec (Fin n) '' s)
  choose z hz hh using hm
  have hz' : castRatVec (Fin n) ∘ z = f := funext hh
  rw [← hz'] at hs hi
  have hs' : span ℚ (Set.range (castRatVec (Fin n) ∘ z)) = P := hs.trans he
  have hnorm (i) := euclideanIntVector_norm_le (z i) hR (hb _ (hz i))
  have hd : finrank ℚ (shortSpan s) = n-1 := he ▸ hv.hyperplane_finrank
  refine ⟨?_,?_⟩
  · let U := span ℝ {x : euclideanSpan P | x ∈ euclideanSection P ∧ ‖x‖ ≤ Real.sqrt n * R}
    let u (i) : euclideanSpan P := ⟨euclideanIntVector (z i),by
      change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realSpan P
      rw [euclideanIntVector, ContinuousLinearEquiv.apply_symm_apply]
      apply (rationalToReal_mem_realSpan P (x := castRatVec (Fin n) (z i))).mpr
      rw [← hs']
      exact subset_span (Set.mem_range_self (f := castRatVec (Fin n) ∘ z) i)⟩
    have hu : LinearIndependent ℝ u := by
      apply LinearIndependent.of_comp (euclideanSpan P).subtype
      exact (rationalToReal_linearIndependent hi).map'
        (euclideanCoordinates n).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (euclideanCoordinates n).symm.injective)
    have hsub : span ℝ (Set.range u) ≤ U := by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine subset_span ⟨?_,hnorm i⟩
      change euclideanCoordinates n (euclideanIntVector (z i)) ∈ realIntegerLattice n
      rw [euclideanIntVector,ContinuousLinearEquiv.apply_symm_apply]
      exact mem_realIntegerLattice.mpr ⟨_,rfl⟩
    unfold orthogonalLastMinimum successive
    refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨by positivity,le_trans ?_ (Submodule.finrank_mono hsub)⟩
    rw [finrank_span_eq_card hu,Fintype.card_fin]
    change n-2+1 ≤ finrank ℚ (shortSpan s)
    omega
  · convert rationalHeight_le_pow _ hi hs' hnorm using 2
    exact hd.symm

end
end Matrices

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n : ℕ}

theorem primitive_line_of_ratVec {x : Fin n → ℚ} (hx : x ≠ 0) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ integerLine v = span ℚ ({x} : Set (Fin n → ℚ)) := by
  obtain ⟨d,hd,z,hz⟩ := clear_vector_denominators x
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hn : z ≠ 0 := by
    intro he
    rw [he,map_zero] at hz
    exact (smul_ne_zero hd' hx) hz.symm
  obtain ⟨k,v,hk,hv,hz'⟩ := primitive_normalize z hn
  rw [hz',map_smul,← Int.cast_smul_eq_zsmul ℚ] at hz
  have hk' : (((k:ℤ):ℚ)) ≠ 0 := by positivity
  refine ⟨v,hv,?_⟩
  rw [integerLine,← span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hk'),hz,
    span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hd')]

theorem primitive_hyperplane_of_shortSpan {s : Set (Fin n → ℤ)} (hs : s.Finite)
    (hn : 1 ≤ n) (hd : finrank ℚ (shortSpan s) = n-1) :
    ∃ v : Fin n → ℤ,PrimitiveVector v ∧ shortSpan s = integerHyperplane v := by
  obtain ⟨x,hx,hu⟩ := shortSpan_perpendicular hs (by omega)
  obtain ⟨v,hv,hline⟩ := primitive_line_of_ratVec hx
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (show castRatVec (Fin n) v ∈ span ℚ ({x} : Set _) from
    hline ▸ (show castRatVec (Fin n) v ∈ integerLine v from mem_span_singleton_self _))
  refine ⟨v,hv,Submodule.eq_of_le_of_finrank_le ?_ (by rw [hd,hv.hyperplane_finrank])⟩
  apply span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  change dotProduct (castRatVec (Fin n) v) (castRatVec (Fin n) z) = 0
  rw [← ha,smul_dotProduct,dotProduct_comm,hu z hz,smul_zero]

end
end Matrices
