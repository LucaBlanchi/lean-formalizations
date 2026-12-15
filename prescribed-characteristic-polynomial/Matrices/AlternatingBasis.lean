module

public import Matrices.AlternatingCoordinates
public import Matrices.ImageHeight
public import Matrices.HyperplaneCovolume
public import Matrices.HeightMinima

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n r : ℕ}

def alternatingLoss (n r : ℕ) : ℝ :=
  (r * (2:ℝ)^r * 2^r) * coordinateLoss r * Real.sqrt n

theorem alternatingLoss_nonneg (n r : ℕ) : 0 ≤ alternatingLoss n r := by
  have := coordinateLoss_nonneg r
  unfold alternatingLoss
  positivity

structure AlternatingBasis (P : Submodule ℚ (Fin n → ℚ)) (r : ℕ) where
  B : Matrix (Fin n) (Fin r) ℤ
  L : Fin r → ℝ
  mono : Monotone L
  low : ∀ i, 1 ≤ L i
  bound : ∀ j i, |(B j i : ℝ)| ≤ L i
  mem : ∀ i, castRatVec (Fin n) (B.col i) ∈ P
  lift : ∀ z : Fin n → ℤ, castRatVec (Fin n) z ∈ P → ∃ c : Fin r → ℤ, B *ᵥ c = z ∧
    ∀ R : ℝ, 0 ≤ R → (∀ j, |(z j : ℝ)| ≤ R) → ∀ i, |(c i : ℝ)| * L i ≤ alternatingLoss n r * R

theorem euclideanIntVector_mulVec (B : Matrix (Fin n) (Fin r) ℤ) (c : Fin r → ℤ) :
    euclideanIntVector (B *ᵥ c) = ∑ i, c i • euclideanIntVector (B.col i) := by
  ext j
  simp [euclideanIntVector_apply,Matrix.mulVec,dotProduct,Matrix.col,mul_comm]

theorem alternatingBasis_exists (P : Submodule ℚ (Fin n → ℚ)) (hd : finrank ℚ P = r) :
    Nonempty (AlternatingBasis P r) := by
  obtain ⟨v,w,u,h,hv,hs⟩ := exists_reduced_frame (euclideanSection P)
    (euclideanSection_span P) ((euclideanSpan_finrank P).trans hd)
  have hvL (i) : v i ∈ euclideanSection P := by rw [← hs]; exact subset_span (Set.mem_range_self i)
  choose b hb using fun i => mem_euclideanIntegerLattice_iff_vector.mp
    (show (v i).val ∈ euclideanIntegerLattice n from hvL i)
  let B : Matrix (Fin n) (Fin r) ℤ := Matrix.of fun j i => b i j
  let L (i : Fin r) := (r * (2:ℝ)^r) * 2^i.val * ‖w i‖
  have hL (i) : ‖v i‖ ≤ L i := by
    refine (h.norm_v_le i).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  refine ⟨B,L,?_,?_,?_,?_,?_⟩
  · intro i j hij
    unfold L
    refine (mul_le_mul_of_nonneg_left (h.norm_w_le hij) (by positivity)).trans_eq ?_
    rw [← mul_assoc, mul_assoc _ (_ ^ i.val), ← pow_add,Nat.add_sub_of_le hij]
  · intro i
    exact (section_minimum P (hvL i) (hv.ne_zero i)).trans (hL i)
  · intro j i
    change |(b i j : ℝ)| ≤ _
    rw [← euclideanIntVector_apply, hb, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (hL i)
  · intro i
    apply (rationalToReal_mem_realSpan P).mp
    change euclideanCoordinates n (euclideanIntVector (b i)) ∈ realSpan P
    rw [hb]
    exact (v i).property
  · intro z hz
    have hm : euclideanIntVector z ∈ euclideanSpan P :=
      (rationalToReal_mem_realSpan P).mpr hz
    let x : euclideanSpan P := ⟨_,hm⟩
    have hx : x ∈ span ℤ (Set.range v) := by
      rw [hs]
      exact mem_euclideanIntegerLattice_iff_vector.mpr ⟨z,rfl⟩
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun _).mp hx
    refine ⟨c,?_,?_⟩
    · have he : euclideanIntVector (B *ᵥ c) = euclideanIntVector z := by
        rw [euclideanIntVector_mulVec]
        change ∑ i, c i • euclideanIntVector (b i) = (euclideanSpan P).subtype x
        rw [← hc,map_sum]
        simp only [hb,map_zsmul,Submodule.subtype_apply]
      funext i
      exact Int.cast_injective (α := ℝ) (by rw [← euclideanIntVector_apply,← euclideanIntVector_apply,he])
    · intro R hR hzR i
      have hh := h.int_coordinate_bound c i
      rw [hc] at hh
      have hxR : ‖x‖ ≤ Real.sqrt n * R := euclideanIntVector_norm_le z hR hzR
      calc
        _ = r * (2:ℝ)^r * 2^i.val * (|(c i : ℝ)| * ‖w i‖) := by unfold L; ring
        _ ≤ r * (2:ℝ)^r * 2^r * (coordinateLoss r * (Real.sqrt n * R)) := by
          apply mul_le_mul _ (hh.trans (mul_le_mul_of_nonneg_left hxR (coordinateLoss_nonneg r)))
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) i.isLt.le) (by positivity)
        _ = _ := by unfold alternatingLoss; ring

end
end Matrices
