module

public import Matrices.AlternatingBasis
public import Matrices.AlternatingRank
public import Matrices.QuarticBox

@[expose] public section

namespace Matrices
open Matrix Module Submodule
noncomputable section

variable {n r : ℕ}

def alternatingSupport (A : IntSquare n) : Submodule ℚ (Fin n → ℚ) :=
  span ℚ (Set.range (A.map (Int.castRingHom ℚ)).col)

theorem alternatingSupport_dim (A : IntSquare n) :
    finrank ℚ (alternatingSupport A) = (A.map (Int.castRingHom ℚ)).rank :=
  (Matrix.rank_eq_finrank_span_cols _).symm

theorem AlternatingMatrix.rational {A : IntSquare n} (ha : AlternatingMatrix A) :
    (A.map (Int.castRingHom ℚ))ᵀ = -(A.map (Int.castRingHom ℚ)) := by
  ext i j
  simp only [transpose_apply, Matrix.map_apply, Matrix.neg_apply]
  rw [ha j i,map_neg]

theorem alternating_factor {A : IntSquare n} (ha : AlternatingMatrix A)
    (hr : finrank ℚ (alternatingSupport A) = r)
    (b : AlternatingBasis (alternatingSupport A) r)
    {T : ℝ} (ht : 0 ≤ T) (hA : IntEntryBound T A) :
    ∃ Z : IntSquare r, AlternatingMatrix Z ∧ Z.det ≠ 0 ∧ A = b.B * Z * b.Bᵀ ∧
      ∀ i j, |(Z i j : ℝ)| * (b.L i * b.L j) ≤ alternatingLoss n r ^ 2 * T := by
  rw [alternatingSupport_dim] at hr
  choose c hc hcb using fun j => b.lift (A.col j)
    (subset_span (Set.mem_range_self (f := (A.map (Int.castRingHom ℚ)).col) j))
  let C := (Matrix.of c)ᵀ
  have he : b.B * C = A := by
    ext i j
    exact congrFun (hc j) i
  have heQ : b.B.map (Int.castRingHom ℚ) * C.map (Int.castRingHom ℚ) =
      A.map (Int.castRingHom ℚ) := by rw [← Matrix.map_mul,he]
  have hs : span ℚ (Set.range (C.map (Int.castRingHom ℚ))ᵀ.col) = alternatingSupport A := by
    unfold alternatingSupport
    rw [← heQ]
    exact alternating_row_span _ _ (by rw [heQ]; exact ha.rational) (by rwa [heQ])
  have hm (i) : castRatVec (Fin n) (Cᵀ.col i) ∈ alternatingSupport A := by
    rw [← hs]
    exact subset_span (Set.mem_range_self (f := (C.map (Int.castRingHom ℚ))ᵀ.col) i)
  choose z hz hzb using fun i => b.lift (Cᵀ.col i) (hm i)
  let Z := Matrix.of z
  have hC : b.B * Zᵀ = Cᵀ := by
    ext i j
    exact congrFun (hz j) i
  have hC' : Z * b.Bᵀ = C := by
    have hh := congrArg Matrix.transpose hC
    rwa [transpose_mul,transpose_transpose,transpose_transpose] at hh
  have hf : b.B * Z * b.Bᵀ = A := by rw [Matrix.mul_assoc,hC',he]
  have hfQ : b.B.map (Int.castRingHom ℚ) * Z.map (Int.castRingHom ℚ) *
      (b.B.map (Int.castRingHom ℚ))ᵀ = A.map (Int.castRingHom ℚ) := by
    rw [← Matrix.map_mul]
    exact (Matrix.map_mul (L := b.B * Z) (M := b.Bᵀ) (f := Int.castRingHom ℚ)).symm.trans
      (congrArg (fun M => Matrix.map M (Int.castRingHom ℚ)) hf)
  have hsk := ha.rational
  rw [← hfQ] at hr hsk
  obtain ⟨hza,hzd⟩ := alternating_restrict hsk hr
  refine ⟨Z,?_,?_,hf.symm,?_⟩
  · intro i j
    have hh := congrArg (fun M => M j i) hza
    change (Z i j : ℚ) = -(Z j i : ℚ) at hh
    exact_mod_cast hh
  · intro hez
    apply hzd
    change ((Int.castRingHom ℚ).mapMatrix Z).det = 0
    rw [← RingHom.map_det,hez,map_zero]
  · intro i j
    have hpos : 0 < b.L i := zero_lt_one.trans_le (b.low i)
    have hR := alternatingLoss_nonneg n r
    have hbd (k) : |(Cᵀ.col i k : ℝ)| ≤ alternatingLoss n r * T / b.L i :=
      (le_div_iff₀ hpos).mpr (hcb k T ht (fun j => hA j k) i)
    have hh := hzb i _ (by positivity) hbd j
    change |(Z i j : ℝ)| * b.L j ≤ _ at hh
    rw [← mul_div_assoc,le_div_iff₀ hpos] at hh
    convert hh using 1 <;> ring

theorem alternating_factor_even {A : IntSquare n} (ha : AlternatingMatrix A)
    (hd : A.det ≠ 0) : Even n := by
  have he : Aᵀ = -A := by ext i j; exact ha j i
  by_contra hn
  have ho : Odd n := Nat.not_even_iff_odd.mp hn
  have hh := congrArg Matrix.det he
  rw [det_transpose,det_neg,Fintype.card_fin,ho.neg_one_pow] at hh
  exact hd (by linarith)

end
end Matrices
