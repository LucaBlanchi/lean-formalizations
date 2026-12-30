module
public import Proofs.Rank
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
noncomputable section
namespace BSStability
open Equiv Finset Matrix Unitary
open scoped ComplexOrder Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Singular values, in the order of the chosen eigenbasis of the Gram matrix. -/
def sv (M : Matrix X X ℂ) (i : X) :=
  Real.sqrt ((posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i)

/-- Normalized Schatten p-distance. -/
def schatten (p : ℝ) (A B : unitary (Matrix X X ℂ)) : ℝ :=
  ((∑ i, (sv (A.val - B.val) i) ^ p) / Fintype.card X) ^ (1 / p)

omit [DecidableEq X] in
lemma gramDiag (M : Matrix X X ℂ) (i : X) :
    (Mᴴ*M) i i = ((∑ j, ‖M j i‖ ^ 2 : ℝ) : ℂ) := by
  simp [Matrix.mul_apply,Complex.conj_mul',Complex.ofReal_sum]

lemma colSum (U : unitary (Matrix X X ℂ)) (i : X) : ∑ j, ‖U.val j i‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [← gramDiag,← star_eq_conjTranspose,Unitary.coe_star_mul_self]
  simp

lemma gramDiagBasis (M : Matrix X X ℂ) (i : X) (U : unitary (Matrix X X ℂ)) :
    let V := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary
    ∑ j, ‖(U.val * M * V.val) j i‖ ^ 2 = sv M i ^ 2 := by
  let h := posSemidef_conjTranspose_mul_self M
  let V := h.isHermitian.eigenvectorUnitary
  have hd := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hd
  change star V.val * (Mᴴ * M) * V.val = _ at hd
  dsimp only
  apply Complex.ofReal_injective
  rw [← gramDiag,sv,Real.sq_sqrt (h.eigenvalues_nonneg i)]
  change ((U.val * M * V.val)ᴴ * (U.val * M * V.val)) i i = _
  rw [conjTranspose_mul,conjTranspose_mul,← star_eq_conjTranspose U.val,
    ← star_eq_conjTranspose V.val]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (star U.val) U.val,
    Unitary.coe_star_mul_self,Matrix.one_mul]
  rw [← Matrix.mul_assoc Mᴴ M,← Matrix.mul_assoc,hd,diagonal_apply_eq]
  rfl

lemma svBound (A B : unitary (Matrix X X ℂ)) (i : X) :
    sv (A.val - B.val) i ≤ 2 := by
  let V := (posSemidef_conjTranspose_mul_self (A.val-B.val)).isHermitian.eigenvectorUnitary
  have he := gramDiagBasis (A.val-B.val) i 1
  simp only [OneMemClass.coe_one,Matrix.one_mul,Matrix.sub_mul] at he
  have h : sv (A.val-B.val) i ^ 2 ≤ 4 := by
    rw [← he]
    calc
      _ ≤ ∑ j, (2 * ‖(A*V).val j i‖ ^ 2 + 2 * ‖(B*V).val j i‖ ^ 2) := by
        apply sum_le_sum
        intro j _
        change ‖(A*V).val j i - (B*V).val j i‖ ^ 2 ≤ _
        have hh := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le ((A*V).val j i) ((B*V).val j i)) 2
        nlinarith [sq_nonneg (‖(A*V).val j i‖ - ‖(B*V).val j i‖)]
      _ = 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum,colSum,colSum];norm_num
  nlinarith

lemma traceLE (M : Matrix X X ℂ) (U : unitary (Matrix X X ℂ)) :
    ‖(U.val * M).trace‖ ≤ ∑ i, sv M i := by
  let V := (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary
  let W := star V * U
  have eq : (W.val * M * V.val).trace = (U.val * M).trace := by
    rw [trace_mul_comm]
    change (V.val * (star V.val * U.val * M)).trace = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,V.property.2,Matrix.one_mul]
  rw [← eq,Matrix.trace]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  have t := single_le_sum (f := fun j => ‖(W.val * M * V.val) j i‖ ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  have he : ∑ j, ‖(W.val * M * V.val) j i‖ ^ 2 = sv M i ^ 2 := gramDiagBasis M i W
  rw [he] at t
  change ‖(W.val * M * V.val) i i‖ ≤ _
  have h : 0 ≤ sv M i := Real.sqrt_nonneg _
  nlinarith

lemma meanLE [Nonempty X] (p : ℝ) (hp : 1 ≤ p) (A B : unitary (Matrix X X ℂ)) :
    (∑ i, sv (A.val-B.val) i) / Fintype.card X ≤ schatten p A B := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have a := Real.arith_mean_le_rpow_mean univ (fun _ : X => (Fintype.card X : ℝ)⁻¹)
    (sv (A.val-B.val)) (by intros;positivity) (by simp [h]) (fun _ _ => Real.sqrt_nonneg _) hp
  simpa only [schatten,← mul_sum,div_eq_inv_mul] using a

lemma lpRank (p : ℝ) (hp : 1 ≤ p) (A B : unitary (Matrix X X ℂ)) :
    ∑ i, sv (A.val-B.val) i ^ p ≤ ((A.val-B.val).rank:ℝ) * 2 ^ p := by
  let M := A.val-B.val
  let E := (posSemidef_conjTranspose_mul_self M).isHermitian
  let S := univ.filter (fun i => E.eigenvalues i ≠ 0)
  have he : S.card ≤ M.rank := by
    have le := Matrix.rank_mul_le_right Mᴴ M
    rw [E.rank_eq_card_non_zero_eigs] at le
    simpa only [S,Fintype.card_subtype] using le
  have hp0 : 0 < p := by linarith
  calc
    _ = ∑ i ∈ S, sv M i ^ p := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hn
      have ez : E.eigenvalues i = 0 := by simpa [S] using hn
      unfold sv
      change Real.sqrt (E.eigenvalues i) ^ p = _
      rw [ez,Real.sqrt_zero,Real.zero_rpow hp0.ne']
    _ ≤ ∑ _i ∈ S, (2:ℝ)^p := sum_le_sum fun i _ =>
      Real.rpow_le_rpow (Real.sqrt_nonneg _) (svBound A B i) hp0.le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)

def permU : Perm X →* unitary (Matrix X X ℂ) where
  toFun σ := ⟨(permRep ℂ σ).val,by
    change (σ⁻¹).permMatrix ℂ ∈ unitaryGroup X ℂ
    rw [Matrix.mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_permMatrix,
      ← permMatrix_mul,inv_mul_cancel,permMatrix_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' σ τ := Subtype.ext (by simp)

end BSStability
