module

public import Matrices.FlagEntryQR
public import Matrices.FlagQRChart
public import Matrices.MatrixEuclideanEquiv

@[expose] public section

namespace Matrices
open Matrix Real Finset
noncomputable section

theorem finite_gap_spread {k : ℕ} (t : Fin (k+1) → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ i : Fin k, |t i.succ - t i.castSucc| ≤ a) (i j : Fin (k+1)) :
    t i - t j ≤ 2*k*a := by
  have hh (s : Fin (k+1)) : |t s - t 0| ≤ s.val*a := by
    induction s using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [show t i.succ-t 0 = (t i.succ-t i.castSucc)+(t i.castSucc-t 0) by ring]
      apply (abs_add_le _ _).trans
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one,Fin.val_castSucc] at *
      linarith [ht i]
  have hb (s : Fin (k+1)) := (hh s).trans (mul_le_mul_of_nonneg_right
    (show (s.val:ℝ) ≤ k by exact_mod_cast Nat.le_of_lt_succ s.isLt) ha)
  linarith [(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1]

variable {r : ℕ}

theorem chart_diagonal_block {m : Fin r → ℕ} (p : FlagChartParams m)
    (hu : p.2.1 ∈ flagUnitCube m) (i j) (h : flagLevel m i = flagLevel m j) :
    |flagQRChart m p i j| ≤ flagQRChart m p i i := by
  let e := orderedBlockIndex m
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := e.surjective j
  simp only [e,flagLevel,Equiv.symm_apply_apply] at h
  subst c
  rw [flagQRChart,logUnitUpper_diag,diagonal_mul,Function.comp_apply,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_of_le_one_right (exp_pos _).le
  by_cases hb : b < d
  · have hh := orderedBlockIndex_within m hb
    let x := flagUnitX m p.2.1 p.2.2
    let w := flagJoinUpper m (p.2.1,x)
    change |qrEntry (fun _ => 1) w (e ⟨a,b⟩) (e ⟨a,d⟩)| ≤ 1
    rw [qrEntry,dite_eq_left hh]
    have he : w ⟨(e ⟨a,b⟩,e ⟨a,d⟩),hh⟩ = p.2.1 a ⟨(b,d),hb⟩ :=
      flagJoinUpper_apply m p.2.1 x (.inl ⟨a,⟨(b,d),hb⟩⟩)
    rw [he]
    exact (hu a (Set.mem_univ _) _).trans (by norm_num)
  · rcases eq_or_lt_of_le (le_of_not_gt hb) with rfl|hlt
    · simp [unitUpper,qrEntry]
    · have hlt' := orderedBlockIndex_within m hlt
      simp [unitUpper,qrEntry,e,hlt'.not_gt,hlt'.ne']

def gapSpread (n : ℕ) (a : ℝ) := exp (2*n*(a+log 2))

theorem chart_diag_comparison {d : Fin r → ℕ} (p : FlagChartParams (flagSizes d))
    {T B D a : ℝ} (ht : p.1 ∈ flagLogRegion d T B D) (ha : 0 ≤ a)
    (hg : ∀ i (j : Fin (d i)), p.1 i j.succ - p.1 i j.castSucc ≤ a)
    (i j) (h : flagLevel (flagSizes d) i = flagLevel (flagSizes d) j) :
    flagQRChart (flagSizes d) p i i ≤ gapSpread (∑ i, flagSizes d i) a *
      flagQRChart (flagSizes d) p j j := by
  let m := flagSizes d
  let e := orderedBlockIndex m
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective j
  simp only [e,m,flagLevel,Equiv.symm_apply_apply] at h
  subst x
  have h₂ := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hh : ∀ j : Fin (d u), |p.1 u j.succ - p.1 u j.castSucc| ≤ a+log 2 := by
    intro j
    exact abs_le.mpr ⟨by linarith [reduced_log_gap _ _ (ht.2.2 u j.castSucc j.succ rfl)],
      by linarith [hg u j]⟩
  have hn : d u ≤ ∑ i, flagSizes d i := (Nat.le_succ _).trans
    (Finset.single_le_sum (f := flagSizes d) (fun _ _ => Nat.zero_le _) (mem_univ u))
  have hs := finite_gap_spread (p.1 u) (by positivity) hh v y
  have hs' := mul_le_mul_of_nonneg_right (show (d u : ℝ) ≤ (∑ i, flagSizes d i : ℕ) by exact_mod_cast hn)
    (show 0 ≤ a+log 2 by positivity)
  simp only [e,m,flagQRChart,logUnitUpper_diag,flagLogsJoin_apply,gapSpread,← exp_add,exp_le_exp]
  linarith

end
end Matrices

namespace Matrices
open Matrix Module Submodule
noncomputable section

theorem unit_qr_decomp {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit G) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Qᵀ * Q = 1 ∧ G = Q * qrUpper G := by
  let d := EuclideanSpace.basisFun (Fin n) ℝ
  let b := d.toBasis.map (matrixEuclideanEquiv hu).toLinearEquiv
  have hb (j) : b j = WithLp.toLp 2 (G.col j) := by
    rw [show b j = matrixEuclideanEquiv hu (d j) by simp [b]]
    exact congrArg (WithLp.toLp 2) (matrixEuclideanEquiv_column hu j)
  let e := OrthonormalBasis.mk (qrQ_orthonormal _ b.linearIndependent)
    ((qrQ_orthonormal _ b.linearIndependent).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge
  have ht : e.toBasis.toMatrix b = qrUpper G := by
    unfold qrUpper
    rw [show (fun j => WithLp.toLp 2 (G.col j)) = ⇑b from funext fun j => (hb j).symm]
    ext i j
    rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
      show e i = qrQ b i by simp [e]]
    rfl
  refine ⟨d.toBasis.toMatrix e.toBasis,
    (mem_orthogonalGroup_iff' _ ℝ).mp (d.toMatrix_orthonormalBasis_mem_orthogonal e),?_⟩
  rw [← ht,Basis.toMatrix_mul_toMatrix]
  ext i j
  rw [Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,hb]
  simp [d]

end
end Matrices
