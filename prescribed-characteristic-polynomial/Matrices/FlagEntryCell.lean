module

public import Matrices.FlagEntryQR
public import Matrices.EntryCell
public import Matrices.FlagChain

@[expose] public section


namespace Matrices
open Matrix Module MeasureTheory Metric
noncomputable section
variable {n r : ℕ}

theorem flagIntMatrix_injective (l : Fin n → Fin r) (γ : GL (Fin n) ℤ) :
    Function.Injective (flagIntMatrix l γ) := by
  intro z w h
  have he := congrArg (fun M => (γ⁻¹).val * M * γ.val) h
  simp only [flagIntMatrix, ← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul] at he
  simp only [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one] at he
  funext a
  simpa [entryMat,a.property] using Matrix.ext_iff.mpr he a.val.1 a.val.2

theorem flagIntMatrix_min (l : Fin n → Fin r) (γ : GL (Fin n) ℤ)
    (z : FlagEntry l → ℤ) (hz : z ≠ 0) :
    1 ≤ frob ((flagIntMatrix l γ z).map (Int.castRingHom ℝ)) := by
  have hn : flagIntMatrix l γ z ≠ 0 := by
    intro he
    apply hz
    apply flagIntMatrix_injective l γ
    have h0 : entryMat l (0 : FlagEntry l → ℤ) = 0 := by
      ext i j
      simp [entryMat]
    rw [he,flagIntMatrix,h0,mul_zero,zero_mul]
  obtain ⟨i,j,hij⟩ : ∃ i j, flagIntMatrix l γ z i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  refine le_trans ?_ (frob_entry _ i j)
  simp only [Matrix.map_apply,Int.coe_castRingHom]
  exact_mod_cast Int.one_le_abs hij

variable (m : Fin (r+1) → ℕ) (γ : GL (Fin (∑ i, m i)) ℤ)
    (W : ℕ → RatSpace (∑ i, m i)) (had : HasFlagColumns m γ W)

include had in
theorem flagEntry_chain_det :
    let R := qrUpper (integralGLMap _ γ).val
    |(flagEntryTransport (flagLevel m) R R⁻¹).det| =
      chainHeight m (fun i => W i.succ.val) := by
  intro R
  rw [flagEntryTransport_abs_det (R := R) (flagLevel_fiber m) (fun {_ _} h => qrR_upper _ h)
    (integral_qr_det γ), chainHeight]
  exact Finset.prod_congr rfl fun i _ =>
    congrArg (fun x : ℝ => x ^ (m i.castSucc + m i.succ)) (flag_prefix_det m γ W had i)

def flagEntryDimension (m : Fin (r+1) → ℕ) :=
  (∑ i, m i)^2 - ∑ a : UpperPair (r+1), m a.val.1 * m a.val.2

def flagEntrySet (v : FlagEntry (flagLevel m) → ℤ) (q : ℕ) (T : ℝ) :=
  {z : FlagEntry (flagLevel m) → ℤ |
    frob ((flagIntMatrix (flagLevel m) γ (v + q • z)).map (Int.castRingHom ℝ)) ≤ T}

include had in
theorem flagEntry_ball_lower (v : FlagEntry (flagLevel m) → ℤ) {q : ℕ} {T : ℝ}
    (hq : 0 < q) (ht : (2 * q * cellHeightCost (flagEntryDimension m))^2 ≤ T)
    (hd : chainHeight m (fun i => W i.succ.val) ≤ Real.sqrt T) :
    let d := flagEntryDimension m
    let s := flagEntrySet m γ v q T
    s.Finite ∧ (T/2)^d * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
      s.ncard * ((q:ℝ) ^ d * chainHeight m (fun i => W i.succ.val)) := by
  let R := qrUpper (integralGLMap _ γ).val
  let A := flagEntryTransport (flagLevel m) R R⁻¹
  have hdet : |LinearMap.det A.toEuclideanLin| = chainHeight m (fun i => W i.succ.val) := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
    exact flagEntry_chain_det m γ W had
  have hn := abs_ne_zero.mp (hdet.trans_ne (chainHeight_pos _ _).ne')
  let e := (A.toEuclideanLin.equivOfDetNeZero hn).toContinuousLinearEquiv
  have he (z) : ‖e (intPoint z)‖ =
      frob ((flagIntMatrix (flagLevel m) γ z).map (Int.castRingHom ℝ)) :=
    (flagIntMatrix_norm (flagLevel_mono m) γ z).symm
  have hdim : Fintype.card (FlagEntry (flagLevel m)) = flagEntryDimension m :=
    flagEntry_card (flagLevel_fiber m)
  have h := entryLattice_ball_lower e v hq (by rwa [hdim]) (hdet.trans_le hd)
    (fun z hz => (flagIntMatrix_min _ γ z hz).trans_eq (he z).symm)
  change |LinearMap.det e.toLinearMap| = _ at hdet
  dsimp only at h
  simp_rw [he] at h
  rw [hdim,hdet] at h
  exact h

end
end Matrices
