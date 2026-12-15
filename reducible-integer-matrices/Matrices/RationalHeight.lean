module

public import Matrices.EuclideanSection
public import Matrices.FrameCovolume

@[expose] public section


namespace Matrices
open MeasureTheory Submodule Module

variable {n : ℕ} (P : Submodule ℚ (Fin n → ℚ))

/-- Height in the Euclidean metric on the rational subspace. -/
noncomputable def rationalHeight : ℝ := ZLattice.covolume (euclideanSection P)

theorem rationalHeight_pos : 0 < rationalHeight P :=
  ZLattice.covolume_pos (euclideanSection P) volume

theorem rationalHeight_eq {k : ℕ} {v w : Fin k → euclideanSpan P}
    {u : Fin k → Fin k → ℝ} (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hd : finrank ℚ P = k) (hs : span ℤ (Set.range v) = euclideanSection P) :
    rationalHeight P = ∏ i, ‖w i‖ :=
  h.covolume_eq hv ((euclideanSpan_finrank P).trans hd) hs

@[simp] theorem rationalHeight_bot : rationalHeight (⊥ : Submodule ℚ (Fin n → ℚ)) = 1 := by
  obtain ⟨v,w,u,h,hv,hs⟩ := euclideanSection_reduced (⊥ : Submodule ℚ (Fin n → ℚ))
  rw [rationalHeight_eq _ h hv rfl hs]
  apply Finset.prod_eq_one
  intro i _
  exact False.elim (by simpa using i.isLt)

theorem realIntegerLattice_covolume (n : ℕ) : ZLattice.covolume (realIntegerLattice n) = 1 := by
  unfold realIntegerLattice
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin n)) volume),
    ZSpan.fundamentalDomain_pi_basisFun, measureReal_def, volume_pi_pi]
  simp

@[simp] theorem euclideanSpan_top :
    euclideanSpan (⊤ : Submodule ℚ (Fin n → ℚ)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [euclideanSpan_finrank, finrank_top]
  simp

@[simp] theorem rationalHeight_top : rationalHeight (⊤ : Submodule ℚ (Fin n → ℚ)) = 1 := by
  let e := LinearIsometryEquiv.ofTop (EuclideanSpace ℝ (Fin n))
    (euclideanSpan (⊤ : Submodule ℚ (Fin n → ℚ))) euclideanSpan_top
  let g := e.toContinuousLinearEquiv.trans (euclideanCoordinates n)
  have hg : MeasurePreserving g volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp e.measurePreserving
  let _ : IsZLattice ℝ (realIntegerLattice n) := by unfold realIntegerLattice; infer_instance
  exact (ZLattice.covolume_comap (realIntegerLattice n) volume volume hg).trans
    (realIntegerLattice_covolume n)

end Matrices
