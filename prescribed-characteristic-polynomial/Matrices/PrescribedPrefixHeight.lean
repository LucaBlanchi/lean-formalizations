module

public import Matrices.FlagEntryQR
public import Matrices.FlagEntryPattern
public import Matrices.PrescribedIntegralFlag

@[expose] public section

namespace Matrices.Prescribed
open Matrix Module Submodule
noncomputable section
set_option maxHeartbeats 1300000
variable {r : ℕ} (m : Fin r → ℕ)
    (γ : GL (Fin (∑ i,m i)) ℤ)

def qrIntegralFlag :=
  (qrUpper (integralGLMap _ γ).val).submatrix (orderedBlockIndex m) (orderedBlockIndex m)

theorem qrIntegralFlag_triangular (i j : Fin r) (h : j < i) :
    unpackBlock (qrIntegralFlag m γ) i j = 0 := by
  ext a b
  exact qrR_upper (fun l => WithLp.toLp 2 ((integralGLMap _ γ).val.col l))
    (orderedBlockIndex_between m h b a)

theorem qrIntegralFlag_det (i : Fin r) :
    |(unpackBlock (qrIntegralFlag m γ) i i).det| =
      ∏ j with flagLevel m j = i,|qrUpper (integralGLMap _ γ).val j j| := by
  have ht : (unpackBlock (qrIntegralFlag m γ) i i).IsUpperTriangular := by
    intro a b h
    exact qrR_upper (fun l => WithLp.toLp 2 ((integralGLMap _ γ).val.col l))
      (orderedBlockIndex_within m h)
  rw [Matrix.det_of_isUpperTriangular ht,Finset.abs_prod,Finset.prod_subtype (p:=fun j => flagLevel m j = i)
      (Finset.univ.filter (fun j => flagLevel m j = i)) (by simp)]
  exact (flagLevelEquiv m i).prod_comp (fun j => |qrUpper (integralGLMap _ γ).val j.val j.val|)

theorem qrIntegralFlag_ratio (W : ℕ → RatSpace (∑ i,m i))
    (had : HasFlagColumns m γ W) (i : Fin r) :
    rationalHeight (W i.val) * |(unpackBlock (qrIntegralFlag m γ) i i).det| =
      rationalHeight (W (i.val+1)) := by
  have ht (a : Fin (r+1)) : (∏ j with (flagLevel m j).val < a.val,
      |qrUpper (integralGLMap _ γ).val j j|) = rationalHeight (W a.val) :=
    unimodular_prefix_det γ (fun j => (flagLevel m j).val < a.val) (fun j k hjk hk =>
      Nat.lt_of_le_of_lt (flagLevel_mono m hjk) hk) (W a.val) (had a)
  change rationalHeight (W i.castSucc.val) * _ = rationalHeight (W i.succ.val)
  rw [← ht i.castSucc, ← ht i.succ,qrIntegralFlag_det]
  have he : (Finset.univ.filter (fun j => (flagLevel m j).val < i.succ.val)) =
      (Finset.univ.filter (fun j => (flagLevel m j).val < i.castSucc.val)) ∪
      (Finset.univ.filter (fun j => flagLevel m j = i)) := by
    ext j
    simp [Fin.ext_iff]
    omega
  rw [he,Finset.prod_union]
  rw [Finset.disjoint_left]
  intro j hj hk
  exact (Finset.mem_filter.mp hj).2.ne (congrArg Fin.val (Finset.mem_filter.mp hk).2)

end
end Matrices.Prescribed
