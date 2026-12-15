module

public import Matrices.ChangedProjectedLog
public import Matrices.HeightLogBound

@[expose] public section


namespace Matrices
open Submodule Module Real

theorem changed_projected_log_polynomial {m n a : ℕ}
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (W : Submodule ℚ (Fin m → ℚ)) {C T K : ℝ} (hC : 1 ≤ C)
    (he : ‖e.toContinuousLinearMap‖ ≤ C) (hi : ‖e.symm.toContinuousLinearMap‖ ≤ C)
    {v w : Fin (n+1) → ((euclideanSpan W).map e.toLinearMap)ᗮ}
    {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = changedProjectedLattice e W)
    (hT : 0 < T) (hK : 0 < K) (hh : rationalHeight W ≤ K*T^a)
    (i : Fin (n+1)) :
    |log ‖w i‖| ≤ (n+1 : ℝ)*log C +
      (n+1 : ℝ)*(log K+a*log T+log C+n*log 2) := by
  have hw := changed_projected_log_window e W hC he hi h hv hs i
  have hl := height_log_le W hT hK hh
  nlinarith
end Matrices
