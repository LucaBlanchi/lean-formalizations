module

public import Matrices.SectionLogWindow

@[expose] public section


namespace Matrices
open Submodule Module Real

theorem height_log_le {m : ℕ} (W : Submodule ℚ (Fin m → ℚ)) {T K : ℝ} {a : ℕ}
    (hT : 0 < T) (hK : 0 < K) (hh : rationalHeight W ≤ K*T^a) :
    log (rationalHeight W) ≤ log K + a * log T := by
  have h := log_le_log (rationalHeight_pos W) hh
  rwa [log_mul hK.ne' (pow_pos hT _).ne', log_pow] at h

theorem section_log_polynomial {m n a : ℕ} (W : Submodule ℚ (Fin m → ℚ))
    {v w : Fin (n+1) → euclideanSpan W} {u : Fin (n+1) → Fin (n+1) → ℝ}
    (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    (hs : span ℤ (Set.range v) = euclideanSection W) {T K : ℝ}
    (hT : 0 < T) (hK : 0 < K) (hh : rationalHeight W ≤ K*T^a) (i : Fin (n+1)) :
    |log ‖w i‖| ≤ log K + a*log T + (n+1 : ℝ)*(n*log 2)  := by
  have h₁ := section_log_window W h hv hs i
  have h₂ := height_log_le W hT hK hh
  linarith
end Matrices
