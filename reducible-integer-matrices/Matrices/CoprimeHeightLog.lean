module

public import Matrices.CoprimeFlagHeight
public import Matrices.HeightLogBound

@[expose] public section


namespace Matrices
open Polynomial Submodule Module Real

theorem coprime_flag_logheight {n : ℕ} {T : ℝ} {A : Matrix (Fin n) (Fin n) ℤ}
    {f g : ℚ[X]} (hT : 0 < T) (hA : ∀ i j, |(A i j : ℝ)| ≤ T)
    (hg : g.Monic) (hc : IsCoprime f g)
    (he : f*g = (A.map (Int.castRingHom ℚ)).charpoly) :
    let W := LinearMap.ker (aeval (A.map (Int.castRingHom ℚ)).toLin' f)
    log (rationalHeight W) ≤ log (flagHeightConstant n) +
      (f.natDegree*g.natDegree : ℕ)*log T := by
  have hh := (coprime_flag_height hT.le hA hg hc he).2.2
  exact height_log_le _ hT (lt_of_lt_of_le zero_lt_one (one_le_flagHeightConstant n)) hh
end Matrices
