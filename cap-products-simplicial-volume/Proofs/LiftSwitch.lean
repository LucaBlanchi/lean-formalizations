module

public import Proofs.LiftTriangle

@[expose] public section

open scoped Simplicial InnerProductSpace
open Finset Convexity
namespace CapVolume.Projective
noncomputable section

variable {n m k : ℕ}

namespace Lift

/-- Pair of lifted triangles obtained by switching the last arc. The
first two edges are exchanged, and the remaining edge changes by a
constant sign. This forces exactly one odd obstruction. -/
theorem switch (s w : Lift n m) (i j k : Fin (m+1))
    (hf : s.edge i j = w.edge i k) (hg : s.edge i k = w.edge i j)
    (ht : ∀ t, (s.edge j k).v t = -(w.edge j k).v t)
    (hp : s.v (StdSimplex.single k) = -s.v (StdSimplex.single j)) :
    bit (s.sign i j k) + bit (w.sign i j k) = 1 := by
  have hh : s.coord (StdSimplex.single k) = (-1:ℂ) * s.coord (StdSimplex.single j) :=
    coord_scale _ _ _ _ _ (by rw [hp, neg_one_smul])
  have hs : (s.edge j k).phase ^ 2 = -1 := by
    rw [edge_phase_sq, hh, mul_div_cancel_right₀ _ (s.coord_ne _)]
  have he : s.sign i j k * w.sign i j k = -1 := by
    rw [sign, sign, ← hf, ← hg, ← phase_neg _ _ ht, ← hs]
    have h₁ := (s.edge i j).phase_ne
    have h₂ := (s.edge i k).phase_ne
    field_simp
  rw [← bit_mul (sign_sq _ _ _ _) (sign_sq _ _ _ _), he]
  norm_num [bit]

end Lift

end
end CapVolume.Projective
