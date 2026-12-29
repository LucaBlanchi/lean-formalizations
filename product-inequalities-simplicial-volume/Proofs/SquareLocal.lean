module

public import Proofs.Alexander
public import Proofs.Pfaffian

@[expose] public section

namespace ProductVolume.Singular

open Equiv Finset Chain Square
noncomputable section

variable {K : Family} {f : Co K 3} {n : ℕ}

def tri (f : Co K 3) (z : K.obj n) (i j k : Fin n) : ℝ :=
  alternating f (basis (K.res z ![i,j,k]))

theorem tri_skew (z : K.obj n) (i j k : Fin n) : tri f z i j k = -tri f z i k j := by
  have H := eval_swap f (K.res z ![i,k,j]) 1 2 (by decide)
  rw [K.compose,show ![i,k,j] ∘ ⇑(swap 1 2) = ![i,j,k] by funext a;fin_cases a <;> rfl] at H
  exact H

theorem tri_cycle (z : K.obj n) (i j k : Fin n) : tri f z i j k = tri f z k i j := by
  have H := eval_swap f (K.res z ![k,i,j]) 0 1 (by decide)
  rw [K.compose,show ![k,i,j] ∘ ⇑(swap 0 1) = ![i,k,j] by funext a;fin_cases a <;> rfl] at H
  rw [tri_skew z i j k]
  exact neg_eq_iff_eq_neg.mpr H

theorem tri_triangle (hf : Closed f) (z : K.obj n) (o i j k : Fin n) :
    tri f z o i j + tri f z o j k - tri f z o i k = tri f z i j k := by
  have H := alt_closed _ hf (basis (K.res z ![o,i,j,k]))
  rw [bd_basis,map_sum,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_succ,Fin.sum_univ_one] at H
  simp only [map_smul,smul_eq_mul,K.compose] at H
  erw [show ![o,i,j,k] ∘ (0 : Fin 4).succAbove = ![i,j,k] by funext a;fin_cases a <;> rfl,
    show ![o,i,j,k] ∘ (1 : Fin 4).succAbove = ![o,j,k] by funext a;fin_cases a <;> rfl,
    show ![o,i,j,k] ∘ (2 : Fin 4).succAbove = ![o,i,k] by funext a;fin_cases a <;> rfl,
    show ![o,i,j,k] ∘ (3 : Fin 4).succAbove = ![o,i,j] by funext a;fin_cases a <;> rfl] at H
  change (-1:ℝ)^0 * tri f z i j k +
    ((-1:ℝ)^1 * tri f z o j k +
    ((-1:ℝ)^2 * tri f z o i k + (-1:ℝ)^3 * tri f z o i j)) = 0 at H
  linarith

theorem tri_admissible (hf : Closed f) (hb : BoundedBy f 1) (z : K.obj n) (o : Fin n) :
    Admissible (tri f z o) where
  skew := tri_skew _ _
  unit _ _ := alt_bound _ hb _
  tri _ _ _ := by rw [tri_triangle hf]; exact alt_bound _ hb _

end
end ProductVolume.Singular
