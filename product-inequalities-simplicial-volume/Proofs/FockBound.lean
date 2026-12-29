module

public import Proofs.FockRestrict

@[expose] public section

namespace ProductVolume.Singular

open Finset Chain
noncomputable section

variable {K : Family} {k r : ℕ}

def oddProd (r : ℕ) := ∏ i ∈ range r, (2*i+1:ℝ)
def squareConstant (k : ℕ) := (2*k+1:ℝ)*((2*k-1:ℝ)/3)^k / (oddProd k)^2

theorem aug_cost (z : K.obj (2*k+1)) :
    Fock.dot (restrict (aug K) z) (restrict (aug K) z) = 2*k+1 := by
  simp [Fock.dot,restrict,aug_basis,mass]

theorem term_bound {f : ℕ → Co K 3} (h : ∀ i < r, Closed (f i))
    (b : ∀ i < r, BoundedBy (f i) 1) (hr : r ≤ k) (z : K.obj (2*k+1)) :
    (r.factorial:ℝ) * (oddProd r)^2 *
      Fock.dot (restrict (folded f r) z) (restrict (folded f r) z) ≤
      k.descFactorial r * ((2*k-1:ℝ)/3)^r * (2*k+1:ℝ) := by
  induction r with
  | zero => simp [folded,oddProd,aug_cost]
  | succ r ih =>
    have H (i : ℕ) (hi : i < r) := h i (by omega)
    have I := ih H (fun i hi => b i (by omega)) (by omega)
    have P := restrict_closed (folded_closed h) z
    rw [folded] at P
    erw [restrict_prepend] at P
    have B := Fock.normalized_step (Fintype.card_fin (2*k+1)) (show r < k from hr)
      (restrict_closed (alt_closed _ (h r (by omega))) z) (restrict_alternating _ _)
      (fun x => alt_bound _ (b r (by omega)) (K.res z x)) (folded_alt f r z)
      (restrict_closed (folded_closed H) z) P
    have E : oddProd (r+1) = oddProd r * (2*r+1:ℝ) := prod_range_succ _ _
    rw [folded,E,Nat.descFactorial_succ,Nat.factorial_succ,pow_succ _ r,
      Nat.cast_mul,Nat.cast_succ,Nat.cast_mul,Nat.cast_sub (by omega)]
    erw [restrict_prepend]
    have hr' : 0 ≤ (k:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast (show r ≤ k by omega))
    have ht : 0 ≤ (2*k-1:ℝ)/3 := by
      have K' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith
    have d := mul_le_mul_of_nonneg_left B
      (show 0 ≤ (r.factorial:ℝ) * (oddProd r)^2 by positivity)
    have q := mul_le_mul_of_nonneg_left I (show 0 ≤ (k-r:ℝ)*((2*k-1:ℝ)/3) by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*((r:ℝ)+1) by positivity)
    linarith only [d,mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ 4*((r:ℝ)+1) by positivity)]

theorem folded_bound {f : ℕ → Co K 3} (h : ∀ i < k, Closed (f i))
    (b : ∀ i < k, BoundedBy (f i) 1) (z : K.obj (2*k+1)) :
    (folded f k (basis z))^2 ≤ squareConstant k := by
  have B := term_bound h b le_rfl z
  rw [Fock.top_energy (folded_alt f k z),restrict,K.identity,Nat.descFactorial_self] at B
  have q : 0 < oddProd k := prod_pos fun i _ => by positivity
  rw [squareConstant,le_div_iff₀ (sq_pos_of_pos q)]
  apply le_of_mul_le_mul_left _ (show 0 < (k.factorial:ℝ) by exact_mod_cast Nat.factorial_pos k)
  linarith

end
end ProductVolume.Singular
