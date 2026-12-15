module

public import Matrices.LatticeCount
public import Matrices.Successive

@[expose] public section


/-! A lattice point bound uniform in the successive minima (§3). -/
namespace Matrices.ReducedFrame

open Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {v w : Fin n → E} {u : Fin n → Fin n → ℝ}

private theorem floor_step {R a c m : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hc : 0 ≤ c)
    (hm : 0 < m) (h : m ≤ c * a) :
    (⌊2 * R / a⌋₊ : ℝ) + 1 ≤ (1 + 2 * c) * max 1 (R / m) := by
  have hd : 2 * R / a ≤ (2 * c) * (R / m) := by
    rw [← mul_div_assoc, div_le_div_iff₀ ha hm]
    calc
      _ ≤ 2 * R * (c * a) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rw [add_mul, one_mul, add_comm _ (1 : ℝ)]
  exact add_le_add (le_max_left _ _) ((Nat.floor_le (by positivity)).trans
    (hd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))))

theorem count_points_minima (h : ReducedFrame v w u) (hv : LinearIndependent ℝ v)
    {R : ℝ} (hR : 0 ≤ R) (s : Finset E)
    (hs : ∀ x ∈ s, x ∈ span ℤ (Set.range v) ∧ ‖x‖ ≤ R) :
    (s.card : ℝ) ≤ (1 + 2 * (n * (2:ℝ)^n * 2^n))^n *
      ∏ i : Fin n, max 1 (R / successive (span ℤ (Set.range v)) i.val) := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (h.count_points s hs)
  rw [Nat.cast_prod] at hc
  let c := n * (2:ℝ)^n * 2^n
  have hprod : (1 + 2 * c)^n = ∏ _i : Fin n, (1 + 2 * c) := by simp
  rw [hprod, ← Finset.prod_mul_distrib]
  refine hc.trans (Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_)
  intro i _
  rw [Nat.cast_add, Nat.cast_one]
  have ha := norm_pos_iff.mpr (h.nz i)
  have hm := h.minima hv i
  exact floor_step hR ha (by unfold c; positivity) (lt_of_lt_of_le (by positivity) hm.1) hm.2

end Matrices.ReducedFrame
