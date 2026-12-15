module

public import Matrices.PrescribedInputs
public import Matrices.PrescribedIndexBound

@[expose] public section

namespace Matrices.Prescribed.Factors
open Polynomial Matrix
noncomputable section
set_option maxHeartbeats 1300000
variable {n r : ℕ} (F : Factors n r) (w : Columns n r)
  {T : ℝ}

theorem input_factor_dvd (a : F.Inputs w T) (i : Fin r) : F.p i ∣ a.val.charpoly := by
  rw [(F.inputs_prop w T a).2.1,Factors.poly]
  exact (dvd_pow_self _ (F.pos i).ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

def inputDegreeBudget (n : ℕ) := 2*n + 2*(2*n*n)

theorem input_index (a : F.Inputs w T) (i : Fin r) (hT : 2*n+2 ≤ T) :
    (orderIndex (F.p i) : ℝ) ≤ T^(inputDegreeBudget n) := by
  let : Fact (Irreducible (F.p i)) := ⟨F.irred i⟩
  have ht : 1 ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine (index_bound (F.monic i) (F.integral i) (F.inputs_prop w T a).1
    (F.input_factor_dvd w a i) ht).trans ?_
  have h : (2*n+1 : ℝ)*T ≤ T^2 := by rw [sq];gcongr;linarith
  refine (pow_le_pow_left₀ (by positivity) h (2*n*n)).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht (Nat.le_add_left _ _)

theorem input_coefficients (a : F.Inputs w T) (i : Fin r) (hT : 2*n+2 ≤ T) :
    ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = F.p i ∧ Q.natDegree ≤ n ∧
      ∀ k,|(Q.coeff k : ℝ)| ≤ T^(inputDegreeBudget n) := by
  have ht : 1 ≤ T := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  choose z hz hb using (F.inputs_prop w T a).1.1
  let M := Matrix.of z
  have hM : ∀ i j,|(M i j:ℝ)| ≤ T := hb
  have he : a.val = M.map (Int.castRingHom ℚ) := by ext i j; exact hz i j
  have hd := F.input_factor_dvd w a i
  rw [he] at hd
  obtain ⟨Q,hQ,hdiv,hmap,_⟩ := rational_charpoly_factor_integral (F.monic i) hd
  have hl : Q.natDegree ≤ n := by
    simpa using natDegree_le_of_dvd hdiv M.charpoly_monic.ne_zero
  refine ⟨Q,hmap,hl,fun k => ?_⟩
  refine (factor_coefficient_bound (by positivity) hM hQ hdiv k).trans ?_
  have h : 2 * max 1 (n:ℝ) ≤ T := by
    rcases max_choice 1 (n:ℝ) with h|h <;> rw [h] <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n)
    (by positivity : 0 ≤ T ^ (Q.natDegree-k))).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ ht
  unfold inputDegreeBudget
  omega

end
end Matrices.Prescribed.Factors
