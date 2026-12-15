module

public import Matrices.KernelImageProduct
public import Matrices.RationalHeightLower
public import Matrices.Region

@[expose] public section

namespace Matrices.Prescribed

open Matrix Module Polynomial

theorem kernel_height_bound (n : ℕ) :
    ∃ c : ℕ, ∀ {A : Mat n} {T : ℝ} {g : ℚ[X]},2 ≤ T → InRegion .box T A →
      g.Monic → g ∣ A.charpoly →
      1 ≤ rationalHeight (LinearMap.ker (aeval A.toLin' g)) ∧
        rationalHeight (LinearMap.ker (aeval A.toLin' g)) ≤ T^c := by
  let C := ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),kernelProductConstant n k l
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨c+n^2,?_⟩
  intro A T g hT hA hg hd
  refine ⟨one_le_rationalHeight _,?_⟩
  choose z hz hb using hA.1
  let M := Matrix.of z
  have he : A = M.map (Int.castRingHom ℚ) := by ext i j; exact hz i j
  subst A
  have hl : g.natDegree ≤ n := by
    simpa using natDegree_le_of_dvd hd (Matrix.charpoly_monic _).ne_zero
  have ht : 0 ≤ T := by linarith
  obtain ⟨G,hG,hdiv,hmap,hd'⟩ := rational_charpoly_factor_integral hg hd
  have hM : ∀ i j,|(M i j:ℝ)| ≤ T := hb
  have he' := polynomial_matrix_entry_bound ht hM (le_refl G.natDegree)
    (fun i _ => factor_coefficient_bound ht hM hG hdiv i)
  have hh := image_kernel_height (aeval M G) (by positivity) he'
  let k := finrank ℚ (imageQ (aeval M G))
  have hk : k ≤ n := by simpa [k] using (imageQ (aeval M G)).finrank_le
  have hk' : kernelProductConstant n k g.natDegree ≤ C := by
    have hp (i j) : 0 ≤ kernelProductConstant n i j :=
      zero_le_one.trans (one_le_kernelProductConstant _ _ _)
    exact (Finset.single_le_sum (f := kernelProductConstant n k) (fun j _ => hp k j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans (Finset.single_le_sum
        (f := fun i => ∑ j ∈ Finset.range (n+1),kernelProductConstant n i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hp i j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hker : kernelQ (aeval M G) = LinearMap.ker (aeval (M.map (Int.castRingHom ℚ)).toLin' g) :=
    by rw [kernelQ,aeval_integer_matrix_toLin,hmap]
  rw [← hker]
  refine (le_mul_of_one_le_left (rationalHeight_pos _).le (one_le_rationalHeight _)).trans
    (hh.trans ?_)
  rw [hd',pow_add]
  have hpow : T^(g.natDegree*k) ≤ T^(n^2) := by
    rw [sq]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul hl hk)
  refine le_trans ?_ (mul_le_mul (hk'.trans (hc.le.trans (pow_le_pow_left₀ (by norm_num) hT c)))
    hpow (by positivity) (by positivity))
  rw [pow_mul]
  unfold kernelProductConstant
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [← mul_pow]
  unfold k
  exact le_of_eq (by congr 1;ring)

end Matrices.Prescribed
