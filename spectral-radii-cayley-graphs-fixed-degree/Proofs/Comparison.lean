module
public import Proofs.Count
public import Proofs.Interval

@[expose] public section
open Real Set
namespace SpectralRadii

variable {a : Bits → ℕ → ℝ} {x y : Bits} {t : ℝ}

/-- The entire forced subsequence has k letters. An assignment of these
letters may depend on the positions and one of M labels, e.g. a coordinate
and the cyclic shift of the subsequence. -/
theorem sum_forced (h : Walks a) (ht : t ∈ Icc (0:ℝ) (1/1000))
    (hxy : x ≤ y) {k M : ℕ}
    (b : ∀ l, a y l - a x l ≤ (M:ℝ) * (l.choose k : ℝ) * 65^(l-k)) :
    green a y t - green a x t ≤ M * t^k * (1/(1-65*t)^(k+1)) := by
  let f := fun l => a y l * t^l - a x l * t^l
  have sm : Summable f := (h.summable y ht).sub (h.summable x ht)
  have he : green a y t - green a x t = ∑' l, f l :=
    ((h.summable y ht).tsum_sub (h.summable x ht)).symm
  have hz : ∑ l ∈ Finset.range k, f l = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have H := b l
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hl)] at H
    simp at H
    simp [f, H.antisymm (h.mono x y hxy l)]
  have hs : ‖65*t‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) ht.1)]
    linarith [ht.2]
  have major := (hasSum_choose_mul_geometric_of_norm_lt_one k hs).mul_left ((M:ℝ)*t^k)
  rw [he, ← sm.sum_add_tsum_nat_add k, hz, zero_add, ← major.tsum_eq]
  refine ((summable_nat_add_iff k).mpr sm).tsum_le_tsum ?_ major.summable
  intro l
  dsimp [f]
  rw [← sub_mul]
  refine (mul_le_mul_of_nonneg_right (b (l+k)) (pow_nonneg ht.1 _)).trans ?_
  rw [Nat.add_sub_cancel,pow_add,mul_pow]
  exact le_of_eq (by ring)

theorem normalize_forced (ht : t ∈ Icc (0:ℝ) (1/1000)) (n : ℕ) :
    ((65*(4*n+4):ℕ):ℝ) * t^(4*n+4) * (1/(1-65*t)^(4*n+4+1)) ≤
      20000 * t^(4*n+4) * (11/10:ℝ)^(4*n) := by
  let k := 4*n+4
  have ht0 := ht.1
  have hd : 0 < 1-65*t := by linarith [ht.2]
  have h1 : (k : ℝ) ≤ 100 * (1 + 1/100:ℝ)^k := by
    linarith [one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100) k]
  have h2 : (1 + 1/100:ℝ)/(1-65*t) ≤ 11/10 := by
    rw [div_le_iff₀ hd]; linarith [ht.2]
  have h3 : 1/(1-65*t) ≤ 2 := by rw [div_le_iff₀ hd]; linarith [ht.2]
  change ((65*k:ℕ):ℝ) * t^k * (1/(1-65*t)^(k+1)) ≤ _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 65*(100 * (1 + 1/100:ℝ)^k) * t^k * (1/(1-65*t)^(k+1)) := by gcongr
    _ = 6500 * t^k * ((1+1/100)/(1-65*t))^k * (1/(1-65*t)) := by
      rw [div_pow,pow_succ]; field_simp; ring
    _ ≤ 6500 * t^k * (11/10:ℝ)^k * 2 := by gcongr
    _ ≤ _ := by
      change 6500 * t^k * (11/10:ℝ)^(4*n+4) * 2 ≤ 20000 * t^k * _
      rw [pow_add (11/10:ℝ) (4*n) 4]
      linarith [show 0 ≤ t^k * (11/10:ℝ)^(4*n) by positivity]

theorem sum_witnesses (h : Walks a) (ht : t ∈ Icc (0:ℝ) (1/1000))
    (hxy : x ≤ y) {k : ℕ} {m : ℝ} (hb : m ≤ a y k - a x k) :
    m*t^k ≤ green a y t - green a x t := by
  unfold green
  rw [← (h.summable y ht).tsum_sub (h.summable x ht)]
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg ht.1 _)).trans ?_
  rw [sub_mul]
  exact ((h.summable y ht).sub (h.summable x ht)).le_tsum k
    fun l _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_right (h.mono x y hxy l) (pow_nonneg ht.1 _))

end SpectralRadii
