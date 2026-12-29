module

public import Proofs.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The derivative of the set of defects with nonnegative integer slack. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {n r : ℕ} {x : ℝ}

theorem scale_log (hn : 1 < n) (r : ℕ) :
    (2:ℝ) ^ (-((r:ℝ) - 1 - Real.logb 2 (lg n)) - 1) = lg n / 2^r := by
  rw [show -((r:ℝ) - 1 - Real.logb 2 (lg n)) - 1 = Real.logb 2 (lg n) - r by ring,
    Real.rpow_sub (by norm_num),Real.rpow_logb (by norm_num)
    (by norm_num) (lg_pos hn),Real.rpow_natCast]

theorem defect_lower (hn : 1 < n) : 0 ≤ defect n := by
  obtain ⟨a,ha,he⟩ := minimal (show 0 < n by omega)
  have hi : 1 ≤ length n := by
    by_contra! h
    rw [show length n = 0 by omega,ha.1] at he
    omega
  have b : lg n / 2^(length n) ≤ 1/2 := by
    calc
      _ ≤ mass a (length n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact lg_mono (by omega) (he.ge.trans (le_high le_rfl))
      _ ≤ mass a 1 := ha.mass_mono hi le_rfl
      _ = 1/2 := by unfold mass scale; rw [ha.high_one hi]; simp
  have hx := Real.logb_le_logb_of_le (b:=2) (by norm_num)
    (div_pos (lg_pos hn) (by positivity)) b
  rw [Real.logb_div (lg_pos hn).ne' (by positivity),Real.logb_pow,
    Real.logb_div one_ne_zero (by norm_num),Real.logb_one,
    Real.logb_self_eq_one (by norm_num)] at hx
  change 0 ≤ (length n:ℝ) - 1 - Real.logb 2 (lg n)
  linarith

theorem mem_padded {m : ℕ} (hn : 1 < n) (h : Reaches n r) (hm : r ≤ m) :
    (m:ℝ) - 1 - Real.logb 2 (lg n) ∈ padded := by
  refine ⟨n,hn,m-length n,?_⟩
  rw [defect, Nat.cast_sub (h.le.trans hm),lg]
  ring

theorem deletion_seq {f : ℕ → ℝ} (hf : ∀ i, f i ∈ padded \ {x})
    (ht : Tendsto f atTop (𝓝 x)) : x-1 ∈ padded ∧ ∃ i, f i ≤ x := by
  have rep (i : ℕ) : ∃ a r, Chain a r ∧ 1 < a r ∧
      f i = (r:ℝ) - 1 - Real.logb 2 (lg (a r)) := by
    obtain ⟨n,r,hn,⟨a,ha,rfl⟩,he⟩ := padded_iff.mp (hf i).1
    exact ⟨a,r,ha,hn,he⟩
  choose A R hc hb he using rep
  have ef (i : ℕ) : scale (A i) (R i) = (2:ℝ)^(-f i-1) := by
    rw [he, scale_log (hb i)]
    rfl
  have tn : Tendsto (fun i => scale (A i) (R i)) atTop (𝓝 ((2:ℝ)^(-x-1))) := by
    simp_rw [ef]
    exact ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).tendsto _).comp
      (ht.neg.sub_const 1)
  have ne (i : ℕ) : scale (A i) (R i) ≠ (2:ℝ)^(-x-1) := by
    rw [ef]
    intro h
    apply (hf i).2
    change f i = x
    linarith [(Real.rpow_right_inj (by norm_num) (by norm_num)).mp h]
  obtain ⟨n,l,r,hl,hn,hr,he,i,hi⟩ := limit_scaled (by positivity) hc ne tn
  rw [← scale_log hn] at he
  have ex := (Real.rpow_right_inj (by norm_num) (by norm_num)).mp he
  have ex' : x-1 = ((r-1:ℕ):ℝ) - 1 - Real.logb 2 (lg n) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
    linarith
  rw [ef] at hi
  refine ⟨?_,i,?_⟩
  · rw [ex']; exact mem_padded hn hr (by omega)
  by_contra! h
  exact (not_lt.mpr hi) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))

theorem deletion_upper (hx : x ∈ derivedSet padded) : x-1 ∈ padded := by
  rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt,
    mem_closure_iff_seq_limit] at hx
  obtain ⟨_,hf,ht⟩ := hx
  exact (deletion_seq hf ht).1

noncomputable def approach (n r k : ℕ) : ℝ :=
  ((r+k+1:ℕ):ℝ) - 1 - Real.logb 2 (lg (n^(2^k)+1))

theorem approach_lt (hn : 1 < n) (r k : ℕ) :
    approach n r k < (r:ℝ)-1-Real.logb 2 (lg n)+1 := by
  have h := big_square hn k
  have hi : lg (n^(2^k)) < lg (n^(2^k)+1) := by
    unfold lg
    exact Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast Nat.lt_succ_self _)
  have he := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) (lg_pos h) hi
  have hs : Real.logb 2 (lg (n^(2^k))) = k + Real.logb 2 (lg n) := log_square hn k
  unfold approach
  push_cast
  linarith

theorem approach_limit (hn : 1 < n) (r : ℕ) :
    Tendsto (approach n r) atTop (𝓝 ((r:ℝ)-1-Real.logb 2 (lg n)+1)) := by
  have ev : Tendsto (fun k : ℕ => lg (n^(2^k)+1) / 2^k) atTop (𝓝 (lg n)) := by
    have hu : Tendsto (fun k : ℕ => lg n + 1/(2:ℝ)^k) atTop (𝓝 (lg n)) := by
      simpa using (tendsto_const_nhds (x:=lg n) |>.add (vanishing
        (tendsto_const_nhds (x:=(1:ℝ))) (tendsto_id (α:=ℕ) (x:=atTop))))
    have eq (k : ℕ) : lg (n^(2^k)) / 2^k = lg n := by
      rw [lg_pow]
      push_cast
      field_simp
    refine tendsto_const_nhds.squeeze hu ?_ ?_
    · intro k
      have h := lg_mono (show 0 < n^(2^k) by positivity) (Nat.le_succ _)
      exact (eq k).symm.le.trans (div_le_div_of_nonneg_right h (by positivity))
    intro k
    exact sub_le_iff_le_add'.mp (by
      have hh := (le_abs_self _).trans (close_to_larger (show 0 < n^(2^k) by positivity)
        (big_square hn k).le
        (i:=k))
      rw [eq] at hh
      exact hh)
  have hl := (Real.continuousAt_logb (b:=2) (lg_pos hn).ne').tendsto.comp ev
  rw [show (r:ℝ)-1-Real.logb 2 (lg n)+1 = r - Real.logb 2 (lg n) by ring]
  refine ((tendsto_const_nhds (x:=(r:ℝ))).sub hl).congr' (Eventually.of_forall ?_)
  intro k
  have hp := lg_pos (show 1 < n^(2^k)+1 by have := big_square hn k; omega)
  simp only [Function.comp_def,approach,Real.logb_div hp.ne' (by positivity : (2:ℝ)^k ≠ 0),
    Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  push_cast
  ring

theorem deletion_lower (hx : x ∈ padded) : x+1 ∈ derivedSet padded := by
  obtain ⟨n,r,hn,h,rfl⟩ := padded_iff.mp hx
  rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt]
  apply mem_closure_of_tendsto (approach_limit hn r)
  exact Eventually.of_forall fun k =>
    ⟨mem_padded (show 1 < n^(2^k)+1 by have := big_square hn k; omega)
      (h.squares k).next le_rfl,(approach_lt hn r k).ne⟩

theorem deletion_result :
    derivedSet padded = (fun x : ℝ => x+1) '' padded := by
  ext x
  exact ⟨fun h => ⟨x-1,deletion_upper h,sub_add_cancel _ _⟩,by
    rintro ⟨y,hy,rfl⟩
    exact deletion_lower hy⟩

end AMC
