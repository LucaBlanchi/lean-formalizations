module

public import Proofs.Projection
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The exact derived set of the padded defects. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

variable {s : Bool} {n r : ℕ} {x : ℝ}

theorem scale_log (hn : 0 < n) (r : ℕ) :
    (2:ℝ) ^ (-((r:ℝ) - Real.logb 2 n)) = (n:ℝ) / 2^r := by
  rw [neg_sub, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num)
    (by norm_num) (by positivity), Real.rpow_natCast]

theorem defect_lower (s : Bool) (hn : 0 < n) : 0 ≤ defect s n := by
  obtain ⟨a,ha,he⟩ := minimal s hn
  have b := (ha.unit le_rfl).2
  unfold scale at b
  rw [he] at b
  have hx := (div_le_one (by positivity)).mp b
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hx
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  exact sub_nonneg.mpr hl

theorem mem_padded {m : ℕ} (h : Reaches s n r) (hm : r ≤ m) :
    (m:ℝ) - Real.logb 2 n ∈ padded s := by
  have le := h.le.trans hm
  refine ⟨n,h.pos,m-length s n,?_⟩
  rw [defect, Nat.cast_sub le]
  ring

theorem deletion_seq {f : ℕ → ℝ} (hf : ∀ i, f i ∈ padded s \ {x})
    (ht : Tendsto f atTop (𝓝 x)) : x-1 ∈ padded s ∧ ∃ i, f i ≤ x := by
  have rep (i : ℕ) : ∃ a r, Chain s a r ∧ f i = (r:ℝ) - Real.logb 2 (a r) := by
    obtain ⟨n,r,⟨a,ha,rfl⟩,he⟩ := padded_iff.mp (hf i).1
    exact ⟨a,r,ha,he⟩
  choose A R hc he using rep
  have ef (i : ℕ) : scale (A i) (R i) = (2:ℝ)^(-f i) := by
    rw [he, scale_log ((hc i).positive le_rfl)]
    rfl
  have tn : Tendsto (fun i => scale (A i) (R i)) atTop (𝓝 ((2:ℝ)^(-x))) := by
    simp_rw [ef]
    exact ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).tendsto _).comp ht.neg
  have ne (i : ℕ) : scale (A i) (R i) ≠ (2:ℝ)^(-x) := by
    rw [ef]
    intro h
    exact (hf i).2 (neg_injective ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp h))
  obtain ⟨n,l,r,hl,hr,hn,i,hi⟩ := limit_scaled (by positivity) hc ne tn
  rw [← scale_log hr.pos] at hn
  have ex := neg_injective ((Real.rpow_right_inj (by norm_num) (by norm_num)).mp hn)
  have ex' : x-1 = ((r-1:ℕ):ℝ) - Real.logb 2 n := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    linarith
  rw [ef] at hi
  refine ⟨?_,i,?_⟩
  · rw [ex']
    exact mem_padded hr (by omega)
  by_contra! contra
  exact (not_lt.mpr hi) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg contra))

theorem deletion_upper (hx : x ∈ derivedSet (padded s)) : x-1 ∈ padded s := by
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    mem_closure_iff_seq_limit] at hx
  obtain ⟨_,hf,ht⟩ := hx
  exact (deletion_seq hf ht).1

noncomputable def approach (x : ℝ) (k : ℕ) : ℝ :=
  x + 1 - Real.logb 2 (1 + 1/(2:ℝ)^k)

theorem approach_lt (x : ℝ) (k : ℕ) : approach x k < x+1 := by
  unfold approach
  exact sub_lt_self _ (Real.logb_pos (by norm_num) (lt_add_of_pos_right _ (by positivity)))

theorem approach_limit (x : ℝ) : Tendsto (approach x) atTop (𝓝 (x+1)) := by
  have ht : Tendsto (fun k : ℕ => 1 + 1/(2:ℝ)^k) atTop (𝓝 1) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.add (vanishing
        (tendsto_const_nhds (x := (1:ℝ))) (tendsto_id (α := ℕ) (x := atTop))))
  have hl := (Real.continuousAt_logb (b := 2) (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp ht
  unfold approach
  simpa [approach, Function.comp_def] using
    (tendsto_const_nhds (x := x+1) |>.sub hl)

theorem Reaches.extend (h : Reaches s n r) (k : ℕ) :
    Reaches s (2^k * n+n) (r+k+1) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,hba,e⟩ := ha.doubles k
  obtain ⟨c,hc,_,ec⟩ := hb.append (le_refl _) (Nat.le_add_right r k) (fun _ => rfl)
  exact ⟨c,hc,by rw [ec,e,hba _ le_rfl]⟩

theorem approach_eq (hn : 0 < n) (r k : ℕ) :
    approach (r - Real.logb 2 n) k =
      ((r+k+1:ℕ) : ℝ) - Real.logb 2 ((2^k * n+n:ℕ):ℝ) := by
  have e : ((2^k * n + n : ℕ) : ℝ) = ((2^k*n:ℕ):ℝ) * (1 + 1/(2:ℝ)^k) := by
    push_cast
    field_simp
  unfold approach
  rw [e, Real.logb_mul (by positivity) (by positivity), log_doubles hn]
  push_cast
  ring

theorem deletion_lower (hx : x ∈ padded s) : x+1 ∈ derivedSet (padded s) := by
  obtain ⟨n,r,h,rfl⟩ := padded_iff.mp hx
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  apply mem_closure_of_tendsto (approach_limit _)
  exact Eventually.of_forall fun k =>
    ⟨padded_iff.mpr ⟨_,_,h.extend k,approach_eq h.pos r k⟩,(approach_lt _ _).ne⟩

theorem deletion_result (s : Bool) :
    derivedSet (padded s) = (fun x : ℝ => x+1) '' padded s := by
  ext x
  exact ⟨fun h => ⟨x-1, deletion_upper h, sub_add_cancel _ _⟩, by
    rintro ⟨y,hy,rfl⟩
    exact deletion_lower hy⟩

end AdditionDefects
