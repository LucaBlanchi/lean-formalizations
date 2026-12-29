module

public import Proofs.Family
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A common sequence of stable witnesses for every admissible family.
Appending a single trailing one increases the population count by exactly one. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

variable {n : ℕ} {L : ℕ → ℕ}

def Sharp (n : ℕ) : Prop :=
  0 < n ∧ Stable false n ∧ Nat.log 2 n + (Nat.digits 2 n).sum = length false n + 1

theorem sharp_one : Sharp 1 := by
  have hr : Reaches false 1 0 := ⟨fun _ => 1,⟨rfl,by simp⟩,rfl⟩
  have hn : (0:ℝ) - Real.logb 2 (1:ℕ) - 1 ∉ padded false := by
    rintro ⟨m,hm,k,e⟩
    rw [Nat.cast_one,Real.logb_one] at e
    linarith [defect_lower false hm,Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨e,hs⟩ := exact_of_no_predecessor hr (by simpa using hn)
  exact ⟨one_pos,hs,by simp [e]⟩

theorem Sharp.shared (h : Sharp n) (ha : Admissible L) :
    L n = length false n ∧ ∀ k : ℕ, L (2^k*n) = L n+k := by
  have e := (ha n h.1).2.2
  rw [h.2.2] at e
  have eq := (ha n h.1).1.le
  have he : L n = length false n := by omega
  refine ⟨he, fun k => le_antisymm (ha.iter h.1 k) ?_⟩
  rw [he, ← h.2.1 k]
  exact (ha _ (by have := h.1; positivity : 0 < 2^k*n)).1.le

theorem binary_extend (hn : 0 < n) (k : ℕ) :
    Nat.log 2 (2^(k+1)*n+1) + (Nat.digits 2 (2^(k+1)*n+1)).sum =
      Nat.log 2 n + (Nat.digits 2 n).sum + (k+1) + 1 := by
  have hd : Nat.log 2 (2^k*n) = Nat.log 2 n + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, mul_comm 2, Nat.log_mul_base (by decide) (by positivity),ih]
      omega
  have h1 : Nat.log 2 (2*(2^k*n)+1) = Nat.log 2 (2^k*n)+1 :=
    Nat.log_two_bit (b:=true) (by positivity)
  have h2 := Nat.digits_add 2 (by decide) 1 (2^k*n) (by decide) (Or.inl one_ne_zero)
  rw [add_comm 1] at h2
  rw [pow_succ',mul_assoc,h1,h2,hd,Nat.digits_base_pow_mul (by decide) hn,
    List.sum_cons,List.sum_append,List.sum_replicate,smul_zero]
  omega

theorem extend_one (hn : 0 < n) (k : ℕ) :
    Reaches false (2^k*n+1) (length false n+k+1) := by
  obtain ⟨a,ha,e⟩ := (minimal false hn).doubles k
  obtain ⟨b,hb,_,h⟩ := ha.append (le_refl _) (Nat.zero_le _) (fun _ => rfl)
  exact ⟨b,hb,by rw [h,e,ha.1]⟩

noncomputable def trail (n k : ℕ) : ℝ :=
  defect false n + 1 - Real.logb 2 (1 + (1/n)/(2:ℝ)^k)

theorem trail_lt (hn : 0 < n) (k : ℕ) : trail n k < defect false n + 1 :=
  sub_lt_self _ (Real.logb_pos (by norm_num) (lt_add_of_pos_right _ (by positivity)))

theorem trail_limit (n : ℕ) : Tendsto (trail n) atTop (𝓝 (defect false n+1)) := by
  have ht : Tendsto (fun k : ℕ => 1 + (1/n)/(2:ℝ)^k) atTop (𝓝 1) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.add (vanishing
        (tendsto_const_nhds (x := (1:ℝ)/n)) (tendsto_id (α := ℕ) (x := atTop))))
  have hl := (Real.continuousAt_logb (b := 2) (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp ht
  unfold trail
  simpa [Function.comp_def] using (tendsto_const_nhds (x := defect false n+1) |>.sub hl)

theorem trail_eq (hn : 0 < n) (k : ℕ) :
    trail n k = ((length false n+k+1:ℕ) : ℝ) - Real.logb 2 ((2^k*n+1:ℕ):ℝ) := by
  have e : ((2^k*n+1:ℕ):ℝ) = ((2^k*n:ℕ):ℝ) * (1 + (1/n)/(2:ℝ)^k) := by
    push_cast
    field_simp
  unfold trail defect
  rw [e, Real.logb_mul (by positivity) (by positivity), log_doubles hn]
  push_cast
  ring

theorem Sharp.grow (h : Sharp n) {a : ℝ} (ha : a < defect false n+1) :
    ∃ m, Sharp m ∧ a < defect false m ∧ defect false m < defect false n + 1 := by
  have ev : ∀ᶠ k : ℕ in atTop, trail n k - 1 ∉ padded false := by
    by_contra hf
    apply h.2.1.no_predecessor h.1
    apply deletion_upper
    rw [mem_derivedSet,accPt_iff_frequently]
    have ht := (trail_limit n).sub_const 1
    rw [add_sub_cancel_right] at ht
    apply ht.frequently
    exact (show ∃ᶠ k : ℕ in atTop, trail n k - 1 ∈ padded false from hf).mono
      fun k hk => ⟨ne_of_lt (by linarith [trail_lt h.1 k]),hk⟩
  obtain ⟨i,hp,hi,hl⟩ := ((eventually_gt_atTop 0).and
    (ev.and ((trail_limit n).eventually (lt_mem_nhds ha)))).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [trail_eq h.1] at hi
  obtain ⟨e,hs⟩ := exact_of_no_predecessor (extend_one h.1 (k+1)) hi
  refine ⟨_,⟨Nat.succ_pos _,hs,?_⟩,?_⟩
  · rw [binary_extend h.1,h.2.2,e]
    omega
  · have eq : defect false (2^(k+1)*n+1) = trail n (k+1) := by rw [defect,e,trail_eq h.1]
    rw [eq]
    exact ⟨hl,trail_lt h.1 _⟩

end AdditionDefects
