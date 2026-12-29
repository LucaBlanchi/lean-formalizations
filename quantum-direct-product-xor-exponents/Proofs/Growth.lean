module

public import Proofs.Payoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A multiplicative form of the blocking argument for growth rates. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

structure Regular (B : Bounds) : Prop where
  bounded : ∀ {n a}, a ∈ B n → a ≤ 1
  base : ∃ ρ : ℝ, 0 < ρ ∧ ∀ n, ρ^n ∈ B n
  down : ∀ {n a b}, a ≤ b → b ∈ B n → a ∈ B n
  product : ∀ {m n a b}, 0 ≤ a → 0 ≤ b → a ∈ B m → b ∈ B n → a*b ∈ B (m+n)

variable {X : Type} [Fintype X] {G : Games X} {p : X → ℝ} {a b : ℝ} {B : Bounds} {m n : ℕ}

omit [Fintype X] in
theorem worst_regular [Nonempty X] (h : Closed G) : Regular (worst G) where
  bounded := by
    rintro n a ⟨f,hf,ha⟩
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact (ha _).trans (h.bounded hf (fun _ => x)).2
  base := h.base
  down := by
    rintro n a b hab ⟨f,hf,hb⟩
    exact ⟨f,hf,fun x => hab.trans (hb x)⟩
  product := by
    rintro m n a b ha hb ⟨f,hf,haf⟩ ⟨g,hg,hbg⟩
    exact ⟨_,h.product hf hg,fun _ => mul_le_mul (haf _) (hbg _) hb (h.bounded hf _).1⟩

theorem prior_regular (h : Closed G) (hp : law p) : Regular (prior G p) where
  bounded := by
    rintro n a ⟨f,hf,ha⟩
    exact ha.trans (payoff_le hp fun x => (h.bounded hf x).2)
  base := by
    obtain ⟨ρ,hρ,k⟩ := h.base
    refine ⟨ρ,hρ,fun n => ?_⟩
    obtain ⟨f,hf,hh⟩ := k n
    exact ⟨f,hf,le_payoff hp hh⟩
  down := by
    rintro n a b hab ⟨f,hf,hb⟩
    exact ⟨f,hf,hab.trans hb⟩
  product := by
    rintro m n a b ha hb ⟨f,hf,haf⟩ ⟨g,hg,hbg⟩
    exact ⟨_,h.product hf hg,by rw [payoff_product];exact mul_le_mul haf hbg hb (ha.trans haf)⟩

def feasible (B : Bounds) := {a : ℝ | 0 ≤ a ∧ ∃ n : ℕ, 0 < n ∧ a^n ∈ B n}

theorem Regular.bdd (h : Regular B) : BddAbove (feasible B) := by
  refine ⟨1,?_⟩
  rintro a ⟨_,n,hn,ha⟩
  by_contra! hgt
  exact (h.bounded ha).not_gt (one_lt_pow₀ hgt hn.ne')

theorem Regular.exists (h : Regular B) : (feasible B).Nonempty := by
  obtain ⟨ρ,hρ,hh⟩ := h.base
  exact ⟨ρ,hρ.le,1,by decide,hh 1⟩

theorem Regular.positive (h : Regular B) : 0 < rate B := by
  obtain ⟨ρ,hρ,hh⟩ := h.base
  exact hρ.trans_le (le_csSup h.bdd ⟨hρ.le,1,by decide,hh 1⟩)

theorem Regular.le_one (h : Regular B) : rate B ≤ 1 := by
  refine csSup_le h.exists ?_
  rintro a ⟨_,n,hn,ha⟩
  by_contra! hgt
  exact (h.bounded ha).not_gt (one_lt_pow₀ hgt hn.ne')

theorem Regular.lt_iff (h : Regular B) :
    a < rate B ↔ ∃ b : ℝ, (0 ≤ b ∧ ∃ n : ℕ, 0 < n ∧ b^n ∈ B n) ∧ a < b :=
  lt_csSup_iff h.bdd h.exists

theorem Regular.sup_bdd (h : Regular B) (n) : BddAbove (B n) := ⟨1,fun _ ha => h.bounded ha⟩

theorem Regular.sup_pos (h : Regular B) (n) : 0 < sSup (B n) := by
  obtain ⟨ρ,hρ,hh⟩ := h.base
  exact (pow_pos hρ n).trans_le (le_csSup (h.sup_bdd n) (hh n))

theorem Regular.upper (h : Regular B) (hn : 0 < n) : root B n ≤ rate B := by
  have hp := h.sup_pos n
  have hr : 0 < root B n := Real.rpow_pos_of_pos hp _
  by_contra! hlt
  obtain ⟨c,hc,he⟩ := exists_between hlt
  have hu := pow_lt_pow_left₀ he (h.positive.le.trans hc.le) hn.ne'
  unfold root at hu
  rw [Real.rpow_inv_natCast_pow hp.le hn.ne'] at hu
  obtain ⟨ρ,_,hh⟩ := h.base
  obtain ⟨a,ha,hle⟩ := (lt_csSup_iff (h.sup_bdd n) ⟨_,hh n⟩).mp hu
  exact hc.not_ge (le_csSup h.bdd ⟨h.positive.le.trans hc.le,n,hn,h.down hle.le ha⟩)

theorem Regular.constant (h : Regular B) (k : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≤ k,c*b^n ∈ B n := by
  obtain ⟨ρ,hρ,hh⟩ := h.base
  have hρ' : ρ ≤ 1 := by simpa using h.bounded (hh 1)
  exact ⟨ρ^k,pow_pos hρ _,fun n hn =>
    h.down ((mul_le_of_le_one_right (pow_nonneg hρ.le _) (pow_le_one₀ hb hb')).trans
      (pow_le_pow_of_le_one hρ.le hρ' hn)) (hh n)⟩

theorem Regular.propagate (h : Regular B) (hm : 0 < m) (k : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (step : ∀ n : ℕ,k ≤ m+n → ∀ c : ℝ,0 ≤ c → c ∈ B n → b^m*c ∈ B (m+n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n,c*b^n ∈ B n := by
  obtain ⟨c,hc,hh⟩ := h.constant (k+m) hb hb'
  refine ⟨c,hc,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ k+m
    · exact hh _ hn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    rw [pow_add,mul_left_comm]
    exact step l (by omega) _ (mul_nonneg hc.le (pow_nonneg hb _)) (ih l (by omega))

theorem Regular.eventually (h : Regular B) (ha : 0 ≤ a) (hab : a < b) {c : ℝ}
    (hc : 0 < c) (hh : ∀ n,c*b^n ∈ B n) : ∀ᶠ n in atTop,a < root B n := by
  have hb := ha.trans_lt hab
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).mpr hab)
  filter_upwards [t.eventually (gt_mem_nhds hc),eventually_gt_atTop 0] with n hn hn'
  change (a/b)^n < c at hn
  rw [div_pow,div_lt_iff₀ (pow_pos hb n)] at hn
  have he := hn.trans_le (le_csSup (h.sup_bdd n) (hh n))
  have := Real.rpow_lt_rpow (pow_nonneg ha _) he (by positivity : 0 < (n:ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast ha hn'.ne'] at this

theorem Regular.limit (h : Regular B) : Tendsto (root B) atTop (𝓝 (rate B)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases hn : 0 ≤ a
    · obtain ⟨b,⟨hb,m,hm,hbm⟩,hab⟩ := h.lt_iff.mp ha
      have hb' : b ≤ 1 := (le_csSup h.bdd ⟨hb,m,hm,hbm⟩).trans h.le_one
      obtain ⟨c,hc,hh⟩ := h.propagate hm 0 hb hb'
        (fun _ _ _ hl hk => h.product (pow_nonneg hb _) hl hbm hk)
      exact h.eventually hn hab hc hh
    exact Eventually.of_forall fun n => (lt_of_not_ge hn).trans_le (Real.rpow_nonneg (h.sup_pos n).le _)
  intro a ha
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (h.upper hn).trans_lt ha

end DirectProduct
