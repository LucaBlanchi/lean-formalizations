module

public import Proofs.TreeReturns
public import Proofs.Track

@[expose] public noncomputable section

namespace Cheeger.Speed.Mini
open Classical Finset Street Filter Route

def velocity (R : Policy) := rate (act base (letter R))

variable {R T : Policy}

lemma gap_tendsto (R T : Policy) :
    Tendsto (fun n : ℕ => gap base R T n / n) atTop (nhds (velocity R - velocity T)) := by
  simp only [gap,sub_div]
  exact (rate_limit _).sub (rate_limit _)

lemma velocity_anti (incl : R ⊆ T) : velocity T ≤ velocity R := by
  refine le_of_tendsto_of_tendsto (rate_limit _) (rate_limit _) (Eventually.of_forall ?_)
  intro n
  exact div_le_div_of_nonneg_right
    (Trial.mono _ (fun u => Nat.cast_le.mpr (cost_mono incl base u))) (by positivity)

lemma gap_le {C : ℝ} (pos : 0 ≤ C) (h : ∀ k, charge R T k ≤ C * beta^k) :
    velocity R - velocity T ≤ 202*C := by
  apply le_of_tendsto (gap_tendsto ..)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_le_iff₀ (by positivity)]
  exact (gap_upper frame.sym h n).trans
    ((mul_le_mul_of_nonneg_left (moment_le hn) pos).trans_eq (by ring))

def tiny : ℝ := 1/10000
def mass : ℝ := 6/237^2
def scale : ℝ := 1/(2*237^3)

lemma one_switch (R : Policy) (w : List Color) :
    velocity R - velocity (insert w R) ≤ 202*price*tiny^w.length := by
  exact (gap_le (by unfold price; positivity) (charge_one R w)).trans_eq (by unfold tiny; ring)

lemma tail_gap (n : ℕ) (h : ∀ w ∈ T, w ∉ R → n ≤ w.length) :
    velocity R - velocity T ≤ 202*price*(1/2)^n := by
  exact (gap_le (by unfold price; positivity) (fun k => charge_tail R T n k h)).trans_eq (by ring)

lemma whole (incl : R ⊆ T) {n : ℕ} (hn : 0 < n)
    (r : ∀ w : List Color, w.length = n → w ∉ R)
    (t : ∀ w : List Color, w.length = n → w ∈ T) :
    scale * mass^n ≤ velocity R - velocity T := by
  let k := 2*n+2
  let B : ℝ := (6^n/13^(2*n+3))*(1/2)*(lazy Letter Dir)^(2*n+3)
  have e : scale * mass^n = B := by
    unfold B scale mass
    rw [pace,div_pow,div_pow]
    field_simp
    rw [pow_add,pow_mul]; ring
  have lim : Tendsto (fun N : ℕ => B - (B*k)/N) atTop (nhds B) := by
    simpa using (tendsto_const_nhds (x := B) (f := atTop)).sub
      ((tendsto_const_nhds (x := B*k)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [e]
  apply le_of_tendsto_of_tendsto lim (gap_tendsto ..)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (by positivity)]
  have hh := gap_lower frame.sym incl hn r t N
  rw [letter_card,show Fintype.card Color = 6 by simp [Color],Nat.cast_ofNat,Nat.cast_ofNat] at hh
  refine le_trans ?_ hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exact_lower base Letter sparse N k 1)
    (by positivity))
  rw [sub_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  unfold B k
  exact le_of_eq (by ring)

lemma eventually_smaller :
    ∃ n : ℕ, 0 < n ∧ ∀ k ≥ n, 202*price*tiny^k < scale * mass^(k+1) := by
  have p : 0 < mass := by unfold mass; positivity
  have t : 0 < scale := by unfold scale; positivity
  have hp : 0 ≤ tiny/mass := by unfold tiny; positivity
  have lt : tiny/mass < 1 := by unfold tiny mass; norm_num
  have pp : 0 < price := by unfold price; norm_num
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one hp lt).eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < scale*mass/(202*price)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp (e.and (eventually_gt_atTop 0))
  refine ⟨n,(hn _ le_rfl).2,fun k hk => ?_⟩
  have q := (hn k hk).1
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at q
  rw [pow_succ]
  linarith


theorem interval : ∃ a b : ℝ, a < b ∧ ∀ x ∈ Set.Icc a b, ∃ R, velocity R = x := by
  let P : Program Color := {
    velocity := velocity
    upper := fun n => 202*price*tiny^n
    lower := fun n => scale*mass^n
    price := 202*price
    anti := velocity_anti
    change := one_switch
    whole := whole
    tail := tail_gap
    pos := by intro n; unfold scale mass; positivity
    smaller := eventually_smaller }
  exact P.interval

theorem speeds : ∃ a b : ℝ, a < b ∧ ∀ v ∈ Set.Icc a b,
    ∃ (H : Type) (_ : Group H) (S : Finset H), GoodMark S ∧ S.card = 237 ∧ HasSpeed S v := by
  obtain ⟨a,b,e,f⟩ := interval
  refine ⟨a,b,e,fun v hv => ?_⟩
  obtain ⟨R,rfl⟩ := f v hv
  have g := action_frame frame (letter_frame R)
  exact ⟨_,_,_,g.good,(card_mark g.restrict.inj).trans deg,g.speed⟩

end Cheeger.Speed.Mini
