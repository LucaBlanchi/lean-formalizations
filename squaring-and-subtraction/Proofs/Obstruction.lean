module

public import Proofs.Quartic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! No bounded-overhead sequence of chains for the quartic can have the limiting shadow. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {a b : ℕ → ℕ} {r c d K B C t w : ℕ}

theorem exact_cut (h : Chain a r)
    (sh : Shadow a b r K) (hb : b r = tower t ^ 4)
    (hclose : a r * tower (t-2) < b r * (tower (t-2)+1))
    (hq : Quiet a r d c) (hk : K ≤ d) (hc : c ≤ t-2)
    (hcr : c ≤ r) (hs : d + (r-c) + 1 + (r-c) ≤ t) (hd : d ≤ c) :
    PowerTwo (a c) ∧ ((high a d)^(2^(r-c)))^2 < a c := by
  let M := (high a d)^(2^(r-c))
  have hM : 2 ≤ M := (high_two a d).trans (Nat.le_self_pow (by positivity) _)
  have hpow : (M^2)^(2^(r-c)) < b r := by
    have le : M ≤ tower (d+(r-c)) := by
      rw [tower_add]
      exact Nat.pow_le_pow_left (h.size (hd.trans hcr)) _
    calc
      _ ≤ tower (d+(r-c)+1+(r-c)) := by
        rw [tower_add,tower_add,pow_one]
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left le _) _
      _ ≤ tower t := tower_mono hs
      _ < b r := by
        rw [hb]
        simpa using Nat.pow_lt_pow_right (tower_big t) (by decide : 1 < 4)
  have hp : PowerTwo (tower t) := ⟨_,rfl⟩
  have highcut (i : ℕ) (hi : i ≤ c) : a i ≤ tower (t-2) :=
    ((le_high le_rfl).trans (h.size (hi.trans hcr))).trans (tower_mono (hi.trans hc))
  obtain ⟨i,hi,hu,pi,_⟩ := sh.anchor (hk.trans hd) (by positivity) highcut hpow
    (by rw [hb]; exact hp.pow 4) hclose
  have di : d < i := by
    by_contra! hle
    exact hu.not_ge ((le_high hle).trans
      ((Nat.le_self_pow (by positivity : 2^(r-c) ≠ 0) _).trans
        (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)))
  obtain ⟨pc,le⟩ := hq.propagate di.le hi pi
  exact ⟨pc,hu.trans_le le⟩

theorem obstruction (hw : w = 1 ∨ w = 2) (ht : 2 ≤ t) (h : Chain a r) (ha : a r = quartic w (tower t))
    (sh : Shadow a b r K) (hb : b r = tower t ^ 4)
    (hq : Quiet a r d c) (hk : K ≤ d) (hc : c ≤ t-2)
    (hcr : c ≤ r) (hs : d + (r-c) + 1 + (r-c) ≤ t) (hd : d ≤ c) : False := by
  let M := (high a d)^(2^(r-c))
  have hM : 2 ≤ M := (high_two a d).trans (Nat.le_self_pow (by positivity) _)
  have hp : PowerTwo (tower t) := ⟨_,rfl⟩
  have highcut : a c ≤ tower (t-2) :=
    ((le_high le_rfl).trans (h.size hcr)).trans (tower_mono hc)
  have hclose : a r * tower (t-2) < b r * (tower (t-2)+1) := by
    rw [ha,hb]
    exact quartic_close hw (by have := tower_big (t-2); have := tower_gap ht; omega) (tower_gap ht)
  obtain ⟨pc,large⟩ := exact_cut h sh hb hclose hq hk hc hcr hs hd
  change M^2 < a c at large
  have thin : Thin (a c) (quartic w (tower t)) M := by rw [← ha]; exact hq.thin hcr
  have big := tower_gap ht
  have := tower_big (t-2)
  exact quartic_not_thin hw (by omega) hp pc (by nlinarith)
    (by omega) (by nlinarith) thin

theorem obstruction_many (hw : w = 1 ∨ w = 2) (ht : 2 ≤ t) (h : Chain a (t+C))
    (ha : a (t+C) = quartic w (tower t)) (sh : Shadow a b (t+C) K)
    (hb : b (t+C) = tower t ^ 4) (hf : (exceptional a (t+C)).card ≤ B)
    (hr : required C (3*B) (C+2) + K ≤ t+C) : False := by
  obtain ⟨S,hS,hq⟩ := h.marked
  obtain ⟨d,c,hd,hc,len,hgap⟩ := quiet_gap hr S (by omega)
  exact obstruction hw ht h ha sh hb (hq d c (by omega) hgap) hd (by omega)
    (by omega) (by omega) (by omega)

theorem tower_lg (t : ℕ) : lg (tower t) = 2^t := by
  rw [tower,lg_pow,lg_two]
  push_cast
  ring

theorem near_scale (t C f : ℕ) (hl : tower t^4 ≤ f) (upper : f ≤ 2*tower t^4) :
    4 / (2:ℝ)^C ≤ lg f / 2^(t+C) ∧
    lg f / 2^(t+C) ≤ 4 / (2:ℝ)^C + 1/2^(t+C) := by
  have hp := tower_big t
  have hf : 0 < f := lt_of_lt_of_le (by positivity) hl
  have base : lg (tower t^4) / 2^(t+C) = 4 / (2:ℝ)^C := by
    rw [lg_pow,tower_lg,pow_add]
    push_cast
    field_simp
  rw [← base,← add_div]
  exact ⟨div_le_div_of_nonneg_right (lg_mono (by positivity) hl) (by positivity),
    div_le_div_of_nonneg_right
      ((lg_mono (by omega) upper).trans (by rw [lg_prod (by decide) (by positivity),lg_two,add_comm]))
      (by positivity)⟩

theorem longer {n : ℕ} (hn : 0 < n) (hr : length n ≤ r) : Reaches n r := by
  induction r, hr using Nat.le_induction with
  | base => exact minimal hn
  | succ _ _ ih => exact ih.pad

theorem frequent_shadow {f : ℕ → ℕ} (C B s : ℕ) (ub : 8 < (B:ℝ) * (4/2^C))
    (hf : ∃ᶠ t : ℕ in atTop, length (f t) ≤ t+C)
    (bounds : ∀ᶠ t : ℕ in atTop, tower t^4 ≤ f t ∧ f t ≤ 2*tower t^4) :
    ∃ t K a b, 2 ≤ t ∧ s + required C (3*B) (C+2) < t ∧
      required C (3*B) (C+2)+K ≤ t+C ∧ Chain a (t+C) ∧ a (t+C) = f t ∧
      Shadow a b (t+C) K ∧ b (t+C) = tower t ^ 4 ∧ (exceptional a (t+C)).card ≤ B := by
  have pick (i : ℕ) : ∃ t ≥ i, 2 ≤ t ∧ length (f t) ≤ t+C ∧
      tower t^4 ≤ f t ∧ f t ≤ 2*tower t^4 := by
    obtain ⟨t,ht,hle,hb⟩ := frequently_atTop.mp (hf.and_eventually bounds) (i+2)
    exact ⟨t,by omega,by omega,hle,hb⟩
  choose t hge h2 hle hlo hhi using pick
  have ex (i : ℕ) : ∃ a : ℕ → ℕ, Chain a (t i+C) ∧ a (t i+C) = f (t i) :=
    longer (lt_of_lt_of_le (by have := tower_big (t i); positivity) (hlo i)) (hle i)
  choose A hc ha using ex
  let δ : ℝ := 4/2^C
  have hd : 0 < δ := by unfold δ; positivity
  have lower (i : ℕ) : δ ≤ scale (A i) (t i+C) := by
    rw [scale,ha]
    exact (near_scale _ C _ (hlo i) (hhi i)).1
  have ht : Tendsto (fun i => scale (A i) (t i+C)) atTop (𝓝 δ) := by
    have hu : Tendsto (fun i => δ + 1/(2:ℝ)^(t i+C)) atTop (𝓝 δ) := by
      have up : Tendsto (fun i => t i+C) atTop atTop :=
        tendsto_atTop_mono (fun i => by change i ≤ t i+C; have := hge i; omega) tendsto_id
      simpa using (tendsto_const_nhds (x:=δ) |>.add (vanishing
        (tendsto_const_nhds (x:=(1:ℝ))) up))
    refine tendsto_const_nhds.squeeze hu lower ?_
    intro i
    change scale (A i) (t i+C) ≤ δ + 1/(2:ℝ)^(t i+C)
    rw [scale,ha]
    exact (near_scale _ C _ (hlo i) (hhi i)).2
  obtain ⟨K,_,hK⟩ := limit_shadow hd hc ht
  obtain ⟨i,hi,b,hb,he,_⟩ := frequently_atTop.mp hK (s + required C (3*B) (C+2)+K+1)
  have eq : b (t i+C) = tower (t i) ^ 4 := by
    apply lg_inj (hb.1 _ le_rfl).1 (by have := tower_big (t i); positivity)
    rw [he,lg_pow,tower_lg,pow_add]
    unfold δ
    push_cast
    field_simp
  have := hge i
  exact ⟨t i,K,A i,b,h2 i,by omega,by omega,hc i,ha i,hb,eq,(hc i).few hd (lower i) ub⟩

theorem quartic_diverges (hw : w = 1 ∨ w = 2) (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, t+C < length (quartic w (tower t)) := by
  by_contra hno
  have hf : ∃ᶠ t : ℕ in atTop, length (quartic w (tower t)) ≤ t+C := by
    intro ev
    exact hno (ev.mono fun _ h => lt_of_not_ge h)
  obtain ⟨B,hB⟩ := exists_nat_gt (8 / (4 / (2:ℝ)^C))
  have ub := (div_lt_iff₀ (by positivity : 0 < 4 / (2:ℝ)^C)).mp hB
  have bounds : ∀ᶠ t : ℕ in atTop, tower t^4 ≤ quartic w (tower t) ∧
      quartic w (tower t) ≤ 2*tower t^4 := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    have hs : 4 ≤ tower t := by have := tower_gap ht; have := tower_big (t-2); omega
    exact ⟨(quartic_large hw (tower_big t)).le,by
      nlinarith [quartic_bound hw hs,Nat.mul_le_mul_right (tower t^3) hs]⟩
  obtain ⟨t,K,a,b,ht,_,hk,h,ha,hs,hb,he⟩ := frequent_shadow C B 0 ub hf bounds
  exact obstruction_many hw ht h ha hs hb he hk

end AMC
