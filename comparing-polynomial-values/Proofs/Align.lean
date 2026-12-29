module

public import Proofs.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common variable for a polynomial input and the last long run of squares. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {a b : ℕ → ℕ} {r c d K J i t C D : ℕ}

theorem Quiet.power (h : Quiet a r d c) (hd : d ≤ i) (hi : i ≤ c) :
    a c = a i ^ (2^(c-i)) := by
  have aux (j : ℕ) (hj : i ≤ j) (hj' : j ≤ c) : a j = a i ^ (2^(j-i)) := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [h.1 j (by omega) hj',ih (by omega),← pow_mul,← pow_succ,
        show j.succ-i = j-i+1 by omega]
  exact aux _ hi le_rfl

theorem aligned_cut (h : Chain a r) (sh : Shadow a b r K) (al : Aligned b r J)
    (hb : b r = tower t ^ D) (hD : 0 < D)
    (hclose : a r * tower (t-2) < b r * (tower (t-2)+1))
    (hq : Quiet a r d c) (hk : K ≤ d) (hj : J ≤ d)
    (hc : c ≤ t-2) (hcr : c ≤ r) (hd : d ≤ c) (ht : d+(r-c) < t) :
    ∃ m : ℕ, a c = tower (c-J) ^ m := by
  have hpow : (high a d)^(2^(r-c)) < b r := by
    calc
      _ ≤ tower (d+(r-c)) := by
        rw [tower_add]
        exact Nat.pow_le_pow_left (h.size (hd.trans hcr)) _
      _ < tower t := tower_strict ht
      _ ≤ b r := by rw [hb]; exact Nat.le_self_pow hD.ne' _
  have hp : PowerTwo (tower t) := ⟨_,rfl⟩
  have highcut (i : ℕ) (hi : i ≤ c) : a i ≤ tower (t-2) :=
    ((le_high le_rfl).trans (h.size (hi.trans hcr))).trans (tower_mono (hi.trans hc))
  obtain ⟨i,hi,hu,⟨k,pk⟩,eq⟩ := sh.anchor (hk.trans hd) (high_two a d |>.trans' (by decide))
    highcut hpow (by rw [hb]; exact hp.pow _) hclose
  have di : d < i := by
    by_contra! hle
    exact hu.not_ge (le_high hle)
  obtain ⟨m,hm⟩ := al i (hi.trans hcr) k (eq.symm.trans pk)
  refine ⟨m,?_⟩
  rw [hq.power di.le hi,pk,hm,tower,← pow_mul,← pow_mul,
    show c-J = (i-J)+(c-i) by omega,pow_add]
  congr 1
  ring

theorem coarse_scale {f : ℕ} (hD : 0 < D) (hl : tower t^D ≤ 2*f) (hu : f ≤ 2*tower t^D) :
    (D:ℝ) / 2^C - 1 / 2^(t+C) ≤ lg f / 2^(t+C) ∧
    lg f / 2^(t+C) ≤ (D:ℝ) / 2^C + 1/2^(t+C) := by
  have hp := tower_big t
  have hf : 0 < f := by
    have := (Nat.le_self_pow hD.ne' _).trans hl
    omega
  have base : lg (tower t^D) / 2^(t+C) = (D:ℝ) / 2^C := by
    rw [lg_pow,tower_lg,pow_add]
    field_simp
  rw [← base,← add_div,← sub_div]
  constructor
  · have := lg_mono (by positivity) hl
    rw [lg_prod (by decide) hf,lg_two] at this
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact div_le_div_of_nonneg_right
    ((lg_mono hf hu).trans (by rw [lg_prod (by decide) (by positivity),lg_two,add_comm]))
    (by positivity)

/-- The suffix bound depends only on the overhead, even when the degree
is arbitrary. This second cut need not be dyadically aligned. -/
noncomputable def fee (C : ℕ) := required C (3*(20*2^C)) (C+2)

def Late (a : ℕ → ℕ) (t C L : ℕ) : Prop :=
  ∃ d c, d ≤ c ∧ c ≤ t ∧ t+C-c ≤ fee C ∧ Quiet a (t+C) d c ∧ PowerTwo (a c) ∧
    (high a d)^(2^(t+C-c)) < a c ∧ tower L < a c ∧ tower t ≤ a (t+C)

theorem late_cut (h : Chain a (t+C)) (sh : Shadow a b (t+C) K)
    (hb : b (t+C) = tower t ^ D) (hD : 0 < D)
    (hclose : a (t+C) * tower (t-2) < b (t+C) * (tower (t-2)+1))
    (hf : (exceptional a (t+C)).card ≤ 20*2^C)
    {L : ℕ} (ht : K + L + fee C + 1 ≤ t) : Late a t C L := by
  obtain ⟨S,hS,hq⟩ := h.marked
  obtain ⟨d,c,lo,hi,gap,none⟩ := quiet_gap
    (show required C (3*(20*2^C)) (C+2) + (t+C-fee C) ≤ t+C by
      change fee C + _ ≤ _; omega) S (by omega)
  have qc := hq d c (by omega) none
  let M := (high a d)^(2^(t+C-c))
  have p := high_two a d
  have hh : high a d ≤ M := Nat.le_self_pow (by positivity) _
  have tl : tower t ≤ b (t+C) := by rw [hb]; exact Nat.le_self_pow hD.ne' _
  have hpow : M^(2^(t+C-c)) < b (t+C) := by
    refine lt_of_lt_of_le ?_ tl
    refine lt_of_le_of_lt ?_ (tower_strict (show d+(t+C-c)+(t+C-c) < t by omega))
    rw [tower_add,tower_add]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (h.size (by omega : d ≤ t+C)) _) _
  have highcut (i : ℕ) (hi' : i ≤ c) : a i ≤ tower (t-2) :=
    ((le_high le_rfl).trans (h.size (by omega : i ≤ t+C))).trans (tower_mono (by omega))
  obtain ⟨i,hi',hu,pi,_⟩ := sh.anchor (by omega : K ≤ c) (by omega : 0 < M) highcut hpow
    (by rw [hb]; exact (show PowerTwo (tower t) from ⟨_,rfl⟩).pow _) hclose
  have di : d < i := by
    by_contra! hle
    exact hu.not_ge ((le_high hle).trans hh)
  obtain ⟨pc,le⟩ := qc.propagate di.le hi' pi
  have tlo := tl.trans (sh.1 _ le_rfl).2
  refine ⟨d,c,by omega,by omega,by omega,qc,pc,hu.trans_le le,?_,tlo⟩
  by_contra! no
  have gt : tower t ≤ tower (L+(t+C-d)) := by
    rw [tower_add]
    exact ((tlo.trans (le_high le_rfl)).trans (h.suffix (by omega : d ≤ t+C))).trans
      (Nat.pow_le_pow_left (by omega) _)
  have := tower_le.mp gt
  omega

theorem general_family {f : ℕ → ℕ} (marks : (ℕ → ℕ) → ℕ → Prop) (L : ℕ) (hD : 0 < D)
    (hf : ∃ᶠ t : ℕ in atTop, (∃ a, Chain a (t+C) ∧ a (t+C) = f t ∧ marks a t))
    (bounds : ∀ᶠ t : ℕ in atTop, tower t^D ≤ 2*f t ∧ f t ≤ 2*tower t^D ∧
      f t * tower (t-2) < tower t^D*(tower (t-2)+1)) :
    ∃ t d c a h m, L ≤ t ∧ d ≤ c ∧ c ≤ t+C ∧
      Chain a (t+C) ∧ a (t+C) = f t ∧ Quiet a (t+C) d c ∧
      a c = tower h ^ m ∧ h ≤ t ∧ L ≤ h ∧ d+(t+C-c)+1 < h ∧ c ≤ t-2 ∧ marks a t ∧ Late a t C L := by
  have pick (i : ℕ) : ∃ t ≥ i, (∃ a, Chain a (t+C) ∧ a (t+C) = f t ∧ marks a t) ∧ tower t^D ≤ 2*f t ∧
      f t ≤ 2*tower t^D ∧ f t * tower (t-2) < tower t^D*(tower (t-2)+1) := by
    obtain ⟨t,ht,hle,hb⟩ := frequently_atTop.mp (hf.and_eventually bounds) i
    exact ⟨t,ht,hle,hb⟩
  choose t hge hle hlo hhi hclose using pick
  choose A hc ha hmks using hle
  let δ : ℝ := D/2^C
  have hd : 0 < δ := by unfold δ; positivity
  have ht : Tendsto (fun i => scale (A i) (t i+C)) atTop (𝓝 δ) := by
    have up : Tendsto (fun i => t i+C) atTop atTop :=
      tendsto_atTop_mono (fun i => by change i ≤ t i+C; have := hge i; omega) tendsto_id
    have hv := vanishing (tendsto_const_nhds (x:=(1:ℝ))) up
    have hu : Tendsto (fun i => δ + 1/(2:ℝ)^(t i+C)) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x:=δ) |>.add hv)
    have hl : Tendsto (fun i => δ - 1/(2:ℝ)^(t i+C)) atTop (𝓝 δ) := by
      simpa using (tendsto_const_nhds (x:=δ) |>.sub hv)
    refine hl.squeeze hu (fun i => ?_) (fun i => ?_)
    · change δ - 1/(2:ℝ)^(t i+C) ≤ scale (A i) (t i+C)
      rw [scale,ha]
      exact (coarse_scale (C:=C) hD (hlo i) (hhi i)).1
    change scale (A i) (t i+C) ≤ δ + 1/(2:ℝ)^(t i+C)
    rw [scale,ha]
    exact (coarse_scale (C:=C) hD (hlo i) (hhi i)).2
  let B := 20*2^C
  have hd' : 0 < δ/2 := by positivity
  have ub : 8 < (B:ℝ) * (δ/2) := by
    have d1 : 1 ≤ (D:ℝ) := by exact_mod_cast hD
    unfold B δ
    push_cast
    field_simp
    linarith
  obtain ⟨K,J,hK⟩ := limit_shadow hd hc ht
  have hev := ht.eventually (le_mem_nhds (show δ/2 < δ by linarith))
  obtain ⟨i,hi,⟨b,hb,he,al⟩,hl⟩ := frequently_atTop.mp (hK.and_eventually hev)
    (required (C+J) (3*B) (C+2)+K+J+L+fee C+1)
  have eq : b (t i+C) = tower (t i) ^ D := by
    apply lg_inj (hb.1 _ le_rfl).1 (by have := tower_big (t i); positivity)
    rw [he,lg_pow,tower_lg,pow_add]
    unfold δ
    field_simp
  have := hge i
  obtain ⟨S,hS,hq⟩ := (hc i).marked
  have hfew := (hc i).few hd' hl ub
  obtain ⟨d,c,hk,hl,len,hgap⟩ := quiet_gap
    (show required (C+J) (3*B) (C+2) + (K+J+L) ≤ t i+C by omega) S (by omega)
  have qr := hq d c (by omega) hgap
  obtain ⟨m,hm⟩ := aligned_cut (hc i) hb al eq hD
    (by rw [ha,eq]; exact hclose i) qr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact ⟨t i,d,c,A i,c-J,m,by omega,by omega,by omega,hc i,ha i,qr,hm,
    by omega,by omega,by omega,
    by omega,hmks i,late_cut (hc i) hb eq hD (by rw [ha,eq]; exact hclose i) hfew (by omega)⟩

theorem aligned_family {f : ℕ → ℕ} (L : ℕ) (hD : 0 < D)
    (hf : ∃ᶠ t : ℕ in atTop, length (f t) ≤ t+C)
    (bounds : ∀ᶠ t : ℕ in atTop, tower t^D ≤ 2*f t ∧ f t ≤ 2*tower t^D ∧
      f t * tower (t-2) < tower t^D*(tower (t-2)+1)) :
    ∃ t d c a h m, L ≤ t ∧ d ≤ c ∧ c ≤ t+C ∧
      Chain a (t+C) ∧ a (t+C) = f t ∧ Quiet a (t+C) d c ∧
      a c = tower h ^ m ∧ h ≤ t ∧ L ≤ h ∧ d+(t+C-c)+1 < h ∧ Late a t C L := by
  have ex : ∃ᶠ t : ℕ in atTop, ∃ a, Chain a (t+C) ∧ a (t+C) = f t ∧ True := by
    refine (hf.and_eventually bounds).mono ?_
    rintro t ⟨le,lo,_⟩
    have := (tower_big _).trans ((Nat.le_self_pow hD.ne' _).trans lo)
    obtain ⟨a,ha,eq⟩ := longer (by omega : 0 < f t) le
    exact ⟨a,ha,eq,trivial⟩
  obtain ⟨t,d,c,a,h,m,e,g,l,u,v,w,i,j,k,s,_,_,z⟩ :=
    general_family (fun _ _ => True) L hD ex bounds
  exact ⟨t,d,c,a,h,m,e,g,l,u,v,w,i,j,k,s,z⟩

end AMC
