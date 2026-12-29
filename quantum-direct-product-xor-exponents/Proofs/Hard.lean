module

public import Proofs.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single hard marginal at the fixed rate. This argument uses no
entropy approximation and no compactness of the strategy spaces. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X] {m n : ℕ} {a b c : ℝ} {G : Games X}

omit [Fintype X] in
theorem sample_one (h : Closed G) {f : Word X m → ℝ} (hf : f ∈ G m)
    (hc : 0 ≤ c) (hg : c ∈ worst G n) (σ : Fin m → Fin (m+n)) :
    ∃ r ∈ G (m+n),∀ x,(f (x ∘ σ)+(if Function.Injective σ then 1 else 0)-1)*c ≤ r x := by
  obtain ⟨g,hg,hc'⟩ := hg
  by_cases hi : Function.Injective σ
  · obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair _ σ (Fin.castAdd_injective m n) hi
    refine ⟨_,h.shuffle (h.product hf hg) e,fun x => ?_⟩
    have hu : (x ∘ e) ∘ Fin.castAdd n = x ∘ σ := by ext i;simp [he]
    simp only [hi,↓reduceIte,add_sub_cancel_right,join,hu]
    exact mul_le_mul_of_nonneg_left (hc' _) (h.bounded hf _).1
  refine ⟨_,h.product hf hg,fun x => ?_⟩
  simp only [hi,↓reduceIte,add_zero]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.bounded hf _).2) hc).trans
    (h.bounded (h.product hf hg) _).1

theorem sample (h : Closed G) {f : Word X m → ℝ} (hf : f ∈ G m)
    (hc : 0 ≤ c) (hg : c ∈ worst G n) (hm : 0 < m)
    (hmargin : ∀ p,law p → b^m ≤ payoff p f + clean m (m+n)-1) :
    b^m*c ∈ worst G (m+n) := by
  let I := Fin m → Fin (m+n)
  have : Nonempty I := ⟨fun _ => ⟨0,by omega⟩⟩
  have hi : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  choose r hr he using sample_one h hf hc hg
  refine ⟨_,h.uniform I r hr,fun x => ?_⟩
  have hy := mul_le_mul_of_nonneg_right (hmargin _ (empirical_law x (by omega))) hc
  apply hy.trans
  rw [empirical_payoff,← clean_frequency]
  let g (σ : I) := (f (x ∘ σ)+(if Function.Injective σ then (1:ℝ) else 0)-1)*c
  suffices hh : (Fintype.card I : ℝ)⁻¹*(∑ σ,g σ) ≤ mix r x by
    simp only [g,← sum_mul,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      mul_one,← mul_assoc,mul_sub,mul_add,inv_mul_cancel₀ hi] at hh
    exact hh
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun σ _ => he σ x)) (by positivity)

theorem hard [Nonempty X] (h : Closed G) :
    ∃ p, law p ∧ rate (prior G p) ≤ rate (worst G) := by
  by_contra! hno
  have hw := worst_regular h
  let w := rate (worst G)
  have hw' : 0 < w := hw.positive
  obtain ⟨m,hm,f,hf,he⟩ := common_game h hw' hno
  obtain ⟨p,hp,hmin⟩ := (compact_law X).exists_isMinOn (law_exists X) (continuous_payoff f).continuousOn
  have hh : w < payoff p f ^ ((m:ℝ)⁻¹) := by
    simpa only [Real.pow_rpow_inv_natCast hw'.le hm.ne'] using
      Real.rpow_lt_rpow (pow_nonneg hw'.le _) (he p hp) (by positivity : 0 < (m:ℝ)⁻¹)
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  have hpos := hw'.trans hb
  have hpow := pow_lt_pow_left₀ hb' hpos.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (le_trans (pow_nonneg hw'.le _) (he p hp).le) hm.ne'] at hpow
  have hone : b ≤ 1 := by
    by_contra! hgt
    exact (one_lt_pow₀ hgt hm.ne').not_ge (hpow.le.trans (payoff_le hp (fun x => (h.bounded hf x).2)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((clean_limit m).eventually
    (lt_mem_nhds (show b^m-payoff p f + 1 < 1 by linarith)))
  have step (n : ℕ) (hn : k ≤ m+n) (c : ℝ) (hc : 0 ≤ c) (hg : c ∈ worst G n) :
      b^m*c ∈ worst G (m+n) := by
    refine sample h hf hc hg hm (fun q hq => ?_)
    have hq' : payoff p f ≤ payoff q f := hmin hq
    have hl : b^m-payoff p f + 1 < clean m (m+n) := hk _ hn
    linarith
  obtain ⟨c,hc,hc'⟩ := hw.propagate hm k hpos.le hone step
  obtain ⟨n,hl,hn⟩ := ((hw.eventually hw'.le hb hc hc').and (eventually_gt_atTop 0)).exists
  exact hl.not_ge (hw.upper hn)

theorem comparison [Nonempty X] (h : Closed G) {p : X → ℝ} (hp : law p) :
    rate (worst G) ≤ rate (prior G p) := by
  apply csSup_le (worst_regular h).exists
  rintro a ⟨ha,n,hn,f,hf,hh⟩
  exact le_csSup (prior_regular h hp).bdd ⟨ha,n,hn,f,hf,le_payoff hp hh⟩

end DirectProduct
