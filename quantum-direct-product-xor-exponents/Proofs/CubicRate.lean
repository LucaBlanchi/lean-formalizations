module

public import Proofs.CubicUpper
public import Proofs.Above
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A query upper bound and the identification of the leading term. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Layers Clock Filter Topology
open scoped Classical
variable {X A : Type} [Fintype X] [Nonempty X] [Fintype A]
  {enc : X → Cube A} {F : Vec X} {D ε : ℝ}

theorem decision_upper (hi : Function.Injective enc) (hf : ∀ i,F i*F i=1) (he : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ᶠ k in atTop,∃ q,IsLeast (budgets enc F ε k) q ∧
      (q:ℝ) ≤ signedAdv enc F * k/2 + C*third k := by
  obtain ⟨K,hK,hs⟩ := Counting.general_upper hi hf (2*ε) (by positivity)
  refine ⟨K/2+1,by positivity,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with k h hn
  obtain ⟨t,ht,f,hf,hw⟩ := h
  have hb : (t+1)/2 ∈ budgets enc F ε k :=
    ⟨f,measurement.mp (two_way.mpr (hf.pad (by omega))),hw⟩
  have hem : (budgets enc F ε k).Nonempty := ⟨_,hb⟩
  let q := sInf (budgets enc F ε k)
  have hq : IsLeast (budgets enc F ε k) q :=
    ⟨Nat.sInf_mem hem,fun _ => Nat.sInf_le⟩
  refine ⟨q,hq,?_⟩
  have hq' := hq.2 hb
  have hc : (2:ℝ)*q ≤ t+1 := by exact_mod_cast (show 2*q ≤ t+1 by omega)
  linarith [third_ge hn]

theorem cubicCost.coefficient (h : cubicCost enc F D) (hi : Function.Injective enc)
    (hf : ∀ i,F i*F i=1) (hd : 0 ≤ D) : signedAdv enc F = D := by
  obtain ⟨ε₀,h₀,he⟩ := h
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min h₀ (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨c,C,hc,_,hb⟩ := he ε hε (lt_min_iff.mp hε').1
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_between h
    obtain ⟨a,ha,ha',hh⟩ := below_exp hf (hd.trans hr.le) hr'
    have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    obtain ⟨k,⟨q,hq,_,hqu⟩,hl,hu,ht⟩ :=
      (hb.and (hh.and (hm.and (third_slack hr (2*C))))).exists
    obtain ⟨f,hf',hs⟩ := hq.1
    have hq' : 2*q ≤ 2*⌈r*k/2⌉₊ := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      push_cast
      linarith only [ht,hqu,Nat.le_ceil (r*k/2)]
    have hv := hl (1-2*ε) ⟨f,two_way.mpr ((two_way.mp (measurement.mpr hf')).pad hq'),hs⟩
    linarith [(lt_min_iff.mp hε').2]
  by_contra! h
  obtain ⟨K,_,hk⟩ := decision_upper hi hf hε
  obtain ⟨k,⟨q,hq,hql,_⟩,⟨q',hq',hqu⟩,hs,hn⟩ :=
    (hb.and (hk.and ((third_slack h (2*K)).and (eventually_gt_atTop 0)))).exists
  have hh : q' = q := hq'.unique hq
  subst q'
  linarith only [hs,hql,hqu,mul_pos hc (lt_of_lt_of_le one_pos (third_ge hn))]

end DirectProduct
