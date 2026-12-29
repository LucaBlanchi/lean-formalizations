module

public import Proofs.AdvPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Strict exponential decay below the signed adversary value. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X A : Type} [Fintype X] {H : End X} {F x y v : Vec X} {enc : X → Cube A} {c s z a r : ℝ}


open Filter Topology
def small (a z : ℝ) := (1-z^2)/a

theorem near_slope {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 1) (ha : 0 < d)
    (hc : 2 < a) (c : ℝ) :
    ∃ z,0 < z ∧ z < 1 ∧ f z < f 1 ∧ small a z * c * a ≤ a - 2 := by
  have ht := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  have he : ContinuousAt (fun z => small a z * c * a) 1 := by unfold small;fun_prop
  have hu := he.continuousWithinAt (s:=Set.Iio 1) |>.tendsto
  have h₀ : small a 1 * c * a < a - 2 := by simp [small,hc]
  have h₁ : ∀ᶠ z : ℝ in 𝓝[<] 1, 0 < z := eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds one_pos)
  have h₂ : ∀ᶠ z : ℝ in 𝓝[<] 1, z < 1 := self_mem_nhdsWithin
  obtain ⟨z,hz,hz',hp,hs⟩ := (h₁.and (h₂.and
      ((ht.eventually (lt_mem_nhds ha)).and (hu.eventually (gt_mem_nhds h₀))))).exists
  change 0 < slope f 1 z at hp
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hz'),zero_mul] at hp
  exact ⟨z,hz,hz',sub_neg.mp hp,le_of_lt hs⟩

theorem perturb_slope (hv : 0 < dot v v) (a c r : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ (-r) * (q H c (small a z) v / dot v v))
      (2/a*(dot (H v) v/dot v v)-r) 1 := by
  have d := hasDerivAt_id' (1:ℝ)
  have ds := ((d.pow 2).const_sub 1).div_const a
  have du := (((ds.pow 2).mul_const c).const_add 1).mul_const (dot v v)
  have dv := (du.sub (ds.mul_const (dot (H v) v))).div_const (dot v v)
  have h := (d.rpow_const (p:=-r) (Or.inl one_ne_zero)).mul dv
  simp [hv.ne'] at h
  convert h using 1
  · ext;rfl
  ring

theorem below_witness (ha : admissible enc F H) (hf : ∀ i,F i*F i=1) (hv : 0 < dot v v)
    (hr : 0 ≤ r) (ht : r < dot (H v) v/dot v v) :
    biasRate enc (signed (marginalOf v) F) r < 1 := by
  obtain ⟨c,hc⟩ := finite_bound H ha.1
  let ρ := dot (H v) v/dot v v
  let a := 2+(ρ-r)/(r+1)
  have hp : 0 < ρ-r := sub_pos.mpr ht
  have ha' : 2 < a := lt_add_of_pos_right _ (by positivity)
  have hpa : 0 < a := by linarith
  have hd : 0 < 2/a*ρ-r := by
    rw [sub_pos,div_mul_eq_mul_div,lt_div_iff₀ hpa]
    unfold a
    field_simp
    nlinarith only [hp,mul_pos hp (by linarith : 0 < r+1)]
  obtain ⟨z,hz,hz',hle,hs⟩ := near_slope (perturb_slope (H:=H) hv a c r) hd ha' c
  have hu : 0 < small a z := div_pos (by nlinarith) hpa
  have he : 1-z^2 = a*small a z := by unfold small;field_simp
  have hm := perturb_coh ha hf hc hv hu hpa he hs
  have hh : (1:ℝ)^(-r) * (q H c (small a 1) v / dot v v) = 1 := by
    simp [q,small,hv.ne']
  refine lt_of_le_of_lt ?_ (hle.trans_eq hh)
  refine le_trans (csInf_le ⟨0,?_⟩ ⟨z,hz,hz',rfl⟩) (mul_le_mul_of_nonneg_left hm (by positivity))
  rintro _ ⟨t,ht,_,rfl⟩
  positivity

theorem below_adversary [Nonempty X] (hf : ∀ i,F i*F i=1) (hr : 0 ≤ r)
    (hlt : r < signedAdv enc F) : ∃ p, law p ∧ biasRate enc (signed p F) r < 1 := by
  have hn : Set.Nonempty {a : ℝ | ∃ H, admissible enc F H ∧ ∃ v, 0 < dot v v ∧ a * dot v v = dot (H v) v} := by
    refine ⟨0,0,⟨by intro u v;simp,by intro v;simp,?_⟩,1,?_,by simp⟩
    · intro i v;simp;exact dot_nonneg _
    · exact dot_pos _ one_ne_zero
  obtain ⟨d,⟨H,ha,v,hv,he⟩,hd⟩ := exists_lt_of_lt_csSup hn hlt
  exact ⟨_,marg_law hv,below_witness ha hf hv hr (by rw [←he,mul_div_cancel_right₀ _ hv.ne'];exact hd)⟩

theorem below_exp [Nonempty X] (hf : ∀ i,F i*F i=1) (hr : 0 ≤ r)
    (hlt : r < signedAdv enc F) : ∃ c : ℝ,0 < c ∧ c < 1 ∧
      ∀ᶠ n in atTop, ∀ a ∈ worstBias enc F r n, a ≤ c^n := by
  obtain ⟨p,hp,he⟩ := below_adversary hf hr hlt
  obtain ⟨c,hc,hc'⟩ := exists_between he
  have hn := (bias_lower _ _ _).trans_lt hc
  refine ⟨c,hn,hc',?_⟩
  filter_upwards [upper_decay hr hc,eventually_gt_atTop 0] with n hu h₀
  rintro a ⟨f,hf',hs⟩
  have he : a ∈ priorBias enc (signed p F) r n := ⟨f,hf',by rw [payoff_signed];exact le_payoff hp hs⟩
  have hb := priorBias_bdd enc hp hf r n
  have hnon := le_csSup hb (priorBias_nonneg _ _ _ _)
  have hd := pow_le_pow_left₀ (show 0 ≤ root (priorBias enc (signed p F) r) n by unfold root;positivity)
    hu.le n
  unfold root at hd
  rw [←Real.rpow_mul_natCast hnon,inv_mul_cancel₀ (by positivity),Real.rpow_one] at hd
  exact (le_csSup hb he).trans hd

end DirectProduct.Layers
