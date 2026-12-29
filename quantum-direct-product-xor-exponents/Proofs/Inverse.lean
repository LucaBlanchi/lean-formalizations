module

public import Proofs.Exact
public import Proofs.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The inverse optimization is the threshold at which the exponential
base crosses the prescribed target. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X Y A : Type} [Fintype X] [Fintype A] [Fintype Y] [Nonempty Y]
    {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {r a z : ℝ}

theorem afford (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y) (hp : law p)
    (hz : 0 < z) (hz' : z < 1) :
    (z^2)^Fintype.card A ≤ value enc R p z := by
  obtain ⟨f,hf,hh⟩ := exact_search he ok 1
  have ht := prior_regular (closed_search enc ok (show (0:ℝ) ≤ Fintype.card A by positivity)) hp
  have hx : f ∈ tasks enc R (Fintype.card A) 1 := by simpa [tasks] using hf
  have hw := ht.exponential (by decide : 0 < 1)
    (show (1:ℝ) ∈ prior (tasks enc R (Fintype.card A)) p 1 from ⟨f,hx,le_payoff hp fun x => (hh x).ge⟩) zero_le_one
  rw [pow_one] at hw
  refine le_trans ?_ (upper_price ok hp (by positivity) hz hz'.le (enc:=enc) (r:=Fintype.card A))
  rw [Real.rpow_natCast]
  exact le_mul_of_one_le_right (by positivity) hw

omit [Fintype A] [Fintype Y] [Nonempty Y] in
theorem value_le (enc : X → Cube A) (R : X → Y → Prop) (hp : law p)
    (hz : 0 < z) (hz' : z < 1) [Nonempty Y] :
    value enc R p z ≤ 1 := by
  unfold value
  refine csInf_le ⟨0,?_⟩ ⟨diagCost p,diag_valid _ _ hp (pow_le_one₀ hz.le hz'.le),?_⟩
  · rintro _ ⟨P,hP,rfl⟩;exact hP.unit_pos hp
  simp [diagCost,hp.2]

theorem quotient_iff (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y) (hp : law p)
    (ha : 0 < a) (hz : 0 < z) (hz' : z < 1) :
    (Real.log a - Real.log (value enc R p z)) / (-2 * Real.log z) ≤ r ↔
      (z^2)^r * a ≤ value enc R p z := by
  have hl := Real.log_neg hz hz'
  have hv := lt_of_lt_of_le (by positivity) (afford he ok hp hz hz')
  rw [div_le_iff₀ (by linarith : 0 < -2 * Real.log z),
    ← Real.log_le_log_iff (by positivity : 0 < (z^2)^r * a) hv,Real.log_mul (by positivity) ha.ne',
    Real.log_rpow (by positivity),Real.log_pow]
  push_cast
  constructor <;>intro <;>linarith

theorem alberti_bounds (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y) (hp : law p)
    (ha : 0 < a) (ha' : a < 1) :
    0 ≤ alberti enc R p a ∧ alberti enc R p a ≤ Fintype.card A ∧
    ∀ z : ℝ,0 < z → z < 1 → (z^2)^(alberti enc R p a)*a ≤ value enc R p z := by
  let S := {c | ∃ z : ℝ,0 < z ∧ z < 1 ∧ c = (Real.log a - Real.log (value enc R p z)) / (-2 * Real.log z)}
  have upper : (Fintype.card A : ℝ) ∈ upperBounds S := by
    rintro _ ⟨z,hz,hz',rfl⟩
    rw [quotient_iff he ok hp ha hz hz',Real.rpow_natCast]
    exact (mul_le_of_le_one_right (by positivity) ha'.le).trans (afford he ok hp hz hz')
  have bdd : BddAbove S := ⟨_,upper⟩
  refine ⟨?_,csSup_le ⟨_,1/2,by norm_num,by norm_num,rfl⟩ upper,fun z hz hz' =>
    (quotient_iff he ok hp ha hz hz').mp (le_csSup bdd ⟨z,hz,hz',rfl⟩)⟩
  by_contra! h
  let d := alberti enc R p a
  let t := -(Real.log a)/(2*d) - 1
  have hd : d < 0 := h
  have ht : t < 0 := by
    have := div_neg_of_pos_of_neg (neg_pos.mpr (Real.log_neg ha ha')) (show 2*d < 0 by linarith)
    unfold t;linarith
  let z := Real.exp t
  have hz : 0 < z := Real.exp_pos _
  have hz' : z < 1 := Real.exp_lt_one_iff.mpr ht
  have hv := lt_of_lt_of_le (by positivity) (afford he ok hp hz hz')
  have hl := Real.log_nonpos hv.le (value_le enc R hp hz hz')
  have hq : (Real.log a - Real.log (value enc R p z)) / (-2 * Real.log z) ≤ d :=
    le_csSup bdd ⟨z,hz,hz',rfl⟩
  unfold z at hq
  rw [Real.log_exp,div_le_iff₀ (by linarith : 0 < -2 * t)] at hq
  have heq : t*(2*d) = -(Real.log a) - 2*d := by
    unfold t;rw [sub_mul,div_mul_cancel₀ _ (by linarith),one_mul]
  unfold z at hl
  linarith

theorem alberti_lower (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y) (hp : law p)
    (ha : 0 < a) (hr : 0 ≤ r) (ht : a ≤ rate (prior (tasks enc R r) p)) :
    alberti enc R p a ≤ r := by
  refine csSup_le ⟨_,1/2,by norm_num,by norm_num,rfl⟩ ?_
  rintro _ ⟨z,hz,hz',rfl⟩
  rw [quotient_iff he ok hp ha hz hz']
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (upper_price ok hp hr hz hz'.le)

theorem alberti_strict [Nonempty X] (he : Function.Injective enc) (ok : ∀ x,∃ y,R x y) (hp : law p)
    (ha : 0 < a) (ha' : a < 1) (hr : alberti enc R p a < r) :
    a < rate (prior (tasks enc R r) p) := by
  obtain ⟨h0,_,h⟩ := alberti_bounds he ok hp ha ha'
  let c := alberti enc R p a
  have hc : 0 < r-c := sub_pos.mpr hr
  let N := Fintype.card A
  have hL : Tendsto (fun u : ℝ => (u^2)^N) (𝓝[<] 1) (𝓝 1) := by
    have H : Continuous (fun u : ℝ => (u^2)^N) := by fun_prop
    simpa using (H.continuousWithinAt (x:=(1:ℝ)) (s:=Set.Iio 1)).tendsto
  obtain ⟨u,hu,hu',hua⟩ := ((show ∀ᶠ u in 𝓝[<] (1:ℝ),0 < u from
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)).and
    ((show ∀ᶠ u in 𝓝[<] (1:ℝ),u < 1 from self_mem_nhdsWithin).and
    (hL.eventually (eventually_gt_nhds ha')))).exists
  have hh : (u^2)^(r-c) < 1 := Real.rpow_lt_one (sq_nonneg _) (by nlinarith) hc
  have he' : a < a / ((u^2)^(r-c)) := by
    rw [lt_div_iff₀ (by positivity)]
    exact mul_lt_of_lt_one_right ha hh
  refine lt_of_lt_of_le (lt_min hua he') (close_price ok hp (h0.trans hr.le) ?_)
  intro z hz hz'
  rcases le_total u z with hzU|hzU
  · have hN : (u^2)^N ≤ value enc R p z := le_trans
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hu.le hzU _) N) (afford he ok hp hz hz')
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
    exact le_trans (mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (sq_nonneg _)
      (pow_le_one₀ hz.le hz'.le) (h0.trans hr.le))) hN
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
  refine le_trans ?_ (h z hz hz')
  have e : (z^2)^r = (z^2)^c * (z^2)^(r-c) := by rw [← Real.rpow_add (by positivity)];ring_nf
  rw [e,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm a]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg _)
    (pow_le_pow_left₀ hz.le hzU _) hc.le) ha.le

end DirectProduct
