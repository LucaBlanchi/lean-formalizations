module

public import Proofs.FormLift
public import Proofs.Search
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any feasible quadratic form controls the entire query history. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A W : Type} [Fintype X] [Nonempty Y]
  {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {z : ℝ} {P : MetricForm X}

theorem valid.unit_pos (h : valid enc R p z P) (hp : law p) : 0 ≤ P 1 := by
  have he : ray (fun _ : X => 1) = 1 := by ext; simp [ray]
  simpa only [he] using h.pos hp (fun _ => 1)

theorem pure_price [Fintype W] {v : Cube A → Vec W} {t : ℕ}
    (h : valid enc R p z P) (hp : law p) (hz : z^2 ≤ 1) (hv : Pure A W t v) :
    (z^2)^t * P (gram (fun x => v (enc x))) ≤ P 1 := by
  induction hv with
  | start a ha =>
    have e : gram (fun _ : X => a) = 1 := by ext;exact ha
    rw [e,pow_zero,one_mul]
  | @free q v hv G ih =>
    have e : gram (fun x => G.act (v (enc x))) = gram (fun x => v (enc x)) := by ext;exact G.preserve _ _
    rw [e];exact ih
  | @query q v hv a ih =>
    rw [pow_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ih
    rw [gram_eval,gram_eval,mul_sum]
    refine sum_le_sum fun w _ => ?_
    cases e : a w with
    | none =>
      simp only [e,phase,one_mul]
      exact mul_le_of_le_one_left (h.pos hp _) hz
    | some i => simp only [e];exact h.2 i (fun x => v (enc x) w)

theorem search_price {n q : ℕ} {f : Word X n → ℝ} (h : valid enc R p z P)
    (hp : law p) (hz : z^2 ≤ 1) (hf : Search enc R n q f) :
    (z^2)^q * payoff p f ≤ (P 1)^n := by
  obtain ⟨Q,hQ,hq⟩ := iterate h hp n
  induction hf with
  | pure W t ht v hv o =>
    rw [← hq]
    refine le_trans ?_ (pure_price hQ (masses_law hp n) hz hv)
    refine mul_le_mul (pow_le_pow_of_le_one (sq_nonneg _) hz ht) ?_
      (le_payoff hp fun x => (Search.bounded (.pure W t ht v hv o) x).1) (by positivity)
    rw [gram_eval]
    refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) (fun w _ => hQ.1 (o w)
      (fun x => v (codes enc n x) w)))
    simp only [payoff,success,mul_sum,mul_ite,mul_zero,accepted,codes,rights,masses]
    rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_;congr 1
  | random I f _ ih =>
    rw [payoff_mix,mul_left_comm, mul_sum]
    have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [inv_mul_le_iff₀ hi]
    simpa using sum_le_sum (s:=univ) (fun i _ => ih i)

def diagCost (p : Vec X) : MetricForm X where
  toFun H := ∑ x,p x * H x x
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum,mul_left_comm]

omit [Nonempty Y] in
theorem diag_valid (enc : X → Cube A) (R : X → Y → Prop) (hp : law p) (hz : z^2 ≤ 1) :
    valid enc R p z (diagCost p) := by
  constructor
  · intro a v
    refine sum_le_sum fun x _ => ?_
    simp only [ray,←sq]
    split
    · exact le_rfl
    · exact mul_nonneg (hp.1 x) (sq_nonneg _)
  intro i v
  simp only [diagCost,LinearMap.coe_mk,AddHom.coe_mk,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp only [ray,toggle,mul_mul_mul_comm (phase _ _) _ (phase _ _),phase_sq,one_mul]
  exact mul_le_of_le_one_left (mul_nonneg (hp.1 _) (mul_self_nonneg _)) hz

theorem upper_price [Fintype Y] (ok : ∀ x,∃ y,R x y) (hp : law p)
    {r : ℝ} (hr : 0 ≤ r) (hz : 0 < z) (hz' : z ≤ 1) :
    (z^2)^r * rate (prior (tasks enc R r) p) ≤ value enc R p z := by
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz.le hz'
  refine le_csInf ⟨_,_,diag_valid enc R hp hz2,rfl⟩ ?_
  rintro _ ⟨P,hP,rfl⟩
  have hpos : 0 < (z^2)^r := by positivity
  rw [← le_div_iff₀' hpos]
  refine csSup_le (prior_regular (closed_search enc ok hr) hp).exists ?_
  rintro b ⟨hb,n,hn,f,hf,hle⟩
  rw [le_div_iff₀' hpos]
  refine le_of_pow_le_pow_left₀ hn.ne' (hP.unit_pos hp) ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity)]
  have he := search_price hP hp hz2 hf
  refine le_trans (mul_le_mul ?_ hle (by positivity) (by positivity)) he
  rw [← Real.rpow_natCast (z^2) ⌊r*n⌋₊]
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hz2
    (Nat.floor_le (a:=r*n) (by positivity))

end DirectProduct
