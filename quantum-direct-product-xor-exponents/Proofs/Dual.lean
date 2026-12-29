module

public import Proofs.Atoms
public import Proofs.Payoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite-dimensional duality for distributional search. Separate on
a compact trace slice and homogenize the separator. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {z t : ℝ} {P : MetricForm X}

omit [Fintype Y] [Fintype A] in
theorem accepted_pos (a : Y) (hp : law p) (v : Vec X) : 0 ≤ accepted R p a v := by
  apply sum_nonneg
  intro i _
  split
  · exact mul_nonneg (hp.1 _) (sq_nonneg _)
  · exact le_rfl

omit [Fintype Y] [Fintype A] in
theorem valid.pos [Nonempty Y] (h : valid enc R p z P) (hp : law p) (v : Vec X) :
    0 ≤ P (ray v) := by
  obtain ⟨a⟩ : Nonempty Y := inferInstance
  exact (accepted_pos a hp v).trans (h.1 a v)

omit [Fintype Y] [Fintype A] in
theorem valid.upper [Nonempty Y] (h : valid enc R p z P) (hp : law p) :
    value enc R p z ≤ P 1 := by
  unfold value
  refine csInf_le ⟨0,?_⟩ ⟨P,h,rfl⟩
  rintro _ ⟨Q,hQ,rfl⟩
  simpa [show ray (1:Vec X) = 1 by ext;simp [ray]] using hQ.pos hp 1

variable {D : Y → MetricForm X}

theorem separate [Nonempty X] (hz : 0 < z) (hz' : z < 1)
    (ht : ((1 : Kernel X),t) ∉ slice enc D z) :
    ∃ L : Record X →ₗ[ℝ] ℝ, L (1,t) < 0 ∧
      ∀ v, (∃ w,report enc D z w = v) → 0 < traceF v → 0 ≤ L v := by
  obtain ⟨l,u,lt,gt⟩ := geometric_hahn_banach_point_closed (convex_slice enc D z)
    (compact_slice enc D z hz hz').isClosed ht
  let c := (Fintype.card X : ℝ)
  have hc : 0 < c := by unfold c;positivity
  let L : Record X →ₗ[ℝ] ℝ := l.toLinearMap - (u/c) • traceF
  have he (v : Record X) (hv : traceF v = c) : L v = l v-u := by
    change l v-u/c*traceF v = _
    rw [hv,div_mul_cancel₀ _ hc.ne']
  refine ⟨L,by rw [he _ (trace_unit _)];linarith,?_⟩
  rintro v ⟨w,rfl⟩ hv
  let a := c / traceF (report enc D z w)
  have ha := div_pos hc hv
  have htrace : traceF (a • report enc D z w) = c := by
    rw [map_smul,smul_eq_mul];exact div_mul_cancel₀ _ hv.ne'
  have hw : a • report enc D z w ∈ slice enc D z := by
    refine ⟨htrace,?_⟩
    simpa using report_combo enc D z w w ha.le (le_refl 0)
  have hl : 0 < L (a • report enc D z w) := by
    rw [he _ htrace];exact sub_pos.mpr (gt _ hw)
  rw [map_smul,smul_eq_mul] at hl
  exact (pos_of_mul_pos_right hl ha.le).le

theorem generic_flow [Nonempty X] [Nonempty Y] (hz : 0 < z) (hz' : z < 1)
    (ht : ∀ P : MetricForm X, (∀ a v,D a (ray v) ≤ P (ray v)) →
    (∀ i v,z^2 * P (ray (toggle enc i v)) ≤ P (ray v)) → t < P 1) :
    ∃ w, (report enc D z w).1 = 1 ∧ t ≤ (report enc D z w).2 := by
  by_contra! hno
  have h : ((1 : Kernel X),t) ∉ slice enc D z := by
    rintro ⟨_,w,hw⟩
    have hu := hno w (congrArg Prod.fst hw)
    rw [hw] at hu;exact lt_irrefl _ hu
  obtain ⟨L,neg,hL⟩ := separate hz hz' h
  let H := L.comp (LinearMap.inl ℝ (Kernel X) ℝ)
  let c := -L (0,1)
  have split (u : Kernel X) (b : ℝ) : L (u,b) = H u-c*b := by
    have hu : (u,b) = (u,(0:ℝ)) + b • ((0 : Kernel X),(1:ℝ)) := by ext <;>simp
    rw [hu,map_add,map_smul,smul_eq_mul]
    change _ = L (u,0) - -L (0,1)*b
    ring
  have ans (a : Y) (v : Vec X) : c*D a (ray v) ≤ H (ray v) := by
    by_cases h : v=0
    · simp [h,show ray (0:Vec X) = 0 by ext;simp [ray]]
    exact sub_nonneg.mp ((split _ _) ▸ hL _ (answer_report enc D z a v) (dot_pos v h))
  have hc : 0 < c := by
    obtain ⟨a⟩ : Nonempty Y := inferInstance
    obtain ⟨_,w,hw⟩ := witness_one enc D z a
    have ha := hno w (congrArg Prod.fst hw)
    rw [hw] at ha
    change D a (ray 1) < t at ha
    have he := ans a 1
    rw [show ray (1:Vec X) = 1 by ext;simp [ray]] at he ha
    rw [split] at neg
    by_contra! h0
    linarith [mul_le_mul_of_nonpos_left ha.le h0]
  have hv : (∀ a v,D a (ray v) ≤ (c⁻¹ • H) (ray v)) ∧
      ∀ i v,z^2 * (c⁻¹ • H) (ray (toggle enc i v)) ≤ (c⁻¹ • H) (ray v) := by
    constructor
    · intro a v
      rw [LinearMap.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hc]
      exact ans a v
    intro i v
    by_cases he : v=0
    · subst v
      simp [show toggle enc i (0:Vec X) = 0 by ext;simp [toggle],show ray (0:Vec X) = 0 by ext;simp [ray]]
    have hu := hL _ (query_report enc D z i v)
      (by rw [call_trace];exact mul_pos (by nlinarith) (dot_pos v he))
    rw [called,split,map_sub,map_smul,smul_eq_mul,mul_zero,sub_zero] at hu
    rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hu) (by positivity)
  have he := ht _ hv.1 hv.2
  rw [LinearMap.smul_apply,smul_eq_mul,lt_inv_mul_iff₀ hc] at he
  rw [split] at neg
  linarith


def rewards (R : X → Y → Prop) (p : Vec X) (a : Y) : MetricForm X where
  toFun H := ∑ x,if R x a then p x*H x x else 0
  map_add' _ _ := by simp [mul_add,ite_add_zero,sum_add_distrib]
  map_smul' c _ := by simp [mul_left_comm _ c,mul_sum,mul_ite]

theorem flow_exists [Nonempty X] [Nonempty Y] (hp : law p) (hz : 0 < z) (hz' : z < 1)
    (ht : t < value enc R p z) :
    ∃ w, (report enc (rewards R p) z w).1 = 1 ∧ t ≤ (report enc (rewards R p) z w).2 := by
  refine generic_flow hz hz' ?_
  intro P ha hb
  exact ht.trans_le (valid.upper ⟨by simpa [rewards,accepted,ray,sq] using ha,hb⟩ hp)

end DirectProduct
