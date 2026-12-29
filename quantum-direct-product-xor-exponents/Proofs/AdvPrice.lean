module

public import Proofs.AdvPerturb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! From a signed adversary to a single-letter feasible price with controlled derivative. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {X A : Type} [Fintype X] {H : End X} {F x y v : Vec X} {enc : X → Cube A} {c s z a r : ℝ}


theorem q_step (ha : admissible enc F H) (hb : bounded H c) (hs : 0 < s) (ha' : 0 < a)
    (he : 1-z^2 = a*s) (hε : s*c*a ≤ a-2) (i : A) (v : Vec X) :
    z^2 * q H c s (toggle enc i v) ≤ q H c s v := by
  let w := toggle enc i v
  have hw : dot w w = dot v v := by
    unfold dot;apply sum_congr rfl;intro j _
    simp only [w,toggle,mul_mul_mul_comm (phase _ _) (v j) _ _,phase_sq,one_mul]
  have h := (hb.2 w).2
  rw [hw] at h
  have hc : 0 ≤ c := by linarith [hb.1]
  have hv := dot_nonneg v
  have er : z^2=1-a*s := by linarith
  change z^2 * q H c s w ≤ _
  rw [q,q,hw,er]
  have hd : dot (H v) v - dot (H w) w ≤ 2*dot v v := ha.2.2 i v
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a*s^2 by positivity),
    mul_le_mul_of_nonneg_left hd hs.le,mul_le_mul_of_nonneg_right hε (show 0 ≤ s*dot v v by positivity),
    show 0 ≤ a*s^3*c*dot v v by positivity]

def marginalOf (v : Vec X) : Vec X := fun j => v j * v j / dot v v

theorem marg_law (hv : 0 < dot v v) : law (marginalOf v) := by
  refine ⟨fun i => div_nonneg (mul_self_nonneg _) hv.le,?_⟩
  unfold marginalOf;simp only [div_eq_mul_inv,←sum_mul];exact mul_inv_cancel₀ hv.ne'

def perturb (H : End X) (c s : ℝ) (v : Vec X) : MetricForm X :=
  (q H c s v / (dot v v)^2) •
    evalForm ((diag v).comp (((1+s^2*c) • (LinearMap.id : End X) - s • H).comp (diag v)))

theorem perturb_value (H : End X) (c s : ℝ) (v x : Vec X) :
    perturb H c s v (ray x) = q H c s v / (dot v v)^2 * q H c s (diag v x) := by
  rw [perturb,LinearMap.smul_apply,smul_eq_mul,evalRay,LinearMap.comp_apply,
    show ∀ y, dot (diag v y) x = dot y (diag v x) by intro y;simp [dot,mul_left_comm,mul_comm],
    LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    dot_sub,dot_scale,dot_scale]
  rfl

theorem perturb_price (ha : admissible enc F H) (hf : ∀ i,F i*F i=1) (hb : bounded H c)
    (hv : 0 < dot v v) (hs : 0 < s) (ha' : 0 < a)
    (he : 1-z^2 = a*s) (hε : s*c*a ≤ a-2) :
    cohValid enc (signed (marginalOf v) F) z (perturb H c s v) := by
  constructor
  · intro x
    have hh : dot (signed (marginalOf v) F) x = dot (diag v x) (diag F v) / dot v v := by
      unfold dot;rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl;intro i _
      simp [signed,marginalOf,dot];ring
    rw [hh,div_pow,perturb_value,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (q_test ha hf hb hv _) (sq_nonneg _)
  intro i x
  have he' : diag v (toggle enc i x) = toggle enc i (diag v x) := by ext;simp [toggle,mul_left_comm]
  rw [perturb_value,perturb_value,he',mul_left_comm]
  exact mul_le_mul_of_nonneg_left (q_step ha hb hs ha' he hε i _)
    (div_nonneg (q_pos hb hv).le (sq_nonneg _))

theorem perturb_coh (ha : admissible enc F H) (hf : ∀ i,F i*F i=1) (hb : bounded H c)
    (hv : 0 < dot v v) (hs : 0 < s) (ha' : 0 < a)
    (he : 1-z^2 = a*s) (hε : s*c*a ≤ a-2) :
    Real.sqrt (cohValue enc (signed (marginalOf v) F) z) ≤ q H c s v / dot v v := by
  rw [Real.sqrt_le_iff]
  refine ⟨div_nonneg (q_pos hb hv).le hv.le,?_⟩
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro a ⟨P,hP,rfl⟩
    rw [show (1:Kernel X) = ray 1 by ext;simp [ray]]
    exact (sq_nonneg _).trans (hP.1 1)
  refine ⟨_,perturb_price ha hf hb hv hs ha' he hε,?_⟩
  rw [show (1:Kernel X) = ray 1 by ext;simp [ray],perturb_value,show diag v 1 = v by ext;simp]
  ring

end DirectProduct.Layers
