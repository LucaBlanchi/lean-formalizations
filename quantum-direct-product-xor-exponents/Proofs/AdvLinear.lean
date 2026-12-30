module

public import Proofs.AdvRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quadratic forms for additive adversary duality. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical
variable {X A : Type} [Fintype X] {H : End X} {F : Vec X} {enc : X → Cube A}

def basisVec (x : X) : Vec X := fun y => if y=x then 1 else 0

@[simp] theorem dot_basis (v : Vec X) (x : X) : dot v (basisVec x) = v x := by
  simp [dot,basisVec]

omit [Fintype X] in
theorem diag_basis (v : Vec X) (x : X) :
    diag v (basisVec x) = v x • basisVec x := by
  ext j
  by_cases h : j=x <;> simp [h,diag,basisVec]

theorem adv_diag (h : admissible enc F H) (hf : ∀ i,F i*F i=1) (x : X) :
    H (basisVec x) x = 0 := by
  have he := h.2.1 (basisVec x)
  rw [diag_basis,map_smul] at he
  have eq : F x * H (basisVec x) x = -(F x * H (basisVec x) x) := congrFun he x
  exact (mul_eq_zero.mp (show F x * H (basisVec x) x = 0 by linarith)).resolve_left
    (left_ne_zero_of_mul (by rw [hf];norm_num))

theorem adv_entry (h : admissible enc F H) (hf : ∀ i,F i*F i=1)
    (hi : Function.Injective enc) (x y : X) : |H (basisVec x) y| ≤ 1 := by
  by_cases e : x=y
  · subst y; simp [adv_diag h hf]
  obtain ⟨i,he⟩ := Function.ne_iff.mp (hi.ne e)
  let a := phase (enc x) (some i)
  have he' : phase (enc y) (some i) = -a := by
    unfold a phase
    cases ex : enc x i <;> cases ey : enc y i <;> simp_all
  have test (c : ℝ) :
      4*c*H (basisVec x) y ≤ 2*(1+c*c) := by
    let u := basisVec x + c • basisVec y
    have hu : toggle enc i u = a • (basisVec x - c • basisVec y) := by
      change diag (fun t => phase (enc t) (some i)) (basisVec x + c • basisVec y) = _
      rw [map_add,map_smul,diag_basis,diag_basis]
      ext j
      simp only [he',a,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring
    have hxy : H (basisVec y) x = H (basisVec x) y := by
      rw [← dot_basis (H (basisVec y)) x,h.1,dot_comm,dot_basis]
    have ha : a*a=1 := phase_sq _ _
    have ht := h.2.2 i u
    rw [hu,map_smul,dot_scale,scale_right,← mul_assoc,ha,one_mul] at ht
    have hv : dot u u = 1+c*c := by
      simp [u,basisVec,dot,e,Ne.symm e,mul_add,add_mul,sum_add_distrib]
    rw [hv] at ht
    simp only [u,map_add,map_smul,map_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,add_right,sub_right,
      scale_right,dot_basis,hxy,adv_diag h hf] at ht
    linarith
  exact abs_le.mpr ⟨by linarith [test (-1)],by linarith [test 1]⟩

theorem adv_bounded (hi : Function.Injective enc) (hf : ∀ i,F i*F i=1) :
    BddAbove {a : ℝ | ∃ H, admissible enc F H ∧ ∃ v, 0 < dot v v ∧ a * dot v v = dot (H v) v} := by
  refine ⟨1+(Fintype.card X:ℝ)^2,?_⟩
  rintro a ⟨H,h,v,hv,he⟩
  have hb (x : X) : dot (H (basisVec x)) (H (basisVec x)) ≤ (Fintype.card X:ℝ) := by
    simpa [dot,sq] using sum_le_sum (s:=univ) (fun y _ =>
      pow_le_pow_left₀ (abs_nonneg _) (adv_entry h hf hi x y) 2)
  have hu : dot (H v) (H v) ≤ (Fintype.card X:ℝ)^2*dot v v := by
    have ht (x : X) : H v x * H v x ≤ (Fintype.card X:ℝ)*dot v v := by
      rw [←dot_basis (H v) x,h.1,dot_comm,←sq]
      exact (dot_bound _ _).trans (mul_le_mul_of_nonneg_right (hb x) hv.le)
    simpa [sq,mul_assoc,dot] using sum_le_sum (s:=univ) (fun i _ => ht i)
  have h₀ := dot_nonneg (H v - v)
  rw [dot_sub,sub_right,sub_right,dot_comm v (H v)] at h₀
  apply le_of_mul_le_mul_right _ hv
  nlinarith only [he,h₀,hu,hv]

def symPair (F v w : Vec X) : Kernel X :=
  fun i j => (1-F i*F j) * (v i*w j+w i*v j)/2

def advOp (F d : Vec X) (P : MetricForm X) : End X where
  toFun := fun v i => P (symPair F (diag d v) (diag d (basisVec i)))
  map_add' u v := by
    ext i
    simp only [map_add,Pi.add_apply]
    rw [← map_add P]
    apply congrArg P
    ext x y
    simp [symPair]
    ring
  map_smul' c v := by
    ext i
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    rw [← map_smul P]
    apply congrArg P
    ext x y
    simp [symPair]
    ring

theorem advOp_dot (d : Vec X) (P : MetricForm X) (u v : Vec X) :
    dot (advOp F d P u) v = P (symPair F (diag d u) (diag d v)) := by
  change ∑ i,P (symPair F (diag d u) (diag d (basisVec i))) * v i = _
  simp_rw [mul_comm _ (v _),← smul_eq_mul,←map_smul,←map_sum]
  apply congrArg P
  ext i j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,symPair,diag,LinearMap.coe_mk,
    AddHom.coe_mk,basisVec]
  simp only [mul_add,add_div,mul_ite,ite_mul,ite_div,zero_div,zero_mul,mul_zero,
    sum_add_distrib,Finset.sum_ite_eq,mem_univ,ite_true]
  ring

theorem advOp_self (F d : Vec X) (P : MetricForm X) : self (advOp F d P) := by
  intro u v
  rw [dot_comm u,advOp_dot,advOp_dot]
  apply congrArg P
  ext i j;simp [symPair,add_comm]

theorem advOp_anti (hf : ∀ i,F i*F i=1) (d : Vec X) (P : MetricForm X) (v : Vec X) :
    advOp F d P (diag F v) = -diag F (advOp F d P v) := by
  ext i
  rw [← dot_basis (advOp F d P (diag F v)) i,advOp_dot]
  change _ = -(F i * advOp F d P v i)
  rw [← dot_basis (advOp F d P v) i,advOp_dot,← neg_mul,← smul_eq_mul,←map_smul]
  apply congrArg P
  ext x y
  simp [symPair,diag,basisVec]
  split_ifs with h k <;> subst_vars <;>
    simp [hf] <;> ring_nf <;> simp [show ∀ x,F x^2=1 from fun x => by rw [sq,hf]]

end DirectProduct.Layers
