module

public import Proofs.Dual
import Mathlib.Tactic.Linarith

/-! Positive tensor contraction by one label form. The other label
space may be arbitrarily large but finite. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A U V T : Type} [Fintype X] [Fintype U]
  {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X} {z : ℝ} {P : MetricForm X}

def positive (P : MetricForm X) := ∀ v,0 ≤ P (ray v)

def average (u v : Vec X) : Kernel X := fun x y => (u x*v y+v x*u y)/2

def reduce (P : MetricForm X) (v : U → Vec X) : Kernel U :=
  fun i j => P (average (v i) (v j))


omit [Fintype X] in
theorem reduce_psd (P : MetricForm X) (hp : positive P) (v : U → Vec X) : psd (reduce P v) := by
  constructor
  · intro i j
    unfold reduce
    congr 1;ext;simp [average,add_comm]
  intro a
  let w (x) := ∑ i,a i * v i x
  have he : ray w = ∑ i,∑ j,(a i * a j) • average (v i) (v j) := by
    ext x y
    have hu : ∑ i,∑ j,a i*a j*(v i x*v j y) = w x*w y := by
      unfold w
      rw [Fintype.sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hv : ∑ i,∑ j,a i*a j*(v j x*v i y) = w x*w y := by
      rw [sum_comm]
      exact Eq.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        congrArg (· * _) (mul_comm _ _)) hu
    simp only [ray,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,average]
    calc
      _ = ((∑ i,∑ j,a i*a j*(v i x*v j y)) + (∑ i,∑ j,a i*a j*(v j x*v i y)))*2⁻¹ := by
        rw [hu,hv];ring
      _ = _ := by
        rw [← sum_add_distrib,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib,sum_mul]
        exact sum_congr rfl fun _ _ => by ring
  have ht := hp w
  rw [he,map_sum] at ht
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  refine ht.trans_eq ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold reduce;ring

omit [Fintype X] [Fintype U] in
theorem reduce_diag (P : MetricForm X) (v : U → Vec X) (i : U) :
    reduce P v i i = P (ray (v i)) := by
  unfold reduce;congr 1;ext;simp [average,ray]

theorem positive_psd (hp : positive P) {H : Kernel X} (h : psd H) : 0 ≤ P H := by
  obtain ⟨v,rfl⟩ := factor h
  rw [gram_eval]
  exact sum_nonneg fun _ _ => hp _

theorem valid.psd (h : valid enc R p z P) (a : Y) {H : Kernel X} (hh : DirectProduct.psd H) :
    (∑ x,if R x a then p x*H x x else 0) ≤ P H := by
  obtain ⟨v,rfl⟩ := factor hh
  rw [gram_eval]
  have hu := sum_le_sum (s:=univ) (fun i _ => h.1 a (fun x => v x i))
  refine le_trans (le_of_eq ?_) hu
  simp only [accepted]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : R x a <;>simp [hx,gram,dot,mul_sum,pow_two]

def switchForm (enc : X → Cube A) (i : A) (P : MetricForm X) : MetricForm X where
  toFun H := P (fun x y => signAt enc i x * signAt enc i y * H x y)
  map_add' u v := by
    rw [← map_add]
    congr 1;ext;simp [mul_add]
  map_smul' c w := by
    rw [← map_smul]
    congr 1;ext;simp [mul_left_comm]

omit [Fintype X] in
theorem switch_ray (enc : X → Cube A) (i : A) (P : MetricForm X) (v : Vec X) :
    switchForm enc i P (ray v) = P (ray (toggle enc i v)) := by
  simp only [switchForm,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1;ext;simp [signAt,toggle,ray];ring

theorem valid.switched (h : valid enc R p z P) (i : A) :
    positive (P - z^2 • switchForm enc i P) := by
  intro v
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,switch_ray]
  exact sub_nonneg.mpr (h.2 i v)

def extendForm (e : U → X → T) (P : MetricForm X) (Q : MetricForm U) : MetricForm T where
  toFun H := Q (fun i j => P (fun x y => (H (e i x) (e j y)+H (e j x) (e i y))/2))
  map_add' u v := by
    rw [← map_add]
    congr 1;ext i j
    rw [Pi.add_apply,Pi.add_apply,← map_add]
    congr 1;ext;simp;ring
  map_smul' c w := by
    rw [← map_smul]
    congr 1;ext i j
    rw [Pi.smul_apply,Pi.smul_apply,← map_smul]
    congr 1;ext;simp;ring

omit [Fintype X] [Fintype U] in
theorem extend_unit (e : U → X → T) (P : MetricForm X) (Q : MetricForm U) :
    extendForm e P Q 1 = P 1*Q 1 := by
  change Q (fun i j => P (fun x y => ((1:ℝ)+1)/2)) = _
  rw [← smul_eq_mul,← map_smul]
  congr 1;ext i j
  norm_num
  rfl

end DirectProduct
