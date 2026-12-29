module

public import Proofs.TensorForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Eliminating zero-weight labels by minimizing a positive semidefinite
quadratic form along one coordinate at a time. No invertibility is assumed. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X U : Type} {P : MetricForm X}

def transport (P : MetricForm X) (L : Vec U →ₗ[ℝ] Vec X) : MetricForm U where
  toFun H := P (fun x y => L (fun i => L (H i) y) x)
  map_add' H K := by
    rw [← map_add]
    congr 1;ext x y
    have e : (fun i => L ((H+K) i) y) =
        (fun i => L (H i) y)+(fun i => L (K i) y) := by ext;simp
    rw [e,map_add];rfl
  map_smul' c H := by
    rw [RingHom.id_apply,← map_smul]
    congr 1;ext x y
    have e : (fun i => L ((c • H) i) y) = c • (fun i => L (H i) y) := by ext;simp
    rw [e,map_smul];rfl

theorem transport_ray (P : MetricForm X) (L : Vec U →ₗ[ℝ] Vec X) (v : Vec U) :
    transport P L (ray v) = P (ray (L v)) := by
  simp only [transport,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1;ext x y
  have he : (fun i => L (ray v i) y) = L v y • v := by
    ext i
    rw [show ray v i = v i • v from rfl,map_smul]
    exact mul_comm _ _
  rw [he,map_smul]
  exact mul_comm _ _

theorem expand_ray (P : MetricForm X) (v d : Vec X) (c : ℝ) :
    P (ray (v+c • d)) = P (ray v) + 2*c*P (average v d) + c^2*P (ray d) := by
  have he : ray (v+c • d) = ray v + (2*c) • average v d + c^2 • ray d := by
    ext;simp [ray,average];ring
  rw [he,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem vanish (hP : positive P) {d : Vec X} (hd : P (ray d) = 0) (v : Vec X) :
    P (average v d) = 0 := by
  by_contra hn
  let c := -(P (ray v)+1) / (2*P (average v d))
  have h := hP (v + c • d)
  rw [expand_ray,hd] at h
  have e : 2*c*P (average v d) = -(P (ray v)+1) := by
    unfold c;field_simp
  linarith

def coefficient (P : MetricForm X) (d : Vec X) : Vec X →ₗ[ℝ] ℝ where
  toFun v := -P (average v d) / P (ray d)
  map_add' v w := by
    have e : average (v+w) d = average v d + average w d := by ext;simp [average];ring
    rw [e,map_add];ring
  map_smul' c v := by
    have e : average (c • v) d = c • average v d := by ext;simp [average];ring
    rw [e,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul];ring

theorem minimize_line (hP : positive P) (v d : Vec X) (b : ℝ) :
    P (ray (v+coefficient P d v • d)) ≤ P (ray (v+b • d)) := by
  rw [expand_ray,expand_ray]
  have e : coefficient P d v * P (ray d) = -P (average v d) := by
    by_cases h : P (ray d) = 0
    · simp [h,vanish hP h]
    exact div_mul_cancel₀ _ h
  rw [← neg_eq_iff_eq_neg.mpr e]
  nlinarith only [mul_nonneg (sq_nonneg (b - coefficient P d v)) (hP d)]

theorem eliminate (hP : positive P) (s : Finset X) :
    ∃ J : Vec X →ₗ[ℝ] Vec X, (∀ v i,i ∉ s → J v i = v i) ∧
      ∀ v w,(∀ i,i ∉ s → v i = w i) → P (ray (J v)) ≤ P (ray w) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.id,fun _ _ _ => rfl,fun v w e => ?_⟩
    rw [show v=w by ext;exact e _ (notMem_empty _)];exact le_rfl
  | @insert i s _ ih =>
    obtain ⟨J,hJ,h ⟩ := ih
    let d : Vec X := fun j => if j=i then 1 else 0
    let c := (coefficient P (J d)).comp J
    let K : Vec X →ₗ[ℝ] Vec X := J + c.smulRight (J d)
    have he (v) : K v = J v + coefficient P (J d) (J v) • J d := rfl
    refine ⟨K,?_,?_⟩
    · intro v j hj
      rw [mem_insert,not_or] at hj
      rw [he,Pi.add_apply,Pi.smul_apply,hJ v j hj.2,hJ d j hj.2]
      simp [d,hj.1]
    intro v w hw
    let b := w i-v i
    have hb (j) (hj : j ∉ s) : (v+b • d) j = w j := by
      by_cases he : j=i
      · simp [d,b,he]
      simpa [d,he] using hw j (by simp [he,hj])
    have ht := h _ _ hb
    rw [map_add,map_smul] at ht
    rw [he]
    exact (minimize_line hP _ _ _).trans ht

end DirectProduct
