module

public import Proofs.Sparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coherent convex combinations using disjoint workspace and serial calls. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {A W D : Type} [Fintype W] [Fintype D] {q r s t : ℕ} {a b : ℝ}
  {u : Cube A → W → ℝ} {v : Cube A → D → ℝ}

theorem Sparse.left (hu : Sparse A W q u) (w : D → ℝ) (hw : inner w w = 1)
    (he : a*a+b*b=1) :
    Sparse A (W ⊕ D) q (fun x => stack (a • u x) (b • w)) := by
  induction hu with
  | start y hy =>
    exact .start _ (by rw [stack_inner,inner_scale,inner_scale,hy,hw,mul_one,mul_one,he])
  | free _ U ih =>
    convert ih.free (stackGate U (Gate.id _)) using 1
    ext x i
    rw [stack_act,map_smul]
    rfl
  | query _ p hp ih =>
    have h : uniqueActive (Sum.elim p (fun _ : D => none)) := by
      intro i j c
      cases i <;> cases j <;> simp
      exact hp _ _ c
    convert ih.query _ h using 1
    ext x i
    cases i <;> simp [address,stack,mul_left_comm]

theorem Sparse.stack_runs (hu : Sparse A W q u) (hv : Sparse A D r v)
    (he : a*a+b*b=1) :
    Sparse A (W ⊕ D) (q+r) (fun x => stack (a • u x) (b • v x)) := by
  induction hv with
  | start y hy => exact hu.left y hy he
  | free _ U ih =>
    convert ih.free (stackGate (Gate.id _) U) using 1
    ext x i
    rw [stack_act,map_smul U.act]
    rfl
  | query _ p hp ih =>
    have h : uniqueActive (Sum.elim (fun _ : W => none) p) := by
      intro i j c
      cases i <;> cases j <;> simp
      exact hp _ _ c
    convert ih.query _ h using 1
    ext x i
    cases i <;> simp [address,stack,mul_left_comm]

theorem circuit.combine {p z : Signal A} (hp : circuit s q p) (hz : circuit t r z)
    (ha : 0 ≤ a) (hle : a ≤ 1) :
    circuit (s+t) (q+r) (fun x => a*p x+(1-a)*z x) := by
  obtain ⟨W,inst,u,M,hw,hu,hm,rfl⟩ := hp
  obtain ⟨D,it,v,G,hd,hv,hg,rfl⟩ := hz
  have hh : Real.sqrt a * Real.sqrt a + Real.sqrt (1-a)*Real.sqrt (1-a) = 1 := by
    rw [Real.mul_self_sqrt ha,Real.mul_self_sqrt (by linarith)];ring
  refine ⟨_,inferInstance,_,stackGate M G,?_,hu.stack_runs hv hh,stack_twice M G hm hg,?_⟩
  · rw [Fintype.card_sum];omega
  ext x
  rw [stack_act,map_smul,map_smul,stack_inner,inner_scale,inner_scale,
    Real.mul_self_sqrt ha,Real.mul_self_sqrt (by linarith)]

theorem circuit.constant (c : Bit) : circuit 1 0 (fun _ : Cube A => sign c) := by
  let M := Gate.diagonal (fun _ : Unit => c)
  refine ⟨Unit,inferInstance,_,M,by simp,.start (unitAt ()) (unit_norm _),?_,?_⟩
  · intro y;ext i
    change sign c*(sign c*y i) = _
    rw [← mul_assoc,sign_mul,one_mul]
  ext x
  simp [M,Gate.diagonal,unitAt,inner]

theorem compare_phase {p : Signal A} (hu : Sparse A W q u) (v : W → ℝ) (hv : inner v v = 1)
    (he : ∀ x, p x = inner (u x) v) :
    circuit (2*Fintype.card W) q p := by
  let e : W ⊕ W ≃ Bool × W :=
    { toFun := Sum.elim (fun i => (true,i)) (fun i => (false,i))
      invFun := fun i => if i.1 then .inl i.2 else .inr i.2
      left_inv := by intro i;cases i <;> rfl
      right_inv := by rintro ⟨t,i⟩;cases t <;>rfl }
  let M := (swapGate W).change e.symm
  have sw (a b : W → ℝ) : M.act (stack a b) = stack b a := by ext i;cases i <;>rfl
  have h : (Real.sqrt (1/2))*(Real.sqrt (1/2)) = 1/2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨_,inferInstance,_,M,by simp [two_mul],hu.left v hv (a:=Real.sqrt (1/2))
    (b:=Real.sqrt (1/2)) (by linarith),?_,?_⟩
  · intro y;ext i;cases i <;>rfl
  ext x
  rw [he,sw,stack_inner,inner_scale,inner_scale,h,inner_comm v]
  ring

end WeakQueries
