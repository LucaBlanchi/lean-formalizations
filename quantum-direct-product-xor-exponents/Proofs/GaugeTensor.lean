module

public import Proofs.Gauge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Tensoring the gauge and commuting linear actions on separate factors. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Bend
open Finset Layers
open scoped Classical
variable {X Y I : Type} {k : ℕ}

theorem expand_row [Fintype X] (G : End X) (x : X) (v : Vec X) :
    G v x = ∑ y,v y * G (basisVec y) x := by
  have he : ∑ y,v y • basisVec y = v := by
    ext z;simp [Finset.sum_apply,basisVec,mul_ite]
  conv => lhs;rw [←he,map_sum,Finset.sum_apply]
  simp

theorem commute_map [Fintype Y] (G : End Y)
    (T : (I → Vec X) →ₗ[ℝ] (I → Vec X)) (u : Y → I → Vec X) (y : Y) :
    T (fun j x => G (fun b => u b j x) y) = fun j x => G (fun b => T (u b) j x) y := by
  have he (v : Y → I → Vec X) : (fun j x => G (fun b => v b j x) y) =
      ∑ b,G (basisVec b) y • v b := by
    ext j x
    rw [expand_row]
    simp [Finset.sum_apply,mul_comm]
  rw [he,he,map_sum]
  simp

theorem commute_end [Fintype Y] (G : End Y) (T : End X) (u : Y → Vec X) (y : Y) :
    T (fun x => G (fun b => u b x) y) = fun x => G (fun b => T (u b) x) y := by
  have he (v : Y → Vec X) : (fun x => G (fun b => v b x) y) = ∑ b,G (basisVec b) y • v b := by
    ext x;rw [expand_row];simp [Finset.sum_apply,mul_comm]
  rw [he,he,map_sum]
  simp

def extend (G : End X) (T : End (Word X k)) : End (Word X (k+1)) where
  toFun u w := G (fun x => T (fun v => u (Fin.cons x v)) (tail w)) (w 0)
  map_add' u v := by
    have e (x : X) : (fun w : Word X k => (u+v) (Fin.cons x w)) =
        (fun w => u (Fin.cons x w)) + (fun w => v (Fin.cons x w)) := rfl
    ext w
    simp only [e,map_add]
    exact congrFun (map_add G (fun x => T (fun b => u (Fin.cons x b)) (tail w))
      (fun x => T (fun b => v (Fin.cons x b)) (tail w))) (w 0)
  map_smul' c u := by
    have e (x : X) : (fun w : Word X k => (c • u) (Fin.cons x w)) =
        c • (fun w => u (Fin.cons x w)) := rfl
    ext w
    simp only [e,map_smul]
    exact congrFun (map_smul G c (fun x => T (fun b => u (Fin.cons x b)) (tail w))) (w 0)

def tensor (G : End X) : ∀ k : ℕ, End (Word X k)
  | 0 => LinearMap.id
  | k+1 => extend G (tensor G k)

theorem tensor_head (G : End X) (u : Vec (Word X (k+1))) (x : X) (w : Word X k) :
    tensor G (k+1) u (Fin.cons x w) = G (fun a => tensor G k (fun v => u (Fin.cons a v)) w) x := by
  have h : tail (Fin.cons x w) = w := by ext;simp [tail]
  rw [tensor];simp [extend,h]

theorem tensor_tail [Fintype X] (G : End X) (u : Vec (Word X (k+1))) (x : X) (w : Word X k) :
    tensor G (k+1) u (Fin.cons x w) = tensor G k (fun v => G (fun a => u (Fin.cons a v)) x) w := by
  rw [tensor_head,commute_end G (tensor G k) (fun a v => u (Fin.cons a v))]

theorem tensor_pure {G : End X} {v : Vec X} {c : ℝ} (he : G v = c • v) (k : ℕ) :
    tensor G k (masses v k) = c^k • masses v k := by
  induction k with
  | zero => simp [tensor]
  | succ k ih =>
    funext w
    obtain ⟨⟨x,u⟩,rfl⟩ := (consWords X k).surjective w
    change tensor G (k+1) _ (Fin.cons x u) = _
    rw [tensor_head]
    have h (a) : (fun t => masses v (k+1) (Fin.cons a t)) = v a • masses v k :=
      funext (masses_cons v a)
    have h' : (fun a => tensor G k (fun t => masses v (k+1) (Fin.cons a t)) u) =
        (c^k*masses v k u) • v := by
      ext a;rw [h,map_smul,ih];simp [mul_comm]
    rw [h',map_smul,he]
    simp [consWords,masses_cons,pow_succ];ring

theorem tensor_self [Fintype X] {G : End X} (h : self G) (k : ℕ) :
    self (tensor G k) := by
  induction k with
  | zero => intro u v;rfl
  | succ k ih =>
    intro u v
    unfold dot
    rw [←(consWords X k).sum_comp,←(consWords X k).sum_comp
      (fun w => u w * tensor G (k+1) v w),Fintype.sum_prod_type_right,Fintype.sum_prod_type]
    trans ∑ w : Word X k,∑ x : X,tensor G k (fun b => u (Fin.cons x b)) w *
      G (fun a => v (Fin.cons a w)) x
    · refine sum_congr rfl fun w _ => ?_
      simp only [consWords,Equiv.coe_fn_mk,tensor_head]
      exact h (fun x => tensor G k (fun b => u (Fin.cons x b)) w) (fun x => v (Fin.cons x w))
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [consWords,Equiv.coe_fn_mk,tensor_tail]
    exact ih (fun b => u (Fin.cons x b)) (fun w => G (fun a => v (Fin.cons a w)) x)

end DirectProduct.Bend
