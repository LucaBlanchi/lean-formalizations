module

public import Proofs.QueryModel
import Mathlib.Tactic.Linarith

/-! Tensor products concatenate arbitrary state-preparation circuits. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {W I A B : Type} [Fintype W] [Fintype I] {q r : ℕ}
    {v : Cube A → Vec W} {u : Cube A → Vec I}

theorem phase_sq (x : Cube A) (i : Option A) : phase x i * phase x i = 1 := by
  cases i with
  | none => simp [phase]
  | some j => cases h : x j <;>simp [phase,h]

theorem Pure.norm (h : Pure A W q v) (x : Cube A) : dot (v x) (v x) = 1 := by
  induction h with
  | start _ ha => exact ha
  | free _ G ih => rw [G.preserve,ih]
  | query _ p ih =>
    refine Eq.trans ?_ ih
    refine sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm,phase_sq,one_mul]

theorem Pure.lift (h : Pure A W q v) (e : A → B) :
    Pure B W q (fun x => v (x ∘ e)) := by
  induction h with
  | start a ha => exact .start a ha
  | free _ G ih => exact ih.free G
  | query _ p ih =>
    convert ih.query (fun j => (p j).map e) using 1
    ext x j
    cases h : p j <;>simp [h,phase]

def tensor (a : Vec W) (b : Vec I) (i : W × I) := a i.1*b i.2

theorem dot_tensor (a : Vec W) (b : Vec I) :
    dot (tensor a b) (tensor a b) = dot a a * dot b b := by
  unfold dot tensor
  rw [Fintype.sum_prod_type,Fintype.sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

def leftGate (G : Gate W) (I : Type) [Fintype I] : Gate (W × I) where
  act :=
    { toFun := fun a k => G.act (fun i => a (i,k.2)) k.1
      map_add' := by
        intro a b;ext k
        exact congrFun (map_add G.act (fun i => a (i,k.2)) (fun i => b (i,k.2))) k.1
      map_smul' := by
        intro c b;ext k
        exact congrFun (map_smul G.act c (fun i => b (i,k.2))) k.1 }
  preserve a b := by
    rw [dot,dot,Fintype.sum_prod_type_right,Fintype.sum_prod_type_right (fun k => a k*b k)]
    exact sum_congr rfl fun j _ => G.preserve (fun i => a (i,j)) (fun i => b (i,j))

def rightGate (G : Gate I) (W : Type) [Fintype W] : Gate (W × I) where
  act :=
    { toFun := fun a k => G.act (fun j => a (k.1,j)) k.2
      map_add' := by
        intro a b;ext k
        exact congrFun (map_add G.act (fun j => a (k.1,j)) (fun j => b (k.1,j))) k.2
      map_smul' := by
        intro c b;ext k
        exact congrFun (map_smul G.act c (fun j => b (k.1,j))) k.2 }
  preserve a b := by
    rw [dot,dot,Fintype.sum_prod_type,Fintype.sum_prod_type (fun k => a k*b k)]
    exact sum_congr rfl fun i _ => G.preserve (fun j => a (i,j)) (fun j => b (i,j))

theorem left_tensor (G : Gate W) (a : Vec W) (b : Vec I) :
    (leftGate G I).act (tensor a b) = tensor (G.act a) b := by
  ext i
  have he : (fun j => tensor a b (j,i.2)) = b i.2 • a := by ext;simp [tensor,mul_comm]
  change G.act (fun j => tensor a b (j,i.2)) i.1 = _
  rw [he,map_smul]
  simp [tensor,mul_comm]

theorem right_tensor (G : Gate I) (a : Vec W) (b : Vec I) :
    (rightGate G W).act (tensor a b) = tensor a (G.act b) := by
  ext i
  change G.act (a i.1 • b) i.2 = _
  rw [map_smul];rfl

theorem pure_left (h : Pure A W q v) (b : Vec I) (hb : dot b b = 1) :
    Pure A (W × I) q (fun x => tensor (v x) b) := by
  induction h with
  | start a ha => exact .start _ (by rw [dot_tensor,ha,hb,mul_one])
  | free _ G ih => simpa only [left_tensor] using ih.free (leftGate G I)
  | query _ p ih =>
    convert ih.query (fun k => p k.1) using 1
    ext;simp [tensor,mul_assoc]

theorem pure_product (h : Pure A W q v) (k : Pure A I r u) :
    Pure A (W × I) (q+r) (fun x => tensor (v x) (u x)) := by
  induction k with
  | start b hb => exact pure_left h b hb
  | free _ G ih => simpa only [right_tensor] using ih.free (rightGate G W)
  | query _ p ih =>
    convert ih.query (fun k => p k.2) using 1
    ext;simp [tensor,mul_left_comm]

end DirectProduct
