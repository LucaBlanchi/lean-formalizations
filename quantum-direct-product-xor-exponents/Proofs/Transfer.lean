module

public import Proofs.Upper
import Mathlib.Tactic.LinearCombination

/-! A discounted Gram identity can be composed by feeding the first
terminal register coherently into the second device. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {X Y A I W : Type} {z : ℝ} {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X}

def flipMem (j : W → A) (x : Cube A) (v : Vec W) (w : W) := phase x (some (j w)) * v w

structure Transfer (enc : X → Cube A) (Y : Type) (z : ℝ) where
  Out : Type
  [hOut : Fintype Out]
  Mem : Type
  [hMem : Fintype Mem]
  o : Out → Y
  j : Mem → A
  u : X → Vec Out
  v : X → Vec Mem
  equation : ∀ x y, dot (u x) (u y) + dot (v x) (v y) =
    1 + z^2 * dot (flipMem j (enc x) (v x)) (flipMem j (enc y) (v y))

attribute [instance] Transfer.hOut Transfer.hMem

def marks [Fintype I] (R : X → Y → Prop) (x : X) (o : I → Y) (u : Vec I) :=
  ∑ i, if R x (o i) then (u i)^2 else 0

def Transfer.score [Fintype X] (T : Transfer enc Y z) (R : X → Y → Prop) (p : Vec X) :=
  ∑ x,p x * marks R x T.o (T.u x)

abbrev assembled [Fintype X] [Fintype Y] [Fintype A] {D : Y → MetricForm X}
    (w : Witness X Y A) (he : (report enc D z w).1 = 1) : Transfer enc Y z := by
  refine { Out := Y × X, Mem := A × X, o := Prod.fst, j := Prod.fst,
             u := fun x i => w.1 i.1 x i.2, v := fun x i => w.2 i.1 x i.2, equation := ?_ }
  · intro x y
    have hh := congrFun (congrFun he x) y
    change (∑ a,dot (w.1 a x) (w.1 a y)) +
      (∑ i,(1-z^2*signAt enc i x*signAt enc i y)*dot (w.2 i x) (w.2 i y)) = 1 at hh
    simp only [dot,Fintype.sum_prod_type,flipMem]
    simp only [dot,signAt,sub_mul,one_mul,sum_sub_distrib] at hh
    rw [← add_sub_assoc] at hh
    rw [sub_eq_iff_eq_add.mp hh,mul_sum]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring

theorem score_exists [Fintype X] [Fintype Y] [Fintype A] (w : Witness X Y A)
    (he : (report enc (rewards R p) z w).1 = 1) :
    ∃ T : Transfer enc Y z,T.score R p = (report enc (rewards R p) z w).2 := by
  refine ⟨assembled w he,?_⟩
  simp only [assembled,Transfer.score,marks,Fintype.sum_prod_type,mul_sum,report,balance,rewards,gram,
    LinearMap.coe_mk,AddHom.coe_mk,dot]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  by_cases h : R x a <;>simp [h,sq]

theorem dot_join [Fintype I] [Fintype W] (a b : Vec I) (c d : Vec W) :
    dot (Sum.elim a c) (Sum.elim b d) = dot a b + dot c d := by
  simp [dot,Fintype.sum_sum_type]

theorem dot_product [Fintype I] [Fintype W] (a b : Vec I) (c d : Vec W) :
    dot (tensor a c) (tensor b d) = dot a b * dot c d := by
  simp only [dot,tensor,Fintype.sum_prod_type];rw [sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

def tail {n : ℕ} (x : Word X (n+1)) (i : Fin n) := x i.succ

def extendAddr {n : ℕ} (j : W → A) {U : Type} (k : U → Fin n × A) (I : Type) :
    W ⊕ I × U → Fin (n+1) × A :=
  Sum.elim (fun w => (0,j w)) (fun b => ((k b.2).1.succ,(k b.2).2))

theorem memory_join {n : ℕ} (j : W → A) {U : Type} (k : U → Fin n × A)
    (x : Word X (n+1)) (v : Vec W) (u : Vec I) (b : Vec U) :
    flipMem (extendAddr j k I) (codes enc (n+1) x) (Sum.elim v (tensor u b)) =
    Sum.elim (flipMem j (enc (x 0)) v) (tensor u (flipMem k (codes enc n (tail x)) b)) := by
  ext i
  cases i with
  | inl a => rfl
  | inr a =>
    change phase (codes enc n (tail x)) (some (k a.2)) * (u a.1 * b a.2) = _
    exact mul_left_comm _ _ _

def Transfer.next {n : ℕ} (T : Transfer enc Y z)
    (S : Transfer (codes enc n) (Word Y n) z) :
    Transfer (codes enc (n+1)) (Word Y (n+1)) z where
  Out := T.Out × S.Out
  Mem := T.Mem ⊕ T.Out × S.Mem
  o := fun i => Fin.cons (T.o i.1) (S.o i.2)
  j := extendAddr T.j S.j _
  u := fun x => tensor (T.u (x 0)) (S.u (tail x))
  v := fun x => Sum.elim (T.v (x 0)) (tensor (T.u (x 0)) (S.v (tail x)))
  equation x y := by
    rw [memory_join,memory_join,dot_join,dot_join,dot_product,dot_product,dot_product]
    linear_combination T.equation (x 0) (y 0) +
      dot (T.u (x 0)) (T.u (y 0)) * S.equation (tail x) (tail y)

theorem Transfer.score_next [Fintype X] {n : ℕ} (T : Transfer enc Y z)
    (S : Transfer (codes enc n) (Word Y n) z) :
    (T.next S).score (rights R (n+1)) (masses p (n+1)) =
      T.score R p * S.score (rights R n) (masses p n) := by
  unfold score
  rw [← (consWords X n).sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change masses p (n+1) (Fin.cons x y) * marks (rights R (n+1)) (Fin.cons x y) _ _ = _
  rw [masses_cons,mul_mul_mul_comm (p x) (marks _ _ _ _)]
  congr 1
  change marks (rights R (n+1)) (Fin.cons x y) (fun i : T.Out × S.Out => Fin.cons (T.o i.1) (S.o i.2))
    (tensor (T.u x) (S.u y)) = _
  simp only [marks,tensor,rights_cons,Fin.cons_zero,Fin.cons_succ]
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : R x (T.o a) <;>simp [h,mul_pow,mul_ite]

theorem Transfer.repeat_score [Fintype X] (T : Transfer enc Y z) (R : X → Y → Prop)
    (p : Vec X) (n : ℕ) :
    ∃ S : Transfer (codes enc n) (Word Y n) z,
      S.score (rights R n) (masses p n) = (T.score R p)^n := by
  induction n with
  | zero =>
    refine ⟨{Out := Unit,Mem := Empty,o := fun _ => Fin.elim0,j := Empty.elim,
               u := fun _ _ => 1,v := fun _ => Empty.elim,equation := by simp [dot]},?_⟩
    simp [score,masses,rights,marks]
  | succ n ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨T.next S,by rw [score_next,hS,pow_succ']⟩

end DirectProduct
