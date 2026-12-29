module

public import Proofs.Quantum
public import Proofs.Hard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Explicit closure operations for quantum search on finite relations. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

variable {W I X Y A : Type} [Fintype W] [Fintype I] {m n q r : ℕ}
    {enc : X → Cube A} {R : X → Y → Prop} {f : Word X m → ℝ} {g : Word X n → ℝ}

theorem Search.bounded (h : Search enc R m q f) (x : Word X m) : 0 ≤ f x ∧ f x ≤ 1 := by
  induction h with
  | pure W t ht v hv o =>
    constructor
    · exact sum_nonneg fun i _ => by split <;>simp [sq_nonneg]
    rw [← hv.norm (input enc x)]
    unfold success dot
    apply sum_le_sum
    intro i _
    split
    · rw [pow_two]
    exact mul_self_nonneg _
  | random I f _ ih =>
    have hp : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    constructor
    · exact mul_nonneg (by positivity) (sum_nonneg fun i _ => (ih i).1)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => (ih i).2))
      (show 0 ≤ (Fintype.card I:ℝ)⁻¹ by positivity)).trans ?_
    simp [hp]

theorem Search.pad (h : Search enc R m q f) (he : q ≤ r) : Search enc R m r f := by
  induction h with
  | pure W t ht v hv o => exact .pure W t (ht.trans he) v hv o
  | random I f _ ih => exact .random I f ih

theorem Search.shuffle (h : Search enc R m q f) (e : Equiv.Perm (Fin m)) :
    Search enc R m q (fun x => f (x ∘ e)) := by
  induction h with
  | pure W t ht v hv o =>
    let a (j : Fin m × A) := (e j.1,j.2)
    convert Search.pure W t ht _ (hv.lift a) (fun w => o w ∘ e.symm) using 1
    ext x
    unfold success
    refine sum_congr rfl fun w _ => ?_
    have he : (∀ i,R ((x ∘ e) i) (o w i)) ↔ (∀ j,R (x j) ((o w ∘ e.symm) j)) := by
      constructor
      · intro hh j;simpa using hh (e.symm j)
      intro hh i;simpa using hh (e i)
    simp only [he]
    rfl
  | random I f _ ih => exact .random I (fun i x => f i (x ∘ e)) ih

theorem product_pure (v : Cube (Fin m × A) → Vec W) (hv : Pure (Fin m × A) W q v)
    (u : Cube (Fin n × A) → Vec I) (hu : Pure (Fin n × A) I r u)
    (o : W → Word Y m) (p : I → Word Y n) :
    Search enc R (m+n) (q+r) (join (success enc R v o) (success enc R u p)) := by
  let a (j : Fin m × A) := (Fin.castAdd n j.1,j.2)
  let b (j : Fin n × A) := (Fin.natAdd m j.1,j.2)
  convert Search.pure (W × I) _ le_rfl _ (pure_product (hv.lift a) (hu.lift b))
    (fun k => Fin.append (o k.1) (p k.2)) using 1
  ext x
  unfold join success
  rw [Fintype.sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : (∀ k,R (x k) (Fin.append (o i) (p j) k)) ↔
      (∀ k,R ((x ∘ Fin.castAdd n) k) (o i k)) ∧ (∀ k,R ((x ∘ Fin.natAdd m) k) (p j k)) := by
    rw [Fin.forall_fin_add];simp
  simp only [he,tensor,mul_pow,ite_mul,mul_ite,zero_mul,mul_zero,ite_and]
  split_ifs <;>rfl

theorem product_random (h : Search enc R m q f) (k : Search enc R n r g) :
    Search enc R (m+n) (q+r) (join f g) := by
  induction h with
  | random I F _ ih =>
    convert Search.random I (fun i => join (F i) g) ih using 1
    ext;simp [join,mix,sum_mul,mul_assoc]
  | pure W t ht v hv o =>
    induction k with
    | pure I s hs u hu p => exact (product_pure v hv u hu o p).pad (Nat.add_le_add ht hs)
    | random I F _ ih =>
      convert Search.random I (fun i => join (success enc R v o) (F i)) ih using 1
      ext;simp [join,mix,mul_sum,mul_left_comm]

theorem guess [Fintype Y] [Nonempty Y] (enc : X → Cube A)
    (valid : ∀ x,∃ y,R x y) (m q : ℕ) :
    ∃ f, Search enc R m q f ∧ ∀ x,(Fintype.card Y : ℝ)⁻¹ ^ m ≤ f x := by
  let g (y : Word Y m) (x : Word X m) := if ∀ i,R (x i) (y i) then (1:ℝ) else 0
  have hg (y : Word Y m) : Search enc R m q (g y) := by
    convert Search.pure Unit 0 (Nat.zero_le q) _ (Pure.start (fun _ => 1) (by simp [dot]))
      (fun _ => y) using 1
    ext;simp [success,g]
  refine ⟨_,.random (Word Y m) g hg,fun x => ?_⟩
  choose y hy using fun i => valid (x i)
  have he : 1 ≤ ∑ j,g j x := by
    have hu := single_le_sum (f:=fun j => g j x) (fun j _ => by unfold g;split <;>norm_num) (mem_univ y)
    simpa [g,hy] using hu
  unfold mix
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow]
  exact le_mul_of_one_le_right (by positivity) he

theorem closed_search [Fintype Y] [Nonempty Y] (enc : X → Cube A)
    (valid : ∀ x,∃ y,R x y) {r : ℝ} (hr : 0 ≤ r) : Closed (tasks enc R r) where
  bounded := fun h => Search.bounded h
  base := ⟨(Fintype.card Y : ℝ)⁻¹,by positivity,fun n => guess enc valid n _⟩
  uniform := @fun _ I _ _ f h => Search.random I f h
  shuffle := fun h e => Search.shuffle h e
  product := by
    intro m n f g h k
    apply (product_random h k).pad
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_add,mul_add]
    exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

end DirectProduct
