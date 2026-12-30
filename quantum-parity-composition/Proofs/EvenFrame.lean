module

public import Proofs.EvenMasks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The middle masks form a normalized frame on the even half. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Even
open Finset Code Barrier
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [Nonempty A] {q : ℕ}

def frame (i : A) (q : ℕ) (x : ↥(half A)) (s : ↥(middle i q)) :=
  (√(#(half A):ℝ))⁻¹ * mask s.val x.val

theorem hp : (0:ℝ) < #(half A) := by
  have hh : 0 < Fintype.card ↥(half A) := Fintype.card_pos
  exact_mod_cast (show 0 < #(half A) by simpa using hh)

theorem normalized (i : A) (q : ℕ) (s t : ↥(middle i q)) :
    ∑ x,frame i q x s * frame i q x t = if s=t then 1 else 0 := by
  have hs : i ∉ s.val := (mem_filter.mp s.property).2.1
  have ht : i ∉ t.val := (mem_filter.mp t.property).2.1
  simp only [frame,mul_mul_mul_comm (√(#(half A):ℝ))⁻¹ _ (√(#(half A):ℝ))⁻¹,
    ← mul_sum,←mul_inv,Real.mul_self_sqrt (hp (A:=A)).le,orthogonal i _ _ hs ht]
  by_cases e : s=t
  · subst t;simp [(hp (A:=A)).ne']
  simp [e,show s.val ≠ t.val from fun h => e (Subtype.ext h)]

theorem tight (i : A) (q : ℕ) : Tight (frame i q) := by
  constructor
  · intro v
    ext s
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,inner,sum_mul]
    rw [sum_comm]
    simp only [mul_right_comm _ (v _),←sum_mul,normalized]
    simp
  intro x
  rw [Fintype.card_coe,Fintype.card_coe]
  have h := hp (A:=A)
  simp only [inner,frame,mul_mul_mul_comm (√(#(half A):ℝ))⁻¹ _ (√(#(half A):ℝ))⁻¹,
    square,mul_one,←mul_inv,Real.mul_self_sqrt h.le,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_coe]
  field_simp

def lift (S : Finset ↥(half A)) := S.map (Function.Embedding.subtype (· ∈ half A))

def zeroOff (T : Finset (Cube A)) (v : Vec (Cube A)) : Vec (Cube A) :=
  fun x => if x ∈ T then v x else 0

omit [Nonempty A] in
theorem lifted_sum (S : Finset ↥(half A)) (v f : Vec (Cube A)) :
    inner f (zeroOff (lift S) v) = ∑ x ∈ S,v x.val * f x.val := by
  simp only [inner,zeroOff,mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [lift,sum_map];exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Nonempty A] in
theorem lifted_norm (S : Finset ↥(half A)) (v : Vec (Cube A)) :
    inner (zeroOff (lift S) v) (zeroOff (lift S) v) = ∑ x ∈ S,v x.val ^ 2 := by
  rw [lifted_sum]
  refine sum_congr rfl fun x hx => ?_
  have h : x.val ∈ lift S := mem_map.mpr ⟨x,hx,rfl⟩
  simp [zeroOff,h,sq]

theorem restricted_hat (i : A) {S : Finset ↥(half A)} {b : ℝ} (hb : 0 ≤ b)
    (hu : restricted (frame i q) S b) (v : Vec (Cube A)) :
    let z := zeroOff (lift S) v
    ∑ s ∈ middle i q,hat z s ^ 2 ≤ #(half A) * b * inner z z := by
  let z := zeroOff (lift S) v
  let w := ∑ x ∈ S,v x.val • frame i q x
  have e (s : ↥(middle i q)) : w s = (√(#(half A):ℝ))⁻¹ * hat z s.val := by
    unfold w z hat
    rw [lifted_sum,mul_sum,Finset.sum_apply]
    exact sum_congr rfl fun _ _ => by simp [frame,mul_left_comm]
  have eq : (#(half A):ℝ) * inner w w = ∑ s ∈ middle i q,hat z s ^ 2 := by
    rw [inner,mul_sum,←sum_coe_sort (middle i q)]
    refine sum_congr rfl fun s _ => ?_
    rw [e,mul_mul_mul_comm,←mul_inv,Real.mul_self_sqrt (hp (A:=A)).le,
      ←mul_assoc,mul_inv_cancel₀ (hp (A:=A)).ne',one_mul,sq]
  dsimp only
  rw [←eq,lifted_norm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu.dual hb (fun x => v x.val)) (hp (A:=A)).le

end ParityComposition.Even
