module

public import Proofs.Cubic
public import Proofs.Exact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A query to a uniformly chosen letter prepares a state whose signed
expectation records the average of any prescribed bounded observable. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset Layers
open scoped Classical
variable {X A I : Type} [Fintype X] [Fintype A] [Fintype I] {enc : X → Cube A}
    {k t : ℕ}

def coin (x : ℝ) (b : Bool) := if b then Real.sqrt ((1-x)/2) else Real.sqrt ((1+x)/2)

def testBit (b : Bool) : ℝ := if b then -1 else 1

theorem coin_spec {x : ℝ} (h : |x| ≤ 1) :
    dot (coin x) (coin x) = 1 ∧ dot (coin x) (fun b => testBit b * coin x b) = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  simp only [dot,Fintype.sum_bool,coin,testBit,ite_true,Bool.false_eq_true,ite_false,neg_mul,one_mul,mul_neg,Real.mul_self_sqrt (by linarith : 0 ≤ (1-x)/2),
    Real.mul_self_sqrt (by linarith : 0 ≤ (1+x)/2)]
  constructor <;>ring

theorem local_probe (hi : Function.Injective enc) (g : Vec X) (hg : ∀ x,|g x| ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (v : Cube A → Vec I) (b : Vec I),
      Pure A I (Fintype.card A) v ∧ (∀ i,b i*b i=1) ∧
      ∀ x,dot (v (enc x)) (Layers.diag b (v (enc x))) = g x := by
  let u (x : X) (p : X × Bool) := if p.1=x then coin (g x) p.2 else 0
  have hr : Reach enc (Fintype.card A) u := by
    refine (exact_reach hi).rotate u ?_
    intro x y
    by_cases h : x=y
    · subst y
      simp [u,dot,Fintype.sum_prod_type,ite_mul,mul_ite]
      simpa [dot] using (coin_spec (hg x)).1.symm
    simp [u,dot,Fintype.sum_prod_type,ite_mul,mul_ite,Ne.symm h]
  obtain ⟨D,_,v,hv,he⟩ := hr.realize
  let b := Sum.elim (fun _ : D => (1:ℝ)) (fun p : X × Bool => testBit p.2)
  refine ⟨_,inferInstance,v,b,hv,?_,fun x => ?_⟩
  · intro j;cases j with
    | inl => simp [b]
    | inr p => cases h : p.2 <;>simp [b,testBit,h]
  have h₁ := hv.norm (enc x)
  rw [dot,Fintype.sum_sum_type] at h₁
  simp only [he] at h₁
  have hu : ∑ p,u x p*u x p = 1 := by
    simp [u,Fintype.sum_prod_type,ite_mul]
    simpa [dot] using (coin_spec (hg x)).1
  rw [hu] at h₁
  rw [dot,Fintype.sum_sum_type]
  simp only [Layers.diag_apply,b,Sum.elim_inl,Sum.elim_inr,he,one_mul]
  rw [show ∑ j,v (enc x) (Sum.inl j)*v (enc x) (Sum.inl j) = 0 by linarith,zero_add]
  simp [u,Fintype.sum_prod_type,mul_ite,ite_mul]
  simpa [dot] using (coin_spec (hg x)).2

theorem probe (hi : Function.Injective enc) (g : Vec X) (hg : ∀ x,|g x| ≤ 1) (hk : 0 < k) :
    ∃ (I : Type) (_ : Fintype I) (v : Cube (Fin k × A) → Vec I) (b : Vec I),
      Pure (Fin k × A) I (Fintype.card A) v ∧ (∀ i,b i*b i=1) ∧
      ∀ x,dot (v (input enc x)) (Layers.diag b (v (input enc x))) = (∑ i,g (x i))/k := by
  obtain ⟨I,_,v,b,hv,hb,he⟩ := local_probe hi g hg
  let a (_ : Fin k) := (Real.sqrt k)⁻¹
  have h (i) : a i*a i = (k:ℝ)⁻¹ := by
    unfold a;rw [←mul_inv,Real.mul_self_sqrt (by positivity)]
  have ha : dot a a = 1 := by simp [dot,h,hk.ne']
  let u (i : Fin k) (y : Cube (Fin k × A)) := v (fun j => y (i,j))
  refine ⟨_,inferInstance,_,fun p : Fin k × I => b p.2,
    stack_pure a ha u (fun i => hv.lift (fun j => (i,j))),fun _ => hb _,fun x => ?_⟩
  have hh : Layers.diag (fun p : Fin k × I => b p.2) (stack a (fun i => u i (input enc x))) =
      stack a (fun i => Layers.diag b (u i (input enc x))) := by
    ext;simp [stack,mul_left_comm]
  rw [hh,stack_dot,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [h i,show u i (input enc x) = v (enc (x i)) from rfl,he,mul_comm]

end DirectProduct.Counting
