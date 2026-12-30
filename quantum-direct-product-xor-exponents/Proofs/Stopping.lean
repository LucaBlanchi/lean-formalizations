module

public import Proofs.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Adaptive stopping implemented by query transitions. The same circuit
works for every value of the unknown delay. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Counting
open Finset
open scoped Classical
variable {X A : Type} [Fintype A] {enc : X → Cube A} {k t J B r : ℕ}
    {K M ε : ℝ} {m F : Vec (Word X k)}

def Sample.center (S : Sample enc k t) (m : Vec (Word X k)) (x : Word X k) :=
  m x + ∑ i,S.prob x i*(S.value i-m x)

omit [Fintype A] in
theorem signed_low {f : Word X k → ℝ} (hf : Transition enc k t f) {x : Word X k}
    (h : F x * F x=1) : -1 ≤ F x*f x := by
  have he : |F x*f x| ≤ 1 := by rw [abs_mul,Clock.abs_of_sign h,one_mul];exact hf.bounded _
  exact (abs_le.mp he).1

def Actions (enc : X → Cube A) (F m : Vec (Word X k)) (B r J : ℕ) (M ε : ℝ) :=
  ∀ j : ℕ,j ≤ J → ∃ f,Transition enc k (B-r*j) f ∧
    ∀ x,|m x-j| ≤ M+1 → 1-ε ≤ F x*f x

theorem stages (S : Sample enc k t) (hf : ∀ x,F x*F x=1) (hm : ∀ x,0 ≤ m x)
    (hm' : ∀ x,m x ≤ J+1) (hS : ∀ x,Accurate (S.prob x) S.value K (m x))
    (hK : 1 ≤ K) (hM : 2*K ≤ M) (he : 0 < ε)
    (hr : 2*t ≤ r) (hb : r*J ≤ B) (hA : Actions enc F m B r J M ε) :
    ∀ j : ℕ,j ≤ J → ∀ a : ℝ,∃ f,Transition enc k (B-r*j) f ∧
      ∀ x,(j:ℝ) ≤ m x+M+1 →
      radius M (m x)^2 * (1-ε-F x*f x) ≤ 2*potential K M (m x) (S.center m x) j a := by
  have h₁ : 1 ≤ M := by linarith
  have hμ (x) : |S.center m x-m x| ≤ M/2 := by
    rw [Sample.center,add_sub_cancel_left]
    exact (hS x).1.trans (by linarith)
  have stop (j : ℕ) (hj : j ≤ J) (a : ℝ)
      (hs : j=J ∨ M ≤ j ∧ a ≤ (j:ℝ)*j) :
      ∃ f,Transition enc k (B-r*j) f ∧ ∀ x,(j:ℝ) ≤ m x+M+1 →
        radius M (m x)^2 * (1-ε-F x*f x) ≤ 2*potential K M (m x) (S.center m x) j a := by
    obtain ⟨f,ht,hg⟩ := hA j hj
    refine ⟨f,ht,fun x hx => ?_⟩
    by_cases h : |m x-j| ≤ M+1
    · have hp := potential_ge (show 0 ≤ K by linarith) (hm x) hx (μ:=S.center m x) (a:=a)
      exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hg x h))).trans
        (mul_nonneg (by norm_num) ((sq_nonneg _).trans hp))
    have hh : (j:ℝ)+M < m x := by
      rw [abs_le,not_and_or] at h;rcases h with h|h <;>linarith
    rcases hs with rfl|hs
    · linarith [hm' x]
    exact bad_branch (signed_low ht (hf x)) he hK (hm x) hx (early_stop h₁ hs.1 hh (hμ x) hs.2)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact fun a => stop J le_rfl a (Or.inl rfl)
  | of_succ j hj ih =>
    intro a
    by_cases hs : M ≤ j ∧ a ≤ (j:ℝ)*j
    · exact stop j (by omega) a (Or.inr hs)
    choose f ht hg using fun i => ih (a+S.value i)
    have h₃ := S.branch ht
    have hu : 2*t+(B-r*(j+1)) ≤ B-r*j := by
      have hh := (Nat.mul_le_mul_left r hj).trans hb
      rw [Nat.mul_succ] at hh ⊢
      omega
    refine ⟨_,h₃.pad hu,fun x hx => ?_⟩
    by_cases h : m x+M ≤ j
    · have ha : (j:ℝ)*j ≤ a := le_of_not_ge (fun e => hs ⟨by linarith [hm x],e⟩)
      exact bad_branch (signed_low h₃ (hf x)) he hK (hm x) hx (late_stop h₁ (hm x) h (hμ x) ha)
    have h₄ : ((j+1:ℕ):ℝ) ≤ m x+M+1 := by push_cast;linarith
    have hp := S.law x
    have hh := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hg i x h₄) (hp.1 i))
    have hv := potential_mean hp (hS x) M (j:ℝ) a
    have heq : ∑ i,S.prob x i*(radius M (m x)^2*(1-ε-F x*f i x)) =
        radius M (m x)^2*(1-ε-F x*(∑ i,S.prob x i*f i x)) := by
      simp only [mul_left_comm (S.prob x _) (radius _ _ ^2),← mul_sum]
      simp only [mul_sub,sum_sub_distrib,mul_left_comm (S.prob x _) (F x),←mul_sum,←sum_mul,hp.2,one_mul]
    rw [heq] at hh
    simp only [mul_left_comm (S.prob x _) 2,←mul_sum,Nat.cast_add,Nat.cast_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem adaptive (S : Sample enc k t) (hf : ∀ x,F x*F x=1) (hm : ∀ x,0 ≤ m x)
    (hm' : ∀ x,m x ≤ J+1) (hS : ∀ x,Accurate (S.prob x) S.value K (m x))
    (hK : 1 ≤ K) (hM : 2*K ≤ M) (he : 0 < ε) (hε : 256*K ≤ ε*M)
    (hr : 2*t ≤ r) (hb : r*J ≤ B) (hA : Actions enc F m B r J M ε) :
    ∃ f,Transition enc k B f ∧ ∀ x,1-2*ε ≤ F x*f x := by
  obtain ⟨f,ht,hg⟩ := stages S hf hm hm' hS hK hM he hr hb hA 0 (Nat.zero_le _) 0
  refine ⟨f,by simpa using ht,fun x => ?_⟩
  have h₁ : 1 ≤ M := by linarith
  have hp := hg x (by push_cast;linarith [hm x])
  rw [Nat.cast_zero] at hp
  have hh := hp.trans (potential_start hK (hm x) h₁ hε)
  have hR : 0 < radius M (m x) := by
    have := hm x
    have : 0 < M := by linarith
    unfold radius;positivity
  have hu := le_of_mul_le_mul_left (show radius M (m x)^2 * (1-ε-F x*f x) ≤
    radius M (m x)^2 * ε by linarith) (by positivity)
  linarith

end DirectProduct.Counting
