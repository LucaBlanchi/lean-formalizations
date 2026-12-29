module

public import Proofs.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Query-rate budgets yield a common exponential price for algorithms of
every length and every block size. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset
open scoped Classical

abbrev Traces := ℕ → ℕ → Set ℝ

def diagram (S : Traces) (r w x y : ℝ) :=
  ∃ (n t : ℕ) (u : ℝ),0 < n ∧ u ∈ S n t ∧ 0 < u ∧
    x = t - r*n ∧ y = Real.log u - n*Real.log w

variable {S : Traces} {r w : ℝ}

theorem tilted (hw : 0 < w) (h : Diagram (diagram S r w)) :
    ∃ b : ℝ,0 < b ∧ b ≤ 1 ∧ ∀ n : ℕ,0 < n → ∀ t u, u ∈ S n t →
      (b^2)^t * u ≤ ((b^2)^r * w)^n := by
  obtain ⟨s,hs,hb⟩ := h.support
  let b := Real.exp (-s/2)
  have bp : 0 < b := Real.exp_pos _
  refine ⟨b,bp,Real.exp_le_one_iff.mpr (by linarith),?_⟩
  intro n hn t u hu
  by_cases hh : 0 < u
  · have ee : Real.log (b^2) = -s := by
      unfold b
      rw [Real.log_pow,Real.log_exp]
      norm_num;ring
    have hu' := hb _ _ ⟨n,t,u,hn,hu,hh,rfl,rfl⟩
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) hh.ne', Real.log_pow (b^2) t,Real.log_pow _ n,
      Real.log_mul (by positivity) hw.ne',Real.log_rpow (by positivity),ee]
    linarith
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hh)) (by positivity)

variable {X Y A : Type} [Fintype X] {enc : X → Cube A} {R : X → Y → Prop} {p : Vec X}

def scores (enc : X → Cube A) (R : X → Y → Prop) (p : Vec X) : Traces :=
  fun n t => {u | ∃ f, Search enc R n t f ∧ u = payoff p f}

theorem Regular.exponential {B : Bounds} (h : Regular B) {n : ℕ} (hn : 0 < n) {a : ℝ}
    (ha : a ∈ B n) (ha' : 0 ≤ a) : a ≤ (rate B)^n := by
  have he := Real.rpow_inv_natCast_pow ha' hn.ne'
  have hu : a^((n:ℝ)⁻¹) ≤ rate B :=
    le_csSup h.bdd ⟨by positivity,n,hn,by rwa [he]⟩
  exact he.ge.trans (pow_le_pow_left₀ (by positivity) hu n)

theorem tilted_search [Fintype Y] [Nonempty Y] (ok : ∀ x,∃ y,R x y) (hp : law p) (hr : 0 < r) :
    ∃ b : ℝ,0 < b ∧ b ≤ 1 ∧ ∀ n : ℕ,0 < n → ∀ t f,Search enc R n t f →
      (b^2)^t * payoff p f ≤ ((b^2)^r * rate (prior (tasks enc R r) p))^n := by
  have hh := prior_regular (closed_search enc ok hr.le) hp
  have dd : Diagram (diagram (scores enc R p) r (rate (prior (tasks enc R r) p))) := by
    constructor
    · rintro _ _ _ _ ⟨m,s,_,hm,⟨f,hf,rfl⟩,hp1,rfl,rfl⟩
        ⟨n,t,_,hn,⟨g,hg,rfl⟩,hp2,rfl,rfl⟩
      refine ⟨m+n,s+t,_,by omega,⟨_,product_random hf hg,rfl⟩,?_,?_,?_⟩
      · rw [payoff_product];positivity
      · push_cast;ring
      rw [payoff_product,Real.log_mul hp1.ne' hp2.ne',Nat.cast_add];ring
    · obtain ⟨f,hf,he⟩ := guess enc ok 1 0
      refine ⟨_,_,⟨1,0,_,by decide,⟨f,hf,rfl⟩,lt_of_lt_of_le (by positivity)
        (le_payoff hp he),rfl,rfl⟩,?_⟩
      simpa
    rintro _ _ ⟨n,t,_,hn,⟨f,hf,rfl⟩,hp',rfl,rfl⟩ he
    have hhf : f ∈ tasks enc R r n := hf.pad (Nat.le_floor (sub_nonpos.mp he))
    have hu := hh.exponential hn (show payoff p f ∈ prior (tasks enc R r) p n from ⟨f,hhf,le_rfl⟩) hp'.le
    rw [sub_nonpos,← Real.log_pow]
    exact Real.log_le_log hp' hu
  obtain ⟨b,hb,hb',he⟩ := tilted hh.positive dd
  exact ⟨b,hb,hb',fun n hn t f hf => he n hn t _ ⟨f,hf,rfl⟩⟩

end DirectProduct
