module

public import Proofs.Uniform
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Draw positions with replacement. A collision allows a fall-back
algorithm, so the possible loss is bounded by the probability of collision. -/
@[expose] public section
noncomputable section
namespace DirectProduct
open Finset Filter Topology
open scoped Classical

variable {X : Type} [Fintype X] {m n : ℕ}

def empirical (x : Word X n) (i : X) := (n:ℝ)⁻¹ * ∑ j : Fin n, if x j = i then (1:ℝ) else 0

theorem empirical_law (x : Word X n) (hn : 0 < n) : law (empirical x) := by
  constructor
  · intro i
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;>norm_num)
  unfold empirical
  rw [← mul_sum,sum_comm]
  simp [hn.ne']

theorem empirical_payoff (x : Word X n) (f : Word X m → ℝ) :
    payoff (empirical x) f =
      (Fintype.card (Fin m → Fin n) : ℝ)⁻¹ * ∑ σ : Fin m → Fin n, f (x ∘ σ) := by
  unfold payoff empirical
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,
    Nat.cast_pow,inv_pow,← mul_sum,mul_assoc]
  congr 1
  simp only [Fintype.prod_sum (κ:=fun _ : Fin m => Fin n),sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have h (y : Word X m) : (∀ i ∈ (univ : Finset (Fin m)),x (σ i) = y i) ↔ x ∘ σ = y :=
    ⟨fun h => funext fun i => h i (mem_univ _),fun h i _ => congrFun h i⟩
  simp only [prod_boole,h,ite_mul,one_mul,zero_mul]
  exact Fintype.sum_ite_eq _ _

def clean (m n : ℕ) := (n.descFactorial m : ℝ)/(n:ℝ)^m

theorem clean_frequency (m n : ℕ) :
    (Fintype.card (Fin m → Fin n) : ℝ)⁻¹ *
      (∑ σ : Fin m → Fin n, if Function.Injective σ then (1:ℝ) else 0) = clean m n := by
  let e : {σ : Fin m → Fin n // Function.Injective σ} ≃ (Fin m ↪ Fin n) :=
    ⟨fun f => ⟨f.val,f.property⟩,fun f => ⟨f,f.injective⟩,fun _ => rfl,fun _ => rfl⟩
  rw [sum_boole,← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_embedding_eq]
  simp [clean,div_eq_mul_inv,mul_comm]

theorem clean_limit (m : ℕ) : Tendsto (clean m) atTop (𝓝 1) := by
  induction m with
  | zero =>
    have e : clean 0 = fun _ => 1 := by ext;simp [clean]
    rw [e];exact tendsto_const_nhds
  | succ m ih =>
    have h : Tendsto (fun n : ℕ => 1-(m:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
        (tendsto_const_nhds.div_atTop (a:=(m:ℝ)) tendsto_natCast_atTop_atTop)
    have t := h.mul ih
    rw [one_mul] at t
    apply t.congr'
    filter_upwards [eventually_gt_atTop m] with n hn
    simp only [clean,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn.le,pow_succ]
    have hn' : 0 < n := by omega
    field_simp

end DirectProduct
