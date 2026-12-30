module

public import Proofs.BiasRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

def slopeBit (p : ℝ) (r : ℕ) := (1-(p:ℂ))^r - (-(p:ℂ))^r
def δbit (p : ℝ) (r : ℕ) := (p:ℂ)*(1-(p:ℂ))^r + (1-(p:ℂ))*(-(p:ℂ))^r

theorem affine_bit (p : ℝ) (r : ℕ) (b : Bool) :
    bit p b^r = slopeBit p r*bit p b + δbit p r := by
  cases b <;> simp only [bit,slopeBit,δbit,Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem slopeBit_one (p : ℝ) : slopeBit p 1 = 1 := by simp [slopeBit]
theorem δbit_one (p : ℝ) : δbit p 1 = 0 := by unfold δbit;ring
theorem δbit_two (p : ℝ) : δbit p 2 = bernVar p := by unfold δbit bernVar;ring

theorem q_norm (hp : Density p) : ‖1-(p:ℂ)‖ ≤ 1 := by
  rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hp.2)]
  exact sub_le_self _ hp.1

theorem slopeBit_bound (hp : Density p) (r : ℕ) : ‖slopeBit p r‖ ≤ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_pow,norm_pow,norm_neg]
  linarith [pow_le_one₀ (norm_nonneg _) (q_norm hp) (n:=r),pow_le_one₀ (norm_nonneg _) hp.norm (n:=r)]

theorem δbit_bound (hp : Density p) (r : ℕ) : ‖δbit p r‖ ≤ 2 := by
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_neg]
  have h1 := mul_le_mul hp.norm (pow_le_one₀ (norm_nonneg _) (q_norm hp) (n:=r))
    (pow_nonneg (norm_nonneg _) _) zero_le_one
  have h2 := mul_le_mul (q_norm hp) (pow_le_one₀ (norm_nonneg _) hp.norm (n:=r))
    (pow_nonneg (norm_nonneg _) _) zero_le_one
  linarith

variable {V : Type} [Fintype V] [DecidableEq V] {m : Option ℕ}

def productWeight (p : ℝ) (d : V → ℕ) (S : Finset V) :=
  (∏ i ∈ S, slopeBit p (d i)) * ∏ i ∈ Sᶜ, δbit p (d i)

theorem product_bound (hp : Density p) (d : V → ℕ) (S : Finset V) :
    ‖productWeight p d S‖ ≤ 2^Fintype.card V := by
  rw [productWeight,norm_mul,norm_prod,norm_prod]
  refine (mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => slopeBit_bound hp (d i)))
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => δbit_bound hp (d i)))
    (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => by norm_num)).trans_eq ?_
  rw [prod_const,prod_const,←pow_add,card_add_card_compl]

theorem bit_product (hm : admissible (Fintype.card ι) p m) (hq : p ≤ 1)
    (e : V ↪ ι) (d : V → ℕ) :
    avg m p (fun b => ∏ i, bit p (b (e i)) ^ d i) =
      ∑ S, productWeight p d S * moment m (Fintype.card ι) p S.card := by
  have he (b : Bits ι) : (∏ i, bit p (b (e i)) ^ d i) =
      ∑ S, productWeight p d S * mix p (S.map e) b := by
    simp_rw [affine_bit,Fintype.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib,mix,prod_map,productWeight]
    ring
  simp_rw [he]
  rw [avg_sum]
  exact sum_congr rfl fun S _ => by rw [avg_mul,mix_mean hm hq,card_map]


end Bias

end ManovaMoments
