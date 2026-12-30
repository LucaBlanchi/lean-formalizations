module

public import Proofs.SamplingMGF
public import Proofs.SamplingChance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Sampling
open Filter Topology ConvexLaw Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m : Option ℕ} {M L K ε γ p ρ t : ℝ} {f g h : ℝ → ℝ}
variable {X Y : Bits ι → ℝ}

def step (K ε : ℝ) := min (1/K) (ε/2/K^2)
def cost (K ε : ℝ) := step K ε*ε/2

theorem cost_pos (hK : 0 < K) (he : 0 < ε) : 0 < cost K ε := by
  unfold cost step
  positivity

theorem mgf_tail (hp : Density p) (hK : 0 < K) (he : 0 < ε) (hX : LipschitzBits K X)
    (A : Set (Bits ι)) (ha : ∀ b ∈ A, Fintype.card ι * ε ≤ |X b-E p X|) :
    E p (A.indicator (fun _ => 1)) ≤ 2*exp (-cost K ε*Fintype.card ι) := by
  let t := step K ε
  let n : ℝ := Fintype.card ι
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have ht1 : t*K ≤ 1 := (le_div_iff₀ hK).mp (min_le_left _ _)
  have ht2 : t*K^2 ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hf (b : Bits ι) : A.indicator (fun _ => (1:ℝ)) b ≤
      exp (-(t*n*ε)) * (exp (t*(X b-E p X)) + exp (-t*(X b-E p X))) := by
    by_cases h : b∈A
    · rw [Set.indicator_of_mem h,mul_add,←exp_add,←exp_add]
      rcases le_abs.mp (ha b h) with h'|h'
      · apply le_add_of_le_of_nonneg _ (exp_pos _).le
        rw [one_le_exp_iff]
        change n*ε ≤ _ at h'
        linarith [mul_le_mul_of_nonneg_left h' ht.le]
      apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [one_le_exp_iff]
      change n*ε ≤ _ at h'
      linarith [mul_le_mul_of_nonneg_left h' ht.le]
    rw [Set.indicator_of_notMem h]
    positivity
  have hu := E_mono hp hf
  rw [E_mul,E_add] at hu
  have h1 := mgf hp hX (t:=t) (by rwa [abs_of_pos ht])
  have h2 := mgf hp hX (t:=-t) (by rwa [abs_neg,abs_of_pos ht])
  rw [neg_mul,neg_sq] at h2
  apply hu.trans
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (exp_pos _).le)
  rw [←two_mul,mul_left_comm,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  change -(t*n*ε)+n*(t*K)^2 ≤ -(t*ε/2)*n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_left ht2 (mul_nonneg hn ht.le)]

theorem probability [Nonempty ι] (hv : Valid (Fintype.card ι) p m)
    (hK : 0 < K) (he : 0 < ε) (hX : LipschitzBits K X)
    (A : Set (Bits ι)) (ha : ∀ b ∈ A, Fintype.card ι * ε ≤ |X b-E p X|) :
    chance p m A ≤ (Fintype.card ι+1:ℝ)*(2*exp (-cost K ε*Fintype.card ι)) :=
  (chance_bound hv A).trans (mul_le_mul_of_nonneg_left
    (mgf_tail ⟨hv.hp.le,hv.hq.le⟩ hK he hX A ha) (by positivity))

end Sampling

end ManovaMoments
