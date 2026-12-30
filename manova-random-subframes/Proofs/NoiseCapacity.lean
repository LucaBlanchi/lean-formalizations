module

public import Proofs.NoiseGrowth
public import Proofs.NoiseScores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Noise
open Filter Topology Real
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {m n j k : ℕ} {γ p e ρ d : ℝ} {S T : Finset ι}
variable {F : Matrix κ ι ℂ}

theorem compare [Nonempty ι] (hg : 0 < γ) (hp : 0 < p) (hq : p < 1)
    (hM : (Fintype.card κ:ℝ)=γ*Fintype.card ι) (hK : (k:ℝ)=Fintype.card ι*p)
    (hN : Fintype.card κ ≤ Fintype.card ι) (hk : k < Fintype.card κ)
    (hb : Benchmark γ p 1 e) (hf : Regular F k)
    (hl : ∀ j ≤ k, -boundary (Fintype.card κ) (Fintype.card ι) j - j*d ≤ ave (volume F) j) :
    k * (logLaw γ p e - uniformCapacity k F 1) ≤ k*e*d+1 := by
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hm : (Fintype.card κ:ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hk' : (k:ℝ) < Fintype.card κ := by exact_mod_cast hk
  have hk0 : (0:ℝ)<k := by rw [hK]; positivity
  have he := (split_b hn hg hp hq hM hK hb).1
  have ht := average_bound he hb.2.1 hk' (k*logLaw γ p e) d
  have hu (b : Bits (Fin k)) :
      k*logLaw γ p e - pop b*d - (pop b-k*e)^2/(Fintype.card κ-k*e) ≤
        ave (weighted F e k) (support b).card := by
    have hj : (support b).card ≤ k := by simpa using card_le_univ (support b)
    rw [ave_weighted F e (hj.trans (hk.le.trans hN))]
    exact (score_bound hn hg hp hq hM hK hb hm hk' hj).trans (sub_le_sub (hl _ hj) le_rfl)
  have hh := ht.trans (E_mono ⟨he.le,hb.2.1.le⟩ hu)
  rw [←score_mean e (hk.le.trans hN)] at hh
  have hh' := hh.trans (ave_le (g:=fun S => logPower F (bitsOf S) 1) fun S hS =>
    variational F he hb.2.1 hS (fun T ht => hf.minor (hk.le.trans hN)
      ((card_le_card ht).trans_eq hS)))
  rw [uniformCapacity,mul_sub,mul_div_cancel₀ _ hk0.ne']
  linarith


end Noise

end ManovaMoments
