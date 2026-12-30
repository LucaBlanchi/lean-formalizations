module

public import Proofs.NoiseAmplification
public import Proofs.NoiseCapacity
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

def excess (F : Matrix κ ι ℂ) (k : ℕ) :=
  ave (amplification F) k - b (Fintype.card κ) (Fintype.card ι) (k-1:ℕ)

omit [DecidableEq κ] in
theorem empty (F : Matrix κ ι ℂ) : ave (volume F) 0 = 0 := by
  simp [ave,layer,volume,minor,det_isEmpty]

omit [DecidableEq κ] in
theorem singleton (hu : ∀ i, (Fᴴ*F) i i=1) (hn : 1 ≤ Fintype.card ι) :
    ave (volume F) 1 = 0 := by
  rw [←ave_const hn 0]
  refine ave_congr fun S hs => ?_
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  rw [volume,minor,det_eq_elem_of_subsingleton _ ⟨i,mem_singleton_self _⟩,
    gram_entry,hu,Complex.one_re,log_one]

theorem steps (hf : Regular F k) (hm : k ≤ Fintype.card κ) (hn : Fintype.card κ ≤ Fintype.card ι)
    (hj : j < k) :
    L F j ≤ b (Fintype.card κ) (Fintype.card ι) j + excess F k := by
  have he (l) (hl : j ≤ l) (hk : l < k) :
      L F j - b (Fintype.card κ) (Fintype.card ι) j ≤
        L F l - b (Fintype.card κ) (Fintype.card ι) l := by
    induction l,hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih => exact (ih (by omega)).trans (monotone hf hm hn hk)
  unfold excess
  linarith only [he (k-1) (by omega) (by omega),last_step hf (hm.trans hn) (by omega)]

theorem excess_pos (hf : Regular F k) (hm : k ≤ Fintype.card κ)
    (hn : Fintype.card κ ≤ Fintype.card ι) (hu : ∀ i, (Fᴴ*F) i i=1) (hk : 0 < k) :
    0 ≤ excess F k := by
  have he := steps hf hm hn hk
  have hp : (0:ℝ) < Fintype.card κ := by exact_mod_cast hk.trans_le hm
  have hq : (Fintype.card κ:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  rw [L,empty,singleton hu (by omega),Nat.cast_zero,b_zero hp hq,sub_zero,zero_add] at he
  exact he

theorem lower_volume (hf : Regular F k) (hm : k < Fintype.card κ)
    (hn : Fintype.card κ ≤ Fintype.card ι) (j) (hj : j ≤ k) :
    -boundary (Fintype.card κ) (Fintype.card ι) j - j*excess F k ≤ ave (volume F) j := by
  have hp : (0:ℝ) < Fintype.card κ := by exact_mod_cast (show 0<Fintype.card κ by omega)
  have hq : (Fintype.card κ:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  induction j with
  | zero =>
    simp [boundary,piece,empty,div_self hp.ne',div_self (hp.trans_le hq).ne']
  | succ j ih =>
    have he := steps hf hm.le hn hj
    have hu := boundary_step hp hq
      (show (j:ℝ)+1<Fintype.card κ by exact_mod_cast hj.trans_lt hm)
    rw [L] at he
    rw [Nat.cast_succ]
    linarith only [he,hu,ih (by omega)]


end Noise

end ManovaMoments
