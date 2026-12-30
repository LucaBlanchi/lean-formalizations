module

public import Proofs.NoiseMinors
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

omit [Fintype ι] [DecidableEq ι] in
theorem score_add (f g : Finset ι → ℝ) :
    score e k (fun T => f T + g T) S = score e k f S + score e k g S := by
  simp only [score,inside,sum_add_distrib,mul_add]

omit [Fintype ι] [DecidableEq ι] in
theorem score_shift (hs : S.card=k) (a : ℝ) :
    score e k (fun _ => a) S = a := by
  have he : score e k (fun _ => a) S = a * score e k (fun _ => 1) S := by
    unfold score inside
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul];ring
  rw [he,score_const e hs,mul_one]

theorem w_pos (he : 0 < e) (hf : e < 1) (k j : ℕ) : 0 < w e k j := by
  have := sub_pos.mpr hf
  unfold w;positivity

theorem weighted_log {M W Z : ℝ} (hm : 0 < M) (hw : 0 < W) (hz : 0 < Z) :
    log M - log W ≤ (log Z-1) + M/Z/W := by
  have ht := log_le_sub_one_of_pos (div_pos (div_pos hm hz) hw)
  rw [log_div (div_pos hm hz).ne' hw.ne',log_div hm.ne' hz.ne'] at ht
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem score_ratio (f : Finset ι → ℝ) (he : 0 < e) (hf : e < 1) (Z : ℝ) :
    score e k (fun T => f T / Z / w e k T.card) S =
      (∑ j ∈ range (k+1), inside f j S)/Z := by
  rw [Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  unfold inside
  rw [mul_sum,Finset.sum_div]
  refine sum_congr rfl fun T ht => ?_
  rw [(mem_powersetCard.mp ht).2,mul_div_cancel₀ _ (w_pos he hf k j).ne']

def weighted (F : Matrix κ ι ℂ) (e : ℝ) (k : ℕ) (T : Finset ι) :=
  volume F T - log (w e k T.card)

theorem variational (F : Matrix κ ι ℂ) (he : 0 < e) (hf : e < 1) (hs : S.card=k)
    (h : ∀ T ⊆ S, 0 < minor F T) :
    score e k (weighted F e k) S ≤ logPower F (bitsOf S) 1 := by
  let Z := (1+signal F (bitsOf S)).det.re
  have hz : 0 < Z := (Complex.pos_iff.mp
    ((PosDef.one.add_posSemidef (signal_psd F (bitsOf S))).det_pos)).1
  have hh (T : Finset ι) (ht : T ⊆ S) :=
    weighted_log (h _ ht) (w_pos he hf k T.card) hz
  have hu := score_mono (k:=k) he hf hh
  rw [score_add (fun _ => log Z - 1) (fun T => minor F T / Z / w e k T.card),
    score_shift hs,score_ratio _ he hf,←principal F hs,div_self hz.ne',sub_add_cancel] at hu
  rw [logPower,Complex.ofReal_one,one_smul]
  exact hu


end Noise

end ManovaMoments
