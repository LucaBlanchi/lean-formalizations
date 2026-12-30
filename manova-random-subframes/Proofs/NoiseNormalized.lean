module

public import Proofs.NoiseWelch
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

theorem dist_pos (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card < k)
    {i : ι} (hi : i ∉ S) : 0 < dist F S i := by
  have he := hf.minor hk (show (insert i S).card ≤ k by rwa [card_insert_of_notMem hi])
  rw [minor_one (hf.sub hk hs.le) hi] at he
  exact pos_of_mul_pos_right he (hf.minor hk hs.le).le

theorem normalized_diag (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card < k)
    (i : ↥(univ \ S)) :
    ((normalized F S)ᴴ * normalized F S) i i = 1 := by
  have hd := dist_pos hf hk hs (mem_sdiff.mp i.property).2
  have he : (Real.sqrt (dist F S i):ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.mpr hd).ne'
  rw [normalized_entry (hf.sub hk hs.le),←dist_eq (hf.sub hk hs.le),
    mul_right_comm,←pow_two,inv_pow,←Complex.ofReal_pow,sq_sqrt hd.le,inv_mul_cancel₀]
  exact_mod_cast hd.ne'

theorem normalized_off (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card < k)
    (i l : ↥(univ \ S)) :
    ‖((normalized F S)ᴴ * normalized F S) i l‖^2 =
      ‖residual F S i l‖^2 / (dist F S i * dist F S l) := by
  have hi := dist_pos hf hk hs (mem_sdiff.mp i.property).2
  have hl := dist_pos hf hk hs (mem_sdiff.mp l.property).2
  rw [normalized_entry (hf.sub hk hs.le)]
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,
    sq_sqrt hi.le,sq_sqrt hl.le]
  field_simp

def ratio (F : Matrix κ ι ℂ) (S : Finset ι) (i l : ι) :=
  minor F (insert i (insert l S)) * minor F S /
    (minor F (insert i S) * minor F (insert l S))

theorem ratio_eq (hf : Regular F k) (hk : k ≤ Fintype.card ι) (hs : S.card < k)
    (i l : ↥(univ \ S)) (hil : i ≠ l) :
    ratio F S i l = 1 - ‖((normalized F S)ᴴ * normalized F S) i l‖^2 := by
  have hi := (mem_sdiff.mp i.property).2
  have hl := (mem_sdiff.mp l.property).2
  have h1 := dist_pos hf hk hs hi
  have h2 := dist_pos hf hk hs hl
  have h3 := hf.minor hk hs.le
  have hu := hf.sub hk hs.le
  rw [normalized_off hf hk hs,ratio,minor_two hu hi hl (fun e => hil (Subtype.ext e)),
    minor_one hu hi,minor_one hu hl]
  field_simp


end Noise

end ManovaMoments
