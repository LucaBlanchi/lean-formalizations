module

public import Proofs.NoiseMean
public import Proofs.NoiseCofactor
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

omit [DecidableEq ι] in
theorem arithmetic [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    (∑ i, log (a i)) ≤ Fintype.card ι * log ((∑ i, a i)/Fintype.card ι) := by
  let z := (∑ i, a i)/(Fintype.card ι:ℝ)
  have hn : (0:ℝ)<Fintype.card ι := by positivity
  have hp := sum_pos (s:=univ) (fun i _ => ha i) univ_nonempty
  have hz : 0 < z := div_pos hp hn
  have h (i) : log (a i) ≤ a i/z-1+log z := by
    have hh := log_le_sub_one_of_pos (div_pos (ha i) hz)
    rw [log_div (ha i).ne' hz.ne'] at hh;linarith
  have he := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_add_distrib,sum_sub_distrib,←sum_div,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,mul_one,show (∑ i, a i)/z = Fintype.card ι by unfold z;field_simp,
    sub_self,zero_add] at he
  exact he

def amplification (F : Matrix κ ι ℂ) (S : Finset ι) :=
  log (rt (gram F S)⁻¹ / S.card)

omit [Fintype ι] [DecidableEq κ] in
theorem amplifies (h : PosDef (gram F S)) (hs : 0<S.card) :
    (∑ i ∈ S, volume F (S.erase i)) - S.card*volume F S ≤ S.card*amplification F S := by
  let : Nonempty S := by obtain ⟨i,hi⟩ := card_pos.mp hs;exact ⟨⟨i,hi⟩⟩
  let a (i : S) := ((gram F S)⁻¹ i i).re
  have he (i : S) : PosDef (gram F (S.erase i.val)) := by
    let f : ↥(S.erase i.val) → S := fun j => ⟨j,erase_subset _ _ j.property⟩
    have hh : Injective f := fun _ _ ht => Subtype.ext (congrArg (Subtype.val : S → ι) ht)
    exact h.submatrix hh
  have hp (i : S) : 0 < minor F (S.erase i.val) := (Complex.pos_iff.mp (he i).det_pos).1
  have hq : 0 < minor F S := (Complex.pos_iff.mp h.det_pos).1
  have ha (i : S) : 0<a i := by
    rw [show a i = _ from diag_inv h i]
    exact div_pos (hp i) hq
  have hv (i : S) : log (a i) = volume F (S.erase i.val) - volume F S := by
    rw [show a i = _ from diag_inv h i,log_div (hp i).ne' hq.ne'];rfl
  have ht := arithmetic a ha
  simp only [hv,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe] at ht
  rw [sum_subtype S (p:=fun x => x ∈ S) (fun _ => Iff.rfl) (fun i => volume F (S.erase i)),
    amplification,rt,trace,Complex.re_sum]
  exact ht

omit [DecidableEq κ] in
theorem last_step (h : Regular F k) (hk : k ≤ Fintype.card ι) (hk' : 0<k) :
    L F (k-1) ≤ ave (amplification F) k := by
  cases k with
  | zero => omega
  | succ k =>
    have he (S : Finset ι) (hs : S.card=k+1) :
        (∑ i ∈ S, volume F (S.erase i)) - ((k:ℝ)+1)*volume F S ≤
          ((k:ℝ)+1)*amplification F S := by
      simpa only [hs,Nat.cast_succ] using amplifies (h S hs) (by omega)
    have hh := ave_le he
    rw [ave_sub,ave_mul,ave_mul,ave_erase _ hk,←mul_sub] at hh
    exact le_of_mul_le_mul_left hh (by positivity)


end Noise

end ManovaMoments
