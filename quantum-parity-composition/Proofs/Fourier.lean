module
public import Proofs.FourierDefs
public import Proofs.Stabilization
public import Proofs.GapLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equivalence between moment tests and normalized Fourier tests. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {A B W H : Type} [Fintype W] [Fintype H] [Fintype A] [Fintype B] {q t : ℕ}


namespace Probe
open Code
open scoped symmDiff

theorem word_mask (l : List (Option A)) : word l = mask (supportWord l) := by
  induction l with
  | nil => ext;simp [word,supportWord,mask]
  | cons i l ih =>
    cases i with
    | none => rw [supportWord,← ih];ext;simp [word,letter]
    | some j =>
      ext x
      rw [supportWord,Code.xor,← ih]
      simp [mask,word,letter]

theorem fourier_expansion (p : Vec (Cube A)) : p = ∑ s, coeff p s • mask s := by
  ext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,eq_div_iff (by positivity),mul_comm]
  exact (invert p x).symm.trans (sum_congr rfl fun s _ => mul_comm _ _)

theorem character_orthogonal (s u : Finset A) :
    inner (mask s) (mask u) = if s=u then 2^Fintype.card A else 0 := by
  by_cases e : s=u
  · subst u;simp [inner,square,Cube]
  have z := Code.vanishing (q:=0) (low_constant (B:=A) 1) (card_pos.mpr
    (Finset.symmDiff_nonempty.mpr e))
  simpa [e,hat,inner,Code.xor] using z

theorem invert_test (c : Finset A → ℝ) :
    ∃ μ : Vec (Cube A), (∀ s, inner μ (mask s) = c s) ∧
      ∀ p : Vec (Cube A), inner μ p = ∑ s, coeff p s * c s := by
  let μ := ∑ s, (c s / 2^Fintype.card A) • mask s
  have e (s) : inner μ (mask s) = c s := by
    unfold μ
    rw [sum_left,sum_eq_single s]
    · rw [scale_left,character_orthogonal,ite_eq_left rfl,div_mul_cancel₀ _ (by positivity)]
    · intro w _ hw;rw [scale_left,character_orthogonal,ite_eq_right hw,mul_zero]
    simp
  refine ⟨μ,e,fun p => ?_⟩
  conv => lhs;rw [fourier_expansion p]
  simp only [sum_right,scale_right,e]

theorem duality (p : Vec (Cube A)) (r : ℝ) :
    FourierBound p t r ↔ fcbLE p t r := by
  constructor
  · intro h H _ u v D μ hc huv hv he
    let a := (√(inner v v))⁻¹
    have e : a*a*inner v v = 1 := by
      unfold a
      rw [← mul_inv,Real.mul_self_sqrt hv.le,inv_mul_cancel₀ hv.ne']
    have k := h H _ (a • u) (a • v) D (fun s => a*a*inner μ (mask s)) hc
      (by rw [scale_left,scale_right,huv,← mul_assoc,e])
      (by rw [scale_left,scale_right,← mul_assoc,e]) (fun l hl => by
        rw [← run_apply,map_smul,run_apply,scale_left,scale_right,he l hl,word_mask,mul_assoc])
    have g : (∑ s, coeff p s * (a*a*inner μ (mask s))) = a*a*inner μ p := by
      conv => rhs;rw [fourier_expansion p,sum_right,mul_sum]
      exact sum_congr rfl fun i _ => by rw [scale_right];ring
    rw [g,abs_mul,abs_of_nonneg (mul_self_nonneg a)] at k
    have y := mul_le_mul_of_nonneg_right k hv.le
    rwa [mul_comm (a*a) (|inner μ p|),mul_assoc,e,mul_one] at y
  intro h H _ u v D c hc hu hv he
  obtain ⟨μ,f,g⟩ := invert_test c
  have y := h H _ u v D μ hc (hu.trans hv.symm) (by rw [hv];norm_num)
    (fun l hl => by rw [word_mask,f,he l hl])
  rwa [g,hv,mul_one] at y

theorem restriction (f : Cube A → Bool) (B : Type) [Fintype B] (hA : Fintype.card A = 2*q)
    (hB : Fintype.card B = 2*q) {ε : ℝ} (p : 0 ≤ ε) (k : ε < 1/2) :
    sos (xorFn f (parity B)) (2*q) ∧ Q (xorFn f (parity B)) ε = Q f ε + q := by
  constructor
  · let g (x : Cube (A ⊕ B)) := sign (f (x ∘ Sum.inl))
    have hg : g ∈ low (A ⊕ B) (2*q+1) := by
      have e : g = ∑ s, coeff (fun x => sign (f x)) s • (fun x => mask s (x ∘ Sum.inl)) := by
        ext x
        have h := congrFun (fourier_expansion (fun x => sign (f x))) (x ∘ Sum.inl)
        simpa [Finset.sum_apply,g] using h
      rw [e]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
      exact low_mono (Nat.succ_le_succ ((card_le_univ i).trans hA.le))
        (low_prod i (fun j (x : Cube (A ⊕ B)) => sign (x (.inl j))) (fun j => low_bit _))
    apply sos_amplitude hg
      (low_mono (Nat.succ_le_succ ((card_univ (α:=B)).le.trans hB.le))
        (low_prod univ (fun j (x : Cube (A ⊕ B)) => sign (x (.inr j))) (fun j => low_bit _)))
    · intro x;exact sign_mul _
    · exact bits_square _
    intro x;unfold xorFn g;rw [sign_xor,parity_sign];rfl
  rw [Q_half _ p,Q_half _ p,parity_add _ _ p k,hB];omega

end Probe
end ParityComposition
