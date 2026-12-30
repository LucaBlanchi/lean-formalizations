module

public import Proofs.CosetDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two finite bounds in the proof of Theorem 11, with the
manuscript's constants. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Code
open Finset
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [DecidableEq A] {D : Finset (Finset A)}
    {p : ℝ} {q r : ℕ}

theorem fractions {a d m : ℝ} (hd : 1 < d) (hp : 0 < p) (hp' : p ≤ 1/2)
    (v : p*d ≤ 8*a) (lo : p*d/4 ≤ m) (hi : m ≤ p*d) :
    p^2/(32*a) ≤ m/(m+(d-m)*(d-1)) ∧ m^2/(m^2+(d-m)^2) ≤ p^2/(p^2+(1-p)^2) := by
  have hd' : 0 < d := by linarith
  have ha : 0 < a := by linarith [mul_pos hp hd']
  have hm : 0 < m := by linarith [mul_pos hp hd']
  have hw : 0 < d-m := by nlinarith
  have h₀ : 0 < d-1 := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ p^2*d^2 := by gcongr;nlinarith
      _ = p*d*(p*d) := by ring
      _ ≤ 4*m*(8*a) := mul_le_mul (by linarith) v (by positivity) (by positivity)
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ (mul_nonneg hm.le (by linarith : 0 ≤ 1-p))
    (show m*(1-p) ≤ p*(d-m) by linarith) 2
  linarith

theorem sharp_range (h : lin D) (p₁ : 0 < p) (p₂ : p ≤ 1/2)
    (v : p * #D ≤ 8*Fintype.card A) (pc : p*N A = (#{s : Finset A | r < #s}:ℝ))
    (m : ∀ s,p*#D/4 ≤ (hits D {t | r < #t} s:ℝ)) :
    p^2/(32*Fintype.card A:ℝ) ≤ error (test D) r ∧
      error (test D) r ≤ p^2/(p^2+(1-p)^2) := by
  let C := (univ : Finset (Finset A)).filter (fun t => r < #t)
  have he (s : Finset A) : hits D C s = #{u ∈ D | r < #(u ∆ s)} := by simp [hits,C]
  have h₀ : 0 < #D := card_pos.mpr ⟨∅,h.1⟩
  have hd : 1 < #D := by
    have hh : 0 < hits D C ∅ := by
      exact_mod_cast (lt_of_lt_of_le (by positivity) (m ∅) : (0:ℝ) < hits D C ∅)
    obtain ⟨u,hu⟩ := card_pos.mp hh
    obtain ⟨hu,hy⟩ := mem_filter.mp hu
    exact one_lt_card.mpr ⟨u,hu,∅,h.1,by intro h;subst u;simp [C] at hy⟩
  have lo : p*#D/4 ≤ (missing D r:ℝ) := by
    obtain ⟨s,e⟩ := missing_attained D r
    rw [← e,← he]
    exact m s
  have hi : (missing D r:ℝ) ≤ p*#D := by
    obtain ⟨s,e⟩ := low_hits D C
    have hv : missing D r ≤ hits D C s := Nat.sInf_le
      (s:={m : ℕ | ∃ z,#{u ∈ D | r < #(u ∆ z)} = m}) ⟨s,(he s).symm⟩
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N A by positivity)
    rw [mul_comm p,mul_assoc,pc]
    exact_mod_cast (Nat.mul_le_mul_right _ hv).trans e
  obtain ⟨b,c⟩ := fractions (by exact_mod_cast hd) p₁ p₂ v lo hi
  obtain ⟨y,z,j,k⟩ := chain h hd r
  exact ⟨(b.trans y).trans z,(j.trans k).trans c⟩

theorem sharp_gap {a b : ℕ} (u : 0 < a) (l : q < a) (v : 2*b ≤ q) (e : r+b = q)
    (p₁ : 0 < tail a r) (p₂ : tail a r ≤ 1/2) (y : 16*a*tail a q ≤ tail a r^2) :
    ∃ E : Finset (Finset (Fin a)), #E ≤ a ∧
      sos (xorFn (test E) (parity (Fin (2*b)))) q ∧
      tail a r^2/(32*a:ℝ) ≤ error (xorFn (test E) (parity (Fin (2*b)))) q ∧
      error (xorFn (test E) (parity (Fin (2*b)))) q ≤ tail a r^2/(tail a r^2+(1-tail a r)^2) := by
  let C : Finset (Finset (Fin a)) := {s | r < #s}
  let H : Finset (Finset (Fin a)) := {s | q < #s}
  have z : ∅ ∉ H := by simp [H]
  have g : 0 < #H := card_pos.mpr ⟨univ,by simp [H,l]⟩
  have c (r) : tail a r * N (Fin a) = (#{s : Finset (Fin a) | r < #s}:ℝ) := by
    simp [tail,N]
  have f : 16*Fintype.card (Fin a)*(#H:ℝ) ≤ tail a r^2*N (Fin a) := by
    rw [Fintype.card_fin,show (#H:ℝ) = tail a q*N (Fin a) from (c q).symm,← mul_assoc]
    exact mul_le_mul_of_nonneg_right y (by positivity)
  obtain ⟨D,E,h,k,w,i,s,t⟩ :=
    dense_code C H z g (by simpa) p₁ p₂ (c r) f
  rw [Fintype.card_fin] at k i
  refine ⟨E,k,?_⟩
  rw [← w]
  refine ⟨exact_degree h (fun u hu => le_of_not_gt fun x => s u hu (mem_filter.mpr ⟨mem_univ _,x⟩))
    _ (by simpa),?_⟩
  have d : error (xorFn (test D) (parity (Fin (2*b)))) q = error (test D) r :=
    e ▸ parity_error _ (Fintype.card_fin _) r
  rw [d]
  simpa only [Fintype.card_fin] using sharp_range h p₁ p₂ (by simpa) (c r) t

end ParityComposition.Code
