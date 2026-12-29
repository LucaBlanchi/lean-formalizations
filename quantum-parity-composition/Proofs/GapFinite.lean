module
public import Proofs.Generator
public import Proofs.Coset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomial descriptions with a positive quantum error and an exact two-square representation. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


variable {p : ℝ}

theorem averaged (h : lin D) (p₂ : p ≤ 1/2)
    (pc : p*N A = (#{s : Finset A | r < #s}:ℝ)) :
    error (test D) r ≤ 4 * p^2 := by
  let C : Finset (Finset A) := {s : Finset A | r < #s}
  obtain ⟨s,e⟩ := low_hits D C
  let l := #{u ∈ D | #(u ∆ s) ≤ r}
  have f : hits D C s + l = #D := by
    simpa [hits,C,l] using card_filter_add_card_filter_not (s:=D) (fun u => r < #(u ∆ s))
  have g : (hits D C s:ℝ) ≤ (#D:ℝ) * p := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N A by unfold N; positivity)
    rw [mul_assoc,pc]
    exact_mod_cast e
  have t : (hits D C s:ℝ) + l = #D := by exact_mod_cast f
  have z : (#D:ℝ) ≤ 2*l := by nlinarith
  have y := card_pos.mpr (show D.Nonempty from ⟨∅,h.1⟩)
  have w : 0 < l := by
    have u : #D ≤ 2*l := by exact_mod_cast z
    omega
  refine (error_upper h s rfl w).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have k := pow_le_pow_left₀ (by linarith : 0 ≤ (#D-l:ℝ)) (by linarith :
    (#D-l:ℝ) ≤ (#D:ℝ) * p) 2
  have x := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) z 2) (sq_nonneg p)
  nlinarith [sq_nonneg (p*((#D:ℝ)-l))]

theorem reverse_error (h : lin D) (p₁ : 0 < p)
    (v : p * #D ≤ 8*Fintype.card A) (m : ∀ s : Finset A, ∃ u ∈ D, r < #(u ∆ s)) :
    p^2/(8*Fintype.card A:ℝ)^2 ≤ error (test D) r := by
  obtain ⟨u,i,g⟩ := m ∅
  have hd : 1 < #D := by
    have z : u ≠ ∅ := by intro e;rw [e] at g; simp at g
    exact one_lt_card.mpr ⟨u,i,∅,h.1,z⟩
  refine le_trans ?_ (sharp h m hd)
  have b : (1:ℝ) < #D := by exact_mod_cast hd
  have a : (0:ℝ) < 8 * Fintype.card A := (mul_pos p₁ (by linarith : (0:ℝ) < #D)).trans_le v
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) v 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem finite_gap {a b : ℕ} (u : 0 < a) (l : q < a) (v : 2*b ≤ q) (e : r+b = q)
    (p₁ : 0 < tail a r) (p₂ : tail a r ≤ 1/2) (y : 16*a*tail a q ≤ tail a r^2) :
    ∃ E : Finset (Finset (Fin a)), #E ≤ a ∧
      sos (xorFn (test E) (parity (Fin (2*b)))) q ∧
      tail a r^2/(8*a:ℝ)^2 ≤ error (xorFn (test E) (parity (Fin (2*b)))) q ∧
      error (xorFn (test E) (parity (Fin (2*b)))) q ≤ 4*tail a r^2 := by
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
    generate C H z g (by simpa) p₁ (by linarith) (c r) f
  rw [Fintype.card_fin] at k i
  refine ⟨E,k,?_⟩
  rw [← w]
  refine ⟨exact_degree h (fun u hu => le_of_not_gt fun x => s u hu (mem_filter.mpr ⟨mem_univ _,x⟩))
    _ (by simpa),?_⟩
  have d : error (xorFn (test D) (parity (Fin (2*b)))) q = error (test D) r :=
    e ▸ parity_error _ (Fintype.card_fin _) r
  rw [d]
  have p := reverse_error (r:=r) h p₁ (by simpa) (fun x => by
    obtain ⟨j,hj,e⟩ := t x;exact ⟨j,hj,(mem_filter.mp e).2⟩)
  rw [Fintype.card_fin] at p
  exact ⟨p,averaged h p₂ (c r)⟩

end Code
end ParityComposition
