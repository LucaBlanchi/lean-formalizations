module
public import Proofs.Grow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Greedy coverage of every coset subject to simultaneous avoidance. -/
@[expose] public section
noncomputable section
namespace ParityComposition
namespace Code
open Finset
open scoped Classical symmDiff

variable {A B W : Type} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] {q r j : ℕ}
variable {D C H : Finset (Finset A)}


open Real

theorem grow_code (h : lin D) {E : Finset (Finset A)} (e : test D = test E) (s : Finset A) :
    test (grow D s) = test (Insert.insert s E) := by
  ext x
  have v : (∀ i ∈ D, mask i x = 1) ↔ (∀ i ∈ E, mask i x = 1) := by
    simpa [test] using congrFun e x
  simp only [test,decide_eq_decide,forall_mem_insert,← v]
  constructor
  · intro l
    refine ⟨l _ (mem_grow.mpr (Or.inr ?_)),fun i hi => l _ (mem_grow.mpr (.inl hi))⟩
    rw [symmDiff_self];exact h.1
  rintro ⟨g,f⟩ i hi
  rcases mem_grow.mp hi with a|a
  · exact f i a
  simpa only [xor,g,one_mul] using f _ a

def Built (D H : Finset (Finset A)) (j : ℕ) :=
  lin D ∧ #D ≤ 2^j ∧ (∀ t ∈ D, t ∉ H) ∧ ∃ E, #E ≤ j ∧ test D = test E

theorem grow_built (h : Built D H j) {s : Finset A} (g : ∀ i ∈ D, i ∆ s ∉ H) :
    Built (grow D s) H (j+1) := by
  obtain ⟨h,v,k,E,z,e⟩ := h
  refine ⟨grow_lin h s,?_,?_,Insert.insert s E,(card_insert_le _ _).trans (by omega),grow_code h e s⟩
  · refine (card_union_le _ _).trans ?_
    rw [card_map,pow_succ];omega
  intro i hi
  rcases mem_grow.mp hi with a|a
  · exact k _ a
  simpa only [symmDiff_comm (s ∆ i) s,cancel] using g _ a

theorem build (C H : Finset (Finset A)) (h : ∅ ∉ H) {p : ℝ} (p₂ : p ≤ 1)
    (pc : p*N A = (#C:ℝ)) (j : ℕ) (u : (2:ℝ)^j * #H ≤ p/2*N A) :
    ∃ D, Built D H j ∧ (#(misses D C):ℝ) ≤
      (N A:ℝ)*(1-p/2)*exp (-p/2*2^j) := by
  have n : (0:ℝ) < N A := by unfold N; positivity
  have m : (0:ℝ) < N A*(1-p/2) := mul_pos n (by linarith)
  induction j with
  | zero =>
    refine ⟨{∅}, ⟨by simp [lin],by simp,by simp [h],∅,by simp,by ext;simp [test,mask]⟩,?_⟩
    have e : misses {∅} C = Cᶜ := by
      ext s
      simp [misses,show (∅ : Finset A) ∆ s = s from bot_symmDiff _]
    rw [e,card_compl,Nat.cast_sub (card_le_univ C),Fintype.card_finset,← pc,pow_zero,mul_one]
    have z := mul_le_mul_of_nonneg_left (add_one_le_exp (-p/2)) m.le
    refine le_trans ?_ z
    change (N A:ℝ)-p*N A ≤ _
    nlinarith [mul_nonneg n.le (sq_nonneg p)]
  | succ j ih =>
    have u' := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ j)) (Nat.cast_nonneg #H)).trans u
    obtain ⟨D,g,y⟩ := ih u'
    have v := many_shifts D H
    have f : (N A:ℝ)*(1-p/2) ≤ #(misses D H) := by
      have l : (N A:ℝ) ≤ #(misses D H) + (#D:ℝ)*#H := by exact_mod_cast v
      have e : (#D:ℝ) * #H ≤ 2^j * #H := by gcongr; exact_mod_cast g.2.1
      linarith
    have k : 0 < #(misses D H) := by exact_mod_cast lt_of_lt_of_le m f
    obtain ⟨s,hs,r⟩ := step (card_pos.mp k) C
    refine ⟨grow D s,grow_built g (mem_filter.mp hs).2,?_⟩
    apply le_of_mul_le_mul_right _ m
    have l : (#(misses (grow D s) C):ℝ) * #(misses D H) ≤ (#(misses D C):ℝ)^2 :=
      by exact_mod_cast r
    refine (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)).trans (l.trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) y 2).trans_eq ?_))
    rw [pow_succ 2 j,show -p/2*(2^j*2) = -p/2*2^j + -p/2*2^j by ring,Real.exp_add]
    ring

end Code
end ParityComposition
