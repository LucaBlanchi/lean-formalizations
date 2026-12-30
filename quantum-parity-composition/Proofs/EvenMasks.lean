module

public import Proofs.BarrierSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Walsh characters on the even half of the cube. Complementary masks
coincide there, so only one copy enters the middle frame. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Even
open Finset Code
open scoped Classical symmDiff

variable {A : Type} [Fintype A] {q : ℕ}

def half (A : Type) [Fintype A] : Finset (Cube A) := {x : Cube A | parity A x = false}
def middle (i : A) (q : ℕ) : Finset (Finset A) := {s : Finset A | i ∉ s ∧ #s ≤ q ∧ #(sᶜ) ≤ q}
def high (A : Type) [Fintype A] (q : ℕ) : Finset (Finset A) := {s : Finset A | q < #s}

theorem indicator (x : Cube A) : (if x ∈ half A then (2:ℝ) else 0) = 1+mask univ x := by
  rw [show mask univ x = sign (parity A x) from (parity_sign x).symm]
  cases h : parity A x <;>norm_num [half,h]

theorem half_size [Nonempty A] : 2 * #(half A) = 2^Fintype.card A := by
  have he := sum_congr (s₁:=univ) rfl (fun x _ => indicator (A:=A) x)
  have hz : ∑ x : Cube A,mask univ x = 0 := by
    have hh := Code.vanishing (q:=0) (low_constant (B:=A) 1) (s:=univ) (by rw [card_univ];exact Fintype.card_pos)
    simpa [hat,inner] using hh
  rw [sum_add_distrib,hz,add_zero,←sum_filter] at he
  simp [Cube,mul_comm] at he
  exact_mod_cast he

instance half_nonempty [Nonempty A] : Nonempty ↥(half A) := by
  have h := half_size (A:=A)
  exact (card_pos.mp (by have := pow_pos (by decide : (0:ℕ)<2) (Fintype.card A);omega :
    0 < #(half A))).to_subtype

theorem compl_mask (s : Finset A) (x : Cube A) : mask (sᶜ) x = mask univ x * mask s x := by
  rw [←Code.xor,show (univ:Finset A) ∆ s = sᶜ by ext;simp [mem_symmDiff]]

theorem agree (s : Finset A) (x : ↥(half A)) : mask (sᶜ) x.val = mask s x.val := by
  have h := indicator x.val
  rw [ite_eq_left x.property] at h
  rw [compl_mask,show mask univ x.val = 1 by linarith,one_mul]

theorem orthogonal (i : A) (s t : Finset A) (hs : i ∉ s) (ht : i ∉ t) :
    ∑ x : ↥(half A),mask s x.val * mask t x.val = if s=t then (#(half A):ℝ) else 0 := by
  by_cases e : s=t
  · subst t;simp [square]
  have e' : sᶜ ≠ t := fun h => ht (h ▸ mem_compl.mpr hs)
  rw [ite_eq_right e]
  have eq (x : Cube A) : (if x ∈ half A then (2:ℝ) else 0) * (mask s x * mask t x) =
      mask s x * mask t x + mask (sᶜ) x * mask t x := by rw [indicator,compl_mask];ring
  have h := sum_congr (s₁:=univ) rfl fun x _ => eq x
  simp only [ite_mul,zero_mul,←sum_filter,sum_add_distrib,←mul_sum] at h
  rw [filter_mem_eq_inter,univ_inter,←sum_coe_sort] at h
  change 2*_ = inner (mask s) (mask t) + inner (mask (sᶜ)) (mask t) at h
  have ht := Probe.character_orthogonal s t
  have ht' := Probe.character_orthogonal (sᶜ) t
  rw [ite_eq_right e] at ht
  rw [ite_eq_right e'] at ht'
  have hh : 2 * (∑ x : ↥(half A),mask s x.val * mask t x.val) = 0 :=
    h.trans ((congrArg₂ (·+·) ht ht').trans (zero_add _))
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem paired_sum (i : A) (hn : Fintype.card A ≤ 2*q)
    (f : Finset A → ℝ) (hf : ∀ s,f (sᶜ) = f s) :
    (∑ s,f s) = 2 * ∑ s ∈ high A q,f s + 2 * ∑ s ∈ middle i q,f s := by
  let g (s : Finset A) := (if q < #s then f s else 0) +
    if i ∉ s ∧ #s ≤ q ∧ #(sᶜ) ≤ q then f s else 0
  have he (s : Finset A) : g s + g (sᶜ) = f s := by
    have h := card_compl_add_card s
    unfold g
    simp only [compl_compl,mem_compl,not_not,hf]
    by_cases hi : i ∈ s <;> simp only [hi,not_true_eq_false,false_and,true_and,
      not_false_eq_true,ite_false] <;> split_ifs <;> simp
    all_goals omega
  have h := sum_congr (s₁:=univ) rfl fun s _ => he s
  let e : Finset A ≃ Finset A := ⟨(fun s => sᶜ),(fun s => sᶜ),compl_compl,compl_compl⟩
  have ea : ∑ s : Finset A,g (sᶜ) = ∑ s,g s := e.sum_comp g
  rw [sum_add_distrib,ea] at h
  simp only [g,←sum_filter,sum_add_distrib] at h
  unfold high middle
  linarith

theorem middle_size (i : A) (hn : Fintype.card A ≤ 2*q) :
    2 * #(high A q) + 2 * #(middle i q) = 2^Fintype.card A := by
  have he := paired_sum i hn (fun _ => 1) (fun _ => rfl)
  simp [Fintype.card_finset] at he
  exact_mod_cast he.symm

end ParityComposition.Even
