module

public import Proofs.Covering
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential potential of the coset hit counts. The forbidden set
for each doubling contains zero, so the new coset is disjoint. -/
@[expose] public section
noncomputable section
namespace ParityComposition.Code
open Finset Real
open scoped Classical symmDiff

variable {A : Type} [Fintype A] [DecidableEq A] {D C H : Finset (Finset A)} {s : Finset A}

def penalty (D C : Finset (Finset A)) (x : Finset A) := exp (-(hits D C x:ℝ))
def potential (D C : Finset (Finset A)) := ∑ x,penalty D C x

omit [Fintype A] in
theorem independent (h : lin D) (hs : s ∉ D) : Disjoint D (D.map (shift s).toEmbedding) := by
  apply disjoint_left.mpr
  intro u hu hm
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hm
  change s ∆ v ∈ D at hu
  exact hs (by simpa only [symmDiff_assoc,symmDiff_self,
    symmDiff_bot] using h.2 _ hu _ hv)

omit [Fintype A] in
theorem hits_grow (h : lin D) (hs : s ∉ D) (C : Finset (Finset A)) (x : Finset A) :
    hits (grow D s) C x = hits D C x + hits D C (s ∆ x) := by
  simp only [hits,grow,card_filter,sum_union (independent h hs),sum_map,Equiv.toEmbedding_apply]
  apply congrArg (_+·)
  refine sum_congr rfl fun y _ => ?_
  change (if s ∆ y ∆ x ∈ C then 1 else 0 : ℕ) = _
  rw [show s ∆ y ∆ x = y ∆ (s ∆ x) by ac_rfl]

def pairPenalty (D C : Finset (Finset A)) (s : Finset A) :=
  ∑ x,penalty D C x * penalty D C (s ∆ x)

theorem total_penalty (D C : Finset (Finset A)) :
    ∑ s,pairPenalty D C s = potential D C ^ 2 := by
  unfold pairPenalty potential
  rw [sum_comm,sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  apply congrArg (penalty D C x*·)
  simpa only [shift,Equiv.coe_fn_mk,symmDiff_comm x] using (shift x).sum_comp (penalty D C)

theorem extend (h : lin D) (p : (misses D (Insert.insert ∅ H)).Nonempty)
    (C : Finset (Finset A)) :
    ∃ s ∈ misses D H,#(grow D s) = 2*#D ∧
      potential (grow D s) C * #(misses D (Insert.insert ∅ H)) ≤ potential D C ^ 2 := by
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (pairPenalty D C) p
  have hn : s ∉ D := by
    intro he
    exact (mem_filter.mp hs).2 s he (by simp)
  have he : potential (grow D s) C = pairPenalty D C s := by
    simp [potential,penalty,hits_grow h hn,pairPenalty,Real.exp_add,mul_comm]
  refine ⟨s,mem_filter.mpr ⟨mem_univ _,fun j hj he => (mem_filter.mp hs).2 j hj
    (mem_insert_of_mem he)⟩,?_,?_⟩
  · rw [grow,card_union_of_disjoint (independent h hn),card_map,two_mul]
  have z := (sum_le_sum hmin).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => sum_nonneg fun x _ => mul_nonneg (exp_pos _).le (exp_pos _).le))
  rw [total_penalty,sum_const,nsmul_eq_mul,mul_comm,← he] at z
  exact z

theorem init_potential (C : Finset (Finset A)) {p : ℝ} (pc : p*N A = (#C:ℝ)) :
    potential {∅} C ≤ (N A:ℝ)*exp (-9/16*p) := by
  have h : exp (-1) ≤ 7/16 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4+1) (add_one_le_exp (1/4)) 4
    rw [← exp_nat_mul] at he
    norm_num at he
    linarith
  have e (x : Finset A) : penalty {∅} C x ≤ 1 - 9/16*(if x ∈ C then 1 else 0 : ℝ) := by
    rw [penalty,hits,card_filter,sum_singleton,show (∅ : Finset A) ∆ x = x from bot_symmDiff _]
    by_cases hx : x ∈ C <;>simp [hx]
    linarith
  refine le_trans (sum_le_sum fun x _ => e x) ?_
  rw [sum_sub_distrib,← mul_sum]
  have eq : ∑ x : Finset A,(if x ∈ C then 1 else 0 : ℝ) = #C := by simp
  rw [eq,← pc,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_finset]
  change (N A:ℝ) - _ ≤ _
  exact le_trans (by linarith) (mul_le_mul_of_nonneg_left (add_one_le_exp (-9/16*p))
    (show (0:ℝ) ≤ N A by positivity))

end ParityComposition.Code
