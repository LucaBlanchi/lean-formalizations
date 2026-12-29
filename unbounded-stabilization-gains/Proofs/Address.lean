module

public import Proofs.Coding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Medium displacements are sent as a quotient in unary and a bounded residue.
The two displacements at a large step are sent in unary without splitting. -/
@[expose] public section
namespace ChainLengths
open Finset
open scoped Classical

variable {B i j k : ℕ} {S : Finset ℕ} {f g : ℕ → ℕ}

def width (k : ℕ) := 64*k*k

theorem width_pos (hk : 0 < k) : 0 < width k := by unfold width; positivity

theorem address_space (hk : 64 ≤ k) :
    width k * (width k * (8*k+1)) ≤ 2^k := by
  have bound : 65536*k^5 ≤ 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h := Nat.pow_le_pow_left (show 10*(k+1) ≤ 11*k by omega) 5
      rw [mul_pow,mul_pow] at h
      rw [pow_succ 2 k]
      linarith only [h,ih,Nat.zero_le (k^5)]
  unfold width
  linarith only [bound,Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 4 ≤ 5),
    Nat.zero_le (k^5)]

namespace Trace
variable (tr : Trace B)

def Addresses (z : ℕ → ℕ) : Prop := z = tr.u ∨ z = tr.v

theorem costs_mid (hk : 0 < k) (hz : tr.Addresses f) :
    ∑ i ∈ tr.mid k, (i-f i) ≤ B*width k := by
  refine tr.displacements (filter_subset _ _) (slow_gt hk) ?_ ?_
  · intro i hi
    exact (lt_of_not_ge (mem_filter.mp hi).2.1).le
  intro i hi
  obtain ⟨hl,hm⟩ := mem_filter.mp hi
  have ht := mem_range.mp hl
  have h := tr.mid_operands hk ht hm
  rcases hz with rfl|rfl
  · exact ⟨(tr.gate _ ht).left,h.2.1⟩
  exact ⟨(tr.gate _ ht).right,h.2.2⟩

theorem costs_large (hz : tr.Addresses f) :
    ∑ i ∈ tr.large, (i-f i) ≤ B := by
  conv => rhs; rw [← mul_one B]
  refine tr.displacements (filter_subset _ _) (by norm_num : (1:ℝ) < 7/4) ?_ ?_
  · intro i hi
    exact (mem_filter.mp hi).2
  intro i hi
  obtain ⟨hl,hm⟩ := mem_filter.mp hi
  have ht := mem_range.mp hl
  have h := tr.big_operands ht hm
  rcases hz with rfl|rfl
  · exact ⟨(tr.gate _ ht).left,h.2.1⟩
  exact ⟨(tr.gate _ ht).right,h.2.2⟩

noncomputable def tax (k : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ :=
  (if tr.Mid k i then (i-z i)/width k else 0) +
  (if tr.Large i then i-z i else 0)

theorem tax_le (hk : 0 < k) (hz : tr.Addresses f) :
    ∑ i ∈ range B, tr.tax k f i ≤ B+B := by
  simp only [tax,sum_add_distrib,← sum_filter]
  refine Nat.add_le_add ?_ (tr.costs_large hz)
  apply Nat.le_of_mul_le_mul_right _ (width_pos hk)
  rw [sum_mul]
  exact (sum_le_sum (fun i _ => Nat.div_mul_le_self (i-f i) _)).trans (tr.costs_mid hk hz)

noncomputable def offset (k i : ℕ) : ℕ :=
  joinCode (width k) ((i-tr.u i)%width k)
    (joinCode (width k) ((i-tr.v i)%width k) (tr.q i))

theorem offset_lt (hk : 64 ≤ k) : ∀ i ∈ tr.mid k, tr.offset k i < 2^k := by
  intro i hi
  obtain ⟨hl,hm⟩ := mem_filter.mp hi
  have wp := width_pos (show 0 < k by omega)
  exact lt_of_lt_of_le (join_lt (Nat.mod_lt _ wp) (join_lt (Nat.mod_lt _ wp)
    (Nat.lt_succ_iff.mpr (tr.mid_operands (by omega) (mem_range.mp hl) hm).1))) (address_space hk)

variable {tr} {tr' : Trace B}

theorem tax_inj (_hk : 0 < k) (hi : i < B) (hf : tr.Addresses f) (hg : tr'.Addresses g)
    (hs : ¬ tr.Slow k i) (hs' : ¬ tr'.Slow k i)
    (hm : tr.Mid k i ↔ tr'.Mid k i)
    (ht : tr.tax k f i = tr'.tax k g i)
    (he : tr.Mid k i → (i-f i)%width k = (i-g i)%width k) : f i = g i := by
  have le : f i ≤ i := by
    rcases hf with rfl|rfl
    · exact (tr.gate i hi).left
    exact (tr.gate i hi).right
  have le' : g i ≤ i := by
    rcases hg with rfl|rfl
    · exact (tr'.gate i hi).left
    exact (tr'.gate i hi).right
  unfold tax at ht
  by_cases h : tr.Mid k i
  · have h' := hm.mp h
    rw [ite_eq_left h,ite_eq_left h',ite_eq_right h.2,ite_eq_right h'.2,add_zero,add_zero] at ht
    have e := Nat.div_add_mod (i-f i) (width k)
    rw [ht,he h,Nat.div_add_mod] at e
    omega
  have l : tr.Large i := of_not_not fun n => h ⟨hs,n⟩
  have l' : tr'.Large i := of_not_not fun n => h (hm.mpr ⟨hs',n⟩)
  rw [ite_eq_right h,ite_eq_right (mt hm.mpr h),ite_eq_left l,ite_eq_left l'] at ht
  omega

theorem ordinary_inj (hk : 64 ≤ k) (hi : i < B)
    (hs : ¬ tr.Slow k i) (hs' : ¬ tr'.Slow k i)
    (hm : tr.Mid k i ↔ tr'.Mid k i)
    (hu : tr.tax k tr.u i = tr'.tax k tr'.u i)
    (hv : tr.tax k tr.v i = tr'.tax k tr'.v i)
    (he : tr.Mid k i → tr.offset k i = tr'.offset k i) :
    tr.u i = tr'.u i ∧ tr.v i = tr'.v i ∧ tr.q i = tr'.q i := by
  have wp := width_pos (show 0 < k by omega)
  have aux (h : tr.Mid k i) :
      (i-tr.u i)%width k = (i-tr'.u i)%width k ∧
      (i-tr.v i)%width k = (i-tr'.v i)%width k ∧ tr.q i = tr'.q i := by
    obtain ⟨hu,hh⟩ := split_code (Nat.mod_lt _ wp) (Nat.mod_lt _ wp) (he h)
    exact ⟨hu,split_code (Nat.mod_lt _ wp) (Nat.mod_lt _ wp) hh⟩
  refine ⟨tax_inj (by omega) hi (.inl rfl) (.inl rfl) hs hs' hm hu (fun h => (aux h).1),
    tax_inj (by omega) hi (.inr rfl) (.inr rfl) hs hs' hm hv (fun h => (aux h).2.1),?_⟩
  by_cases h : tr.Mid k i
  · exact (aux h).2.2
  have l : tr.Large i := of_not_not fun n => h ⟨hs,n⟩
  have l' : tr'.Large i := of_not_not fun n => h (hm.mpr ⟨hs',n⟩)
  exact (tr.big_operands hi l).1.trans (tr'.big_operands hi l').1.symm

end Trace
end ChainLengths
