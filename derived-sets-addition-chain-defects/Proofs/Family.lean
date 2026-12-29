module

public import Proofs.Closure
public import Proofs.SegmentDefs
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Well-ordering from one-sided deletion, and exclusion of positive integral defects. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

variable {s : Bool} {n k : ℕ} {x : ℝ} {L : ℕ → ℕ}

theorem padded_wf (s : Bool) : (padded s).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f ha hf
  have hb : BddBelow (range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn,k,e⟩ := hf i
    rw [e]
    exact add_nonneg (defect_lower s hn) (Nat.cast_nonneg _)
  have lt (i : ℕ) : (⨅ j, f j) < f i :=
    (ciInf_le hb (i+1)).trans_lt (ha (Nat.lt_succ_self _))
  obtain ⟨_,i,hi⟩ := deletion_seq (fun i => ⟨hf i,(lt i).ne'⟩)
    (tendsto_atTop_ciInf ha.antitone hb)
  exact (lt i).not_ge hi

theorem Admissible.subset (h : Admissible L) (s : Bool) (k : ℕ) :
    segment L s k ⊆ padded false := by
  rintro _ ⟨_,n,hn,_,rfl⟩
  exact mem_padded (h n hn).1 le_rfl

theorem Admissible.one (h : Admissible L) : L 1 = 0 := by
  have := (h 1 one_pos).2.2
  simpa [Nat.digits_of_lt 2 1 one_ne_zero (by decide)] using this

theorem Admissible.iter (h : Admissible L) (hn : 0 < n) (k : ℕ) :
    L (2^k*n) ≤ L n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (h _ (by positivity : 0 < 2^k*n)).2.1.trans (by omega)

theorem Admissible.not_integer (h : Admissible L) (hk : 0 < k) :
    (k:ℝ) ∉ segment L s k := by
  rintro ⟨_,n,hn,_,e⟩
  have h0 := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have hle : k ≤ L n := by exact_mod_cast (show (k:ℝ) ≤ L n by linarith)
  have en : n = 2^(L n - k) * 1 := by
    have hc : (n:ℝ) = ((2^(L n-k)*1:ℕ):ℝ) := by
      apply Real.logb_injOn_pos (by norm_num : (1:ℝ) < 2)
      · rw [mem_Ioi]; positivity
      · rw [mem_Ioi]; positivity
      rw [log_doubles one_pos, Nat.cast_sub hle,Nat.cast_one,Real.logb_one]
      linarith
    exact_mod_cast hc
  have hi := h.iter one_pos (L n-k)
  rw [← en,h.one] at hi
  omega

end AdditionDefects
