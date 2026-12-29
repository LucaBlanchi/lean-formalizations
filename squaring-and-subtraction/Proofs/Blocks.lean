module

public import Proofs.Closure
public import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-! A block of ω^k padded defects in (a,b] forces a k-fold translate in that interval.
Odd blocks are separated using the first point of the intervening even block. -/
@[expose] public section
namespace AMC
open Filter Set Topology Ordinal

theorem padded_wf : (padded).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f ha hf
  have hb : BddBelow (range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn,k,e⟩ := hf i
    rw [e]
    exact add_nonneg (defect_lower hn) (Nat.cast_nonneg _)
  have lt (i : ℕ) : (⨅ j, f j) < f i :=
    (ciInf_le hb (i+1)).trans_lt (ha (Nat.lt_succ_self _))
  obtain ⟨_,i,hi⟩ := deletion_seq (fun i => ⟨hf i,(lt i).ne'⟩)
    (tendsto_atTop_ciInf ha.antitone hb)
  exact (lt i).not_ge hi

abbrev Block (k : ℕ) := (omega0.{0}^k).ToType

theorem block_nonempty (k : ℕ) : Nonempty (Block k) := by
  rw [← not_isEmpty_iff, ← type_eq_zero_iff_isEmpty (r := (· < ·)), type_toType]
  exact pow_ne_zero k omega0_ne_zero

theorem split_block (k : ℕ) : Nonempty ((· < · : ℕ ×ₗ Block k → ℕ ×ₗ Block k → Prop) ≃r
    (· < · : Block (k+1) → Block (k+1) → Prop)) := by
  rw [← type_eq,type_toType]
  change (typeLT (Block k)) * (typeLT ℕ) = _
  rw [type_toType, type_nat_lt, pow_succ]

theorem block_limit {k : ℕ} {a b : ℝ} (f : Block k → ℝ)
    (hf : StrictMono f) (hm : ∀ i, f i ∈ padded)
    (ha : ∀ i, a < f i) (hb : ∀ i, f i ≤ b) :
    ∃ d ∈ padded, a < d+k ∧ d+k ≤ b := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨i⟩ := block_nonempty 0
    exact ⟨_,hm i,by simpa using ha i,by simpa using hb i⟩
  | succ k ih =>
    obtain ⟨e⟩ := split_block k
    obtain ⟨i⟩ := block_nonempty k
    let g (m : ℕ) (j : Block k) := f (e (toLex (m,j)))
    have across {m l : ℕ} (h : m < l) (u v : Block k) : g m u < g l v :=
      hf (e.map_rel_iff.mpr (Prod.Lex.left u v h))
    have step (m : ℕ) : ∃ d ∈ padded,
        g (2*m) i < d+k ∧ d+k ≤ g (2*(m+1)) i := by
      exact ih (g (2*m+1))
        (fun _ _ h => hf (e.map_rel_iff.mpr (Prod.Lex.right _ h)))
        (fun _ => hm _) (fun _ => across (by omega) _ _)
        (fun _ => (across (by omega) _ _).le)
    choose d hd hlo hhi using step
    have mono : StrictMono d := strictMono_nat_of_lt_succ fun m =>
      lt_of_add_lt_add_right ((hhi m).trans_lt (hlo (m+1)))
    have ub (m : ℕ) : d m ≤ b-k := (by
      have c : g (2*(m+1)) i ≤ b := hb _
      linarith [hhi m])
    have bdd : BddAbove (range d) := ⟨b-k,forall_mem_range.mpr ub⟩
    have hlim : (⨆ i, d i) ∈ derivedSet (padded) := by
      rw [mem_derivedSet,accPt_iff_frequently]
      apply (tendsto_atTop_ciSup mono.monotone bdd).frequently
      exact Frequently.of_forall fun m =>
        ⟨((mono (Nat.lt_succ_self m)).trans_le (le_ciSup bdd (m+1))).ne,hd m⟩
    refine ⟨_,deletion_upper hlim,?_,?_⟩
    · have h : a < g (2*0) i := ha _
      push_cast
      linarith [hlo 0,le_ciSup bdd 0]
    · push_cast
      linarith [ciSup_le ub]

end AMC
