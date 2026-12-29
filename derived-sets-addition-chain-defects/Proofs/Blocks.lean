module

public import Proofs.Family
import Mathlib.Tactic.Linarith

/-! A block of ω^k padded defects in (a,b] forces a k-fold translate in that interval.
Odd blocks are separated using the first point of the intervening even block. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology Ordinal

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
    (hf : StrictMono f) (hm : ∀ i, f i ∈ padded false)
    (ha : ∀ i, a < f i) (hb : ∀ i, f i ≤ b) :
    ∃ d ∈ padded false, a < d+k ∧ d+k ≤ b := by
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
    have step (m : ℕ) : ∃ d ∈ padded false,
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
    have hlim : (⨆ i, d i) ∈ derivedSet (padded false) := by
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

theorem type_upper {k : ℕ} {s : Bool} {L : ℕ → ℕ} (h : Admissible L)
    [WellFoundedLT (segment L s k)] :
    (typeLT (segment L s k)) ≤ omega0 ^ k := by
  by_contra! hgt
  rw [← type_toType (omega0 ^ k), type_lt_iff] at hgt
  obtain ⟨e⟩ := hgt
  have ht := e.top.property.1
  cases k with
  | zero =>
    obtain ⟨i⟩ := block_nonempty 0
    have hc : (e i).val < e.top.val := e.lt_top i
    have hf := (e i).property.1.1
    have := ht.2
    rw [Nat.cast_zero] at this
    linarith
  | succ k =>
    have lt := lt_of_le_of_ne ht.2 (fun he => h.not_integer (s:=s)
      (Nat.succ_pos k) (he ▸ e.top.property))
    obtain ⟨d,hd,_,hu⟩ := block_limit (k:=k+1) (a:=-1) (b:=e.top.val)
      (fun i => (e i).val) (fun _ _ h => e.map_rel_iff.mpr h)
      (fun i => h.subset _ _ (e i).property) (fun i =>
        lt_of_lt_of_le neg_one_lt_zero (e i).property.1.1) (fun i => le_of_lt (e.lt_top i))
    obtain ⟨n,hn,j,rfl⟩ := hd
    linarith [defect_lower false hn,Nat.cast_nonneg (α:=ℝ) j]

end AdditionDefects
