module

public import Mathlib.SetTheory.Ordinal.Exponential
public import Proofs.Initial
public import Proofs.Admissible
import Mathlib.Tactic.Linarith

/-! Further order and derivative consequences. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology Ordinal

theorem iterated_result (s : Bool) (k : ℕ) :
    derivedSet^[k] (closure (defects s)) = (fun x : ℝ => x+k) '' closure (defects s) := by
  rw [closure_all]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    ext x
    have e : x ∈ derivedSet ((fun x : ℝ => x+k) '' padded s) ↔
        x-k ∈ derivedSet (padded s) := by
      rw [mem_derivedSet,accPt_principal_iff_clusterPt,← mem_closure_iff_clusterPt,
        mem_closure_iff_seq_limit,mem_derivedSet,accPt_principal_iff_clusterPt,
        ← mem_closure_iff_clusterPt,mem_closure_iff_seq_limit]
      constructor
      · rintro ⟨f,hf,ht⟩
        refine ⟨fun i => f i-k,fun i => ?_,by simpa using ht.sub_const (k:ℝ)⟩
        have hn : f i ≠ x := (hf i).2
        obtain ⟨y,hy,he⟩ := (hf i).1
        exact ⟨by dsimp at he ⊢; rw [← he,add_sub_cancel_right]; exact hy,
          fun h => hn (sub_left_inj.mp h)⟩
      · rintro ⟨f,hf,ht⟩
        refine ⟨fun i => f i+k,fun i => ⟨⟨_,(hf i).1,rfl⟩,?_⟩,by simpa using ht.add_const (k:ℝ)⟩
        exact fun h => (hf i).2 (eq_sub_of_add_eq h)
    rw [e,deletion_result,Nat.cast_succ]
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy,by linarith⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,by ring⟩

theorem set_order (s : Bool) (X : Set ℝ)
    (lo : stableDefects s ⊆ X) (hi : X ⊆ padded s) :
    Nonempty (X ≃o (omega0.{0}^omega0.{0}).ToType) := by
  let w : WellFoundedLT X := (padded_wf s).mono hi
  have he : (typeLT X) = typeLT (omega0.{0}^omega0.{0}).ToType := by
    rw [type_toType,← iSup_pow_natCast omega0_pos]
    have bdd : BddAbove (range (fun k : ℕ => omega0.{0}^k)) := by
      exact bddAbove_of_small
    apply le_antisymm
    · by_contra! h
      obtain ⟨e⟩ := type_lt_iff.mp (show (typeLT ((⨆ k : ℕ, omega0.{0}^k) : Ordinal).ToType) <
        typeLT X by rw [type_toType]; exact h)
      obtain ⟨k,hk⟩ := exists_nat_gt e.top.val
      have hh : (typeLT (Block k)) ≤ typeLT ((⨆ k : ℕ, omega0.{0}^k) : Ordinal).ToType := by
        rw [type_toType,type_toType]
        exact le_ciSup bdd k
      obtain ⟨f⟩ := type_le_iff'.mp hh
      have mem (x : X) : x.val ∈ padded false := by
        obtain ⟨n,hn,j,ex⟩ := hi x.property
        rw [ex]
        have hr := (admissible_result s n hn).1
        exact ⟨n,hn,length s n-length false n+j,by
          rw [Nat.cast_add,Nat.cast_sub hr.le,defect,defect]; ring⟩
      have low (x : X) : -1 < x.val := by
        obtain ⟨n,hn,j,ex⟩ := mem x
        rw [ex]
        linarith [defect_lower false hn,Nat.cast_nonneg (α:=ℝ) j]
      obtain ⟨d,hd,_,hu⟩ := block_limit (k:=k) (a:=-1) (b:=e.top.val)
        (fun i => (e (f i)).val)
        (fun _ _ hlt => e.map_rel_iff.mpr (f.map_rel_iff.mpr hlt))
        (fun _ => mem _) (fun _ => low _) (fun i => le_of_lt (e.lt_top _))
      obtain ⟨n,hn,j,rfl⟩ := hd
      linarith [defect_lower false hn,Nat.cast_nonneg (α:=ℝ) j]
    · apply ciSup_le
      intro k
      let S := segment (length s) true k
      have sub : S ⊆ X := by
        rintro _ ⟨_,n,hn,hst,rfl⟩
        exact lo ⟨n,hn,hst rfl,rfl⟩
      let w' : WellFoundedLT S := (padded_wf s).mono (sub.trans hi)
      refine le_trans (type_lower (s:=true) (k:=k) (admissible_result s)) ?_
      exact type_le_iff'.mpr ⟨RelEmbedding.ofMonotone
        (fun x : S => (⟨x.val,sub x.property⟩ : X)) (fun _ _ h => h)⟩
  exact (type_eq.mp he).map OrderIso.ofRelIsoLT

end AdditionDefects
