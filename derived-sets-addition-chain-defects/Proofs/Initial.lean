module

public import Proofs.Blocks
public import Proofs.Binary
import Mathlib.Tactic.Linarith

/-! Lower bound without an external order-type theorem. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology Ordinal

variable {n k : ℕ} {a : ℝ}

theorem Sharp.sequence (h : Sharp n) (ha : a < defect false n+1) :
    ∃ t : ℕ → ℕ, StrictMono (fun i => defect false (t i)) ∧
      ∀ i, Sharp (t i) ∧ a < defect false (t i) ∧ defect false (t i) < defect false n+1 := by
  let S := {m : ℕ // Sharp m ∧ a < defect false m ∧ defect false m < defect false n+1}
  obtain ⟨m,hm⟩ := h.grow ha
  have step (x : S) : ∃ y : S, defect false x < defect false y := by
    obtain ⟨y,hy,hxy,hy'⟩ := h.grow x.property.2.2
    exact ⟨⟨y,hy,x.property.2.1.trans hxy,hy'⟩,hxy⟩
  choose nextItem he using step
  let t (i : ℕ) : S := Nat.rec (motive:=fun _ => S) ⟨m,hm⟩ (fun _ x => nextItem x) i
  exact ⟨fun i => t i,strictMono_nat_of_lt_succ fun i => he (t i),fun i => (t i).property⟩

theorem block_zero : Subsingleton (Block 0) := by
  have ho : (typeLT (Block 0)) = typeLT Unit := by
    rw [type_toType,pow_zero,type_eq_one_of_unique]
  obtain ⟨e⟩ := type_eq.mp ho
  exact ⟨fun _ _ => e.injective (Subsingleton.elim _ _)⟩

theorem lower_blocks (h : Sharp n) (ha : a < defect false n+k) :
    ∃ f : Block k → ℝ, StrictMono f ∧
      ∀ i, a < f i ∧ f i ≤ defect false n+k ∧ ∃ m, Sharp m ∧ f i = defect false m := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.cast_zero,add_zero] at ha
    refine ⟨fun _ => defect false n,?_,fun _ => ⟨ha,by simp,n,h,rfl⟩⟩
    exact fun i j hij => (hij.ne (block_zero.elim i j)).elim
  | succ k ih =>
    rw [Nat.cast_succ] at ha
    obtain ⟨t,ht,ht'⟩ := h.sequence (show a-k < defect false n+1 by linarith)
    choose f hf hbounds using fun i : ℕ =>
      ih (ht' (2*i+1)).1 (show defect false (t (2*i)) + k < defect false (t (2*i+1)) + k
        from add_lt_add_left (ht (Nat.lt_succ_self _)) _)
    let g (x : ℕ ×ₗ Block k) := f (ofLex x).1 (ofLex x).2
    have hg : StrictMono g := by
      intro x y he
      unfold g
      rcases Prod.Lex.lt_iff.mp he with hlt | ⟨heq,hlt⟩
      · exact (hbounds _ _).2.1.trans_lt ((add_lt_add_left
          (ht (show 2*(ofLex x).1+1 < 2*(ofLex y).1 by omega)) _).trans (hbounds _ _).1)
      · rw [heq]
        exact hf _ hlt
    obtain ⟨e⟩ := split_block k
    refine ⟨g ∘ e.symm,hg.comp (fun _ _ hlt => e.symm.map_rel_iff.mpr hlt),?_⟩
    intro x
    let i := (ofLex (e.symm x)).1
    let j := (ofLex (e.symm x)).2
    have hlo := (ht' (2*i)).2.1
    have hhi := (ht' (2*i+1)).2.2
    obtain ⟨l,u,m⟩ := hbounds i j
    change a < f i j ∧ f i j ≤ defect false n + (k.succ:ℝ) ∧ _
    rw [Nat.cast_succ]
    exact ⟨by linarith,by linarith,m⟩

theorem type_lower {s : Bool} {L : ℕ → ℕ} (h : Admissible L)
    [WellFoundedLT (segment L s k)] :
    omega0 ^ k ≤ typeLT (segment L s k) := by
  have h0 : defect false 1 = 0 := by
    rw [defect, ← (sharp_one.shared h).1,h.one]
    simp
  obtain ⟨f,hf,hm⟩ := lower_blocks sharp_one
    (show -1 < defect false 1+k by rw [h0]; linarith [Nat.cast_nonneg (α:=ℝ) k])
  have mem (i : Block k) : f i ∈ segment L s k := by
    obtain ⟨_,hi,n,hn,e⟩ := hm i
    rw [h0,zero_add] at hi
    obtain ⟨hl,hs⟩ := hn.shared h
    exact ⟨⟨by rw [e]; exact defect_lower false hn.1,hi⟩,n,hn.1,fun _ => hs,by rw [e,hl]; rfl⟩
  rw [← type_toType (omega0 ^ k), type_le_iff']
  exact ⟨RelEmbedding.ofMonotone (fun i => ⟨f i,mem i⟩) (fun _ _ hlt => hf hlt)⟩

theorem initial_result (L : ℕ → ℕ) (h : Admissible L) (s : Bool) (k : ℕ) :
    Nonempty (segment L s k ≃o (omega0.{0}^k).ToType) := by
  let : WellFoundedLT (segment L s k) := (padded_wf false).mono (h.subset s k)
  have he : (typeLT (segment L s k)) = typeLT (omega0.{0}^k).ToType := by
    rw [type_toType]
    exact le_antisymm (type_upper h) (type_lower h)
  exact (type_eq.mp he).map OrderIso.ofRelIsoLT

end AdditionDefects
