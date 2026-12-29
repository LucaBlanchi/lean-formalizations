module

public import Proofs.Blocks
import Mathlib.Tactic.Linarith

/-! Initial segments and global order type by lexicographic block embeddings. -/
@[expose] public section
namespace AMC
open Filter Set Topology Ordinal

variable {n k : ℕ} {a : ℝ} {X : Set ℝ}

def Witness (n : ℕ) : Prop := 1 < n ∧ Stable n

theorem witness_two : Witness 2 ∧ defect 2 = 0 := by
  have hr : Reaches 2 1 := (show Reaches 1 0 from ⟨fun _ => 1,⟨rfl,by simp⟩,rfl⟩).next
  have hn : ((1:ℕ):ℝ) - 1 - Real.logb 2 (lg 2) - 1 ∉ padded := by
    rintro ⟨m,hm,k,e⟩
    rw [Nat.cast_one,lg_two,Real.logb_one] at e
    linarith [defect_lower hm,Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨e,hs⟩ := exact_of_no_predecessor (by decide) hr hn
  refine ⟨⟨by decide,hs⟩,?_⟩
  change (length 2:ℝ) - 1 - Real.logb 2 (lg 2) = 0
  simp [e]

theorem grow (h : Witness n) (ha : a < defect n + 1) :
    ∃ m, Witness m ∧ a < defect m ∧ defect m < defect n + 1 := by
  obtain ⟨k,⟨hs,he⟩,hl⟩ := ((extension_result h.2 h.1).and
    ((approach_limit h.1 (length n)).eventually (lt_mem_nhds ha))).exists
  refine ⟨_,⟨by have := big_square h.1 k; omega,hs⟩,?_⟩
  have e : defect (n^(2^k)+1) = approach n (length n) k := by rw [defect,he]; rfl
  rw [e]
  exact ⟨hl,approach_lt h.1 _ _⟩

theorem witness_sequence (h : Witness n) (ha : a < defect n+1) :
    ∃ t : ℕ → ℕ, StrictMono (fun i => defect (t i)) ∧
      ∀ i, Witness (t i) ∧ a < defect (t i) ∧ defect (t i) < defect n+1 := by
  let S := {m : ℕ // Witness m ∧ a < defect m ∧ defect m < defect n+1}
  obtain ⟨m,hm⟩ := grow h ha
  have step (x : S) : ∃ y : S, defect x < defect y := by
    obtain ⟨y,hy,hxy,hy'⟩ := grow h x.property.2.2
    exact ⟨⟨y,hy,x.property.2.1.trans hxy,hy'⟩,hxy⟩
  choose nextItem he using step
  let t (i : ℕ) : S := Nat.rec (motive:=fun _ => S) ⟨m,hm⟩ (fun _ x => nextItem x) i
  exact ⟨fun i => t i,strictMono_nat_of_lt_succ fun i => he (t i),fun i => (t i).property⟩

theorem block_zero : Subsingleton (Block 0) := by
  have ho : (typeLT (Block 0)) = typeLT Unit := by
    rw [type_toType,pow_zero,type_eq_one_of_unique]
  obtain ⟨e⟩ := type_eq.mp ho
  exact ⟨fun _ _ => e.injective (Subsingleton.elim _ _)⟩

theorem lower_blocks (h : Witness n) (ha : a < defect n+k) :
    ∃ f : Block k → ℝ, StrictMono f ∧
      ∀ i, a < f i ∧ f i ≤ defect n+k ∧ (0 < k → f i < defect n+k) ∧ ∃ m, Witness m ∧ f i = defect m := by
  induction k generalizing n a with
  | zero =>
    rw [Nat.cast_zero,add_zero] at ha
    refine ⟨fun _ => defect n,?_,fun _ => ⟨ha,by simp,by simp,n,h,rfl⟩⟩
    exact fun i j hij => (hij.ne (block_zero.elim i j)).elim
  | succ k ih =>
    rw [Nat.cast_succ] at ha
    obtain ⟨t,ht,ht'⟩ := witness_sequence h (show a-k < defect n+1 by linarith)
    choose f hf hbounds using fun i : ℕ =>
      ih (ht' (2*i+1)).1 (show defect (t (2*i)) + k < defect (t (2*i+1)) + k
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
    obtain ⟨l,u,_,m⟩ := hbounds i j
    change a < f i j ∧ f i j ≤ defect n + (k.succ:ℝ) ∧ _
    rw [Nat.cast_succ]
    exact ⟨by linarith,by linarith,fun _ => by change f i j < defect n + (↑k + 1); linarith,m⟩

theorem type_lower (lo : stableDefects ⊆ X) (hk : 0 < k)
    [WellFoundedLT (X ∩ Iio (k:ℝ) : Set ℝ)] :
    omega0 ^ k ≤ typeLT (X ∩ Iio (k:ℝ) : Set ℝ) := by
  obtain ⟨h,h0⟩ := witness_two
  obtain ⟨f,hf,hm⟩ := lower_blocks h
    (show -1 < defect 2+k by rw [h0]; linarith [Nat.cast_nonneg (α:=ℝ) k])
  have mem (i : Block k) : f i ∈ X ∩ Iio (k:ℝ) := by
    obtain ⟨_,_,hi,n,hn,e⟩ := hm i
    rw [h0,zero_add] at hi
    exact ⟨lo ⟨n,hn.1,hn.2,e⟩,hi hk⟩
  rw [← type_toType (omega0 ^ k), type_le_iff']
  exact ⟨RelEmbedding.ofMonotone (fun i => ⟨f i,mem i⟩) (fun _ _ hlt => hf hlt)⟩

theorem type_upper (hi : X ⊆ padded)
    [WellFoundedLT (X ∩ Iio (k:ℝ) : Set ℝ)] :
    (typeLT (X ∩ Iio (k:ℝ) : Set ℝ)) ≤ omega0 ^ k := by
  by_contra! hgt
  rw [← type_toType (omega0 ^ k), type_lt_iff] at hgt
  obtain ⟨e⟩ := hgt
  have ht : e.top.val < k := e.top.property.2
  have low (x : (X ∩ Iio (k:ℝ) : Set ℝ)) : -1 < x.val := by
    obtain ⟨n,hn,j,ex⟩ := hi x.property.1
    rw [ex]
    linarith [defect_lower hn,Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨d,hd,_,hu⟩ := block_limit (k:=k) (a:=-1) (b:=e.top.val)
    (fun i => (e i).val) (fun _ _ h => e.map_rel_iff.mpr h)
    (fun i => hi (e i).property.1) (fun _ => low _) (fun i => le_of_lt (e.lt_top _))
  obtain ⟨n,hn,j,rfl⟩ := hd
  linarith [defect_lower hn,Nat.cast_nonneg (α:=ℝ) j]

theorem initial_result (lo : stableDefects ⊆ X) (hi : X ⊆ padded) (hk : 0 < k) :
    Nonempty ((X ∩ Iio (k:ℝ) : Set ℝ) ≃o (omega0.{0}^k).ToType) := by
  let w : WellFoundedLT (X ∩ Iio (k:ℝ) : Set ℝ) :=
    padded_wf.mono (inter_subset_left.trans hi)
  have he : (typeLT (X ∩ Iio (k:ℝ) : Set ℝ)) = typeLT (omega0.{0}^k).ToType := by
    rw [type_toType]
    exact le_antisymm (type_upper hi) (type_lower lo hk)
  exact (type_eq.mp he).map OrderIso.ofRelIsoLT

theorem set_order (X : Set ℝ)
    (lo : stableDefects ⊆ X) (hi : X ⊆ padded) :
    Nonempty (X ≃o (omega0.{0}^omega0.{0}).ToType) := by
  let w : WellFoundedLT X := padded_wf.mono hi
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
      have mem (x : X) : x.val ∈ padded := hi x.property
      have low (x : X) : -1 < x.val := by
        obtain ⟨n,hn,j,ex⟩ := mem x
        rw [ex]
        linarith [defect_lower hn,Nat.cast_nonneg (α:=ℝ) j]
      obtain ⟨d,hd,_,hu⟩ := block_limit (k:=k) (a:=-1) (b:=e.top.val)
        (fun i => (e (f i)).val)
        (fun _ _ hlt => e.map_rel_iff.mpr (f.map_rel_iff.mpr hlt))
        (fun _ => mem _) (fun _ => low _) (fun i => le_of_lt (e.lt_top _))
      obtain ⟨n,hn,j,rfl⟩ := hd
      linarith [defect_lower hn,Nat.cast_nonneg (α:=ℝ) j]
    · apply ciSup_le
      intro k
      let S := X ∩ Iio ((k+1:ℕ):ℝ)
      have sub : S ⊆ X := inter_subset_left
      let w' : WellFoundedLT S := padded_wf.mono (sub.trans hi)
      have aux : omega0.{0}^k ≤ omega0.{0}^(k+1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right' (by simpa using (natCast_lt_omega0 1).le)
      refine le_trans (aux.trans (type_lower lo (Nat.succ_pos k))) ?_
      exact type_le_iff'.mpr ⟨RelEmbedding.ofMonotone
        (fun x : S => (⟨x.val,x.property.1⟩ : X)) (fun _ _ h => h)⟩
  exact (type_eq.mp he).map OrderIso.ofRelIsoLT

end AMC
