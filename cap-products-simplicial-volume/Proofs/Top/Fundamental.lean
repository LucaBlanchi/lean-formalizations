module

public import Proofs.Top.Space
public import Proofs.JoinVolume
public import Proofs.Universal

/-! The unique nonzero top class, including the zero-dimensional case. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

abbrev H (X : Type) [TopologicalSpace X] (m : ℕ) :=
  homology F (⊥ : (ss X).Subcomplex) m

lemma cycle_rep (α : H X m) : Cycle (representative ⊥ α) := by
  have t := (mem_cycles _ _).mpr (represents ⊥ α).1
  cases m with
  | zero => trivial
  | succ m =>
    rw [cycles,Absolute.sub_bot,Submodule.mem_comap,Submodule.mem_bot] at t
    exact t

lemma fill_zero {c : Sc X m} (h : Fills Set.univ c) :
    (relations F (⊥ : (ss X).Subcomplex) m).mkQ c = 0 := by
  obtain ⟨a,_,rfl⟩ := h
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,relations,Absolute.sub_bot,bot_sup_eq]
  rw [←Finsupp.range_linearCombination]
  exact ⟨a,rfl⟩

lemma high_vanish (h : High (Set.univ : Set X) m) (α : H X m) : α = 0 := by
  apply Subtype.ext
  exact (represents ⊥ α).2.symm.trans (fill_zero (h _ (inside_univ _) (cycle_rep α)))

lemma thin_unique (h : Thin (Set.univ : Set X) m) (α β : H X m)
    (a : α ≠ 0) (b : β ≠ 0) : α = β := by
  rcases h _ _ (inside_univ _) (inside_univ _) (cycle_rep α) (cycle_rep β) with t|t|t
  · exact (a (Subtype.ext ((represents ⊥ α).2.symm.trans (fill_zero t)))).elim
  · exact (b (Subtype.ext ((represents ⊥ β).2.symm.trans (fill_zero t)))).elim
  have e := fill_zero t
  rw [map_add,(represents ⊥ α).2,(represents ⊥ β).2,flip] at e
  exact Subtype.ext e

lemma base_volume : Join.alpha 0 ≠ 0 ∧ volume ⊥ (Join.alpha 0) = 2^0 := by
  have t : Join.alpha 0 ≠ 0 := by
    intro e
    have q := congrArg (fun z : H (Space 0) 0 => augQ F (singular 0) z.val) e
    change Projective.aug F (singular 0) (Join.chain 0) = augQ F (singular 0) 0 at q
    simp [Join.chain,Projective.aug,Join.Letter] at q
  refine ⟨t,le_antisymm ?_ (volume_pos _ _ t)⟩
  refine le_trans ?_ (Join.support_bound 0)
  unfold volume
  refine le_trans (Nat.sInf_le ?_) (show (relativeSupport ⊥ (Join.chain 0)).card ≤
    (Join.chain 0).support.card from card_filter_le _ _)
  exact ⟨Join.chain 0,Join.cycle 0,rfl,rfl⟩

theorem fundamental (n : ℕ) :
    ∃ α : H (Space n) (2*n), α ≠ 0 ∧ volume ⊥ α = 2^n ∧
      ∀ β : H (Space n) (2*n), β ≠ 0 → β = α := by
  have e : Join.alpha n ≠ 0 ∧ volume ⊥ (Join.alpha n) = 2^n := by
    cases n with
    | zero => exact base_volume
    | succ n => exact Join.exact_volume _ (Nat.succ_pos _)
  exact ⟨_,e.1,e.2,fun β t => thin_unique (Affine.space_bound n).thin β _ t e.1⟩

theorem vanish (n m : ℕ) (h : 2*n < m) (α : H (Space n) m) : α = 0 :=
  high_vanish ((Affine.space_bound n).high m h) _

end CapVolume.Top
