module
public import Proofs.Pencil.Phase
@[expose] public section
noncomputable section
namespace WordTests
open Classical

/-- A single relabelling of both outputs, for all words and all arities. -/
def SamePairs {G H : Type} [Group G] [Group H] [Finite G] [Finite H] (e : G ≃ H) :=
  ∀ (s : ℕ) (u v : FreeGroup (Fin s)) (a d : G),
    avg (fun x : Fin s → G =>
      if FreeGroup.lift x u = a ∧ FreeGroup.lift x v = d then 1 else 0) =
    avg (fun x : Fin s → H =>
      if FreeGroup.lift x u = e a ∧ FreeGroup.lift x v = e d then 1 else 0)

namespace Pencil
open Classical Module
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {b c : Net K V W} {s : ℕ} [Finite K] [Finite V] [Finite W] [Finite (Dual K W)]
  [FiniteDimensional K V] {f : V ≃ V}

omit [Finite W] in
theorem matched_signal (h : Aligned b c) (hf : Matches b c f)
    (w w' : FreeGroup (Fin s)) (a d : Box b) (l m : W) :
    signal w w' a d l m = signal w w' (reindex b c f 0 a) (reindex b c f 0 d) l m := by
  by_cases hn : Silent K a.x d.x l m
  · obtain ⟨T,ht,hu,ha,hd⟩ := match_silent h hf hn
    apply avg_equiv (Equiv.piCongrRight fun _ => reindex b c T.toEquiv 0)
    intro x
    have hw := word_eval T 0 l ht x w
    have hv := word_eval T 0 m hu x w'
    let y := reindex b c T.toEquiv 0 ∘ x
    change _ = phase (FreeGroup.lift y w) (FreeGroup.lift y w')
      (reindex b c f 0 a) (reindex b c f 0 d) l m 0
    unfold y phase
    simp only [hw.1,hv.1,LinearMap.sub_apply,hw.2,hv.2,reindex_x,reindex_z,← ha,← hd,
      EmbeddingLike.apply_eq_iff_eq,LinearMap.zero_apply,add_zero]
  obtain ⟨T,ha,hd⟩ := two_points hf.1 a.x d.x
  rw [signal_zero w w' a d l m hn,signal_zero]
  intro e
  apply hn
  simpa [← ha,← hd] using e.map T.symm

omit [FiniteDimensional K V] in
theorem recover (w w' : FreeGroup (Fin s)) (a d : Box b) :
    avg (fun u : W × W => signal w w' a d u.1 u.2) =
    avg (fun x : Fin s → Box b => hit (FreeGroup.lift x w) (FreeGroup.lift x w') a d)
      * ((Nat.card K : ℝ) - 1) := by
  unfold signal
  rw [avg_comm,← avg_mul]
  exact avg_congr fun _ => inversion ..

theorem match_pairs (h : Aligned b c) (hf : Matches b c f) :
    SamePairs (reindex b c f 0) := by
  intro s w w' a d
  have hn : (Nat.card K : ℝ) - 1 ≠ 0 := by
    have hp : 1 < Nat.card K := by
      let := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hp))
  have hh := avg_congr (fun u : W × W => matched_signal h hf w w' a d u.1 u.2)
  rw [recover,recover] at hh
  exact mul_right_cancel₀ hn hh

end Pencil
end WordTests
