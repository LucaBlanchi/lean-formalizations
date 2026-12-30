module

public import Proofs.Top.Below
public import Proofs.Top.Fundamental

/-! Removing one chart at a time gives vanishing in odd degrees and at most one independent class in every even degree. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

namespace Affine

variable {a : Idx n} {L : Finset (Idx n)}

def axes (L : Finset (Idx n)) := L ×ˢ (univ : Finset Bool)

lemma axes_card (L : Finset (Idx n)) : (axes L).card = 2*L.card := by simp [axes,mul_comm]

lemma axes_ne (p : a ∉ L) : ∀ i ∈ axes L, i.1 ≠ a := by
  rintro ⟨j,s⟩ h e
  have t : j ∈ L := (mem_product.mp h).1
  exact p (e ▸ t)

lemma active_eq (_p : a ∉ L) : pieces {a} L = active a (axes L) := by
  ext x
  simp only [pieces,Set.mem_iUnion,common,Set.mem_ofPred_eq,forall_mem_insert,mem_singleton,forall_eq]
  constructor
  · rintro ⟨j,h,u,t⟩
    have ne := (read_ne t j).mpr u
    refine ⟨t,?_⟩
    by_cases q : (read a x j).re = 0
    · exact ⟨(j,true),mem_product.mpr ⟨h,mem_univ _⟩,fun e => ne (Complex.ext q e)⟩
    exact ⟨(j,false),mem_product.mpr ⟨h,mem_univ _⟩,q⟩
  rintro ⟨t,⟨j,s⟩,h,q⟩
  refine ⟨j,(mem_product.mp h).1,(read_ne t j).mp ?_,t⟩
  intro r
  cases s <;> simp [scalar,r] at q

lemma connected_of_thin (h : Thin U 0) (p : U.Nonempty) : Acyclic U 0 := by
  intro c hc e
  change aug c = 0 at e
  obtain ⟨x,hx⟩ := p
  let y : Sing X 0 := run.symm (ContinuousMap.const _ x)
  have f : Within U y := fun _ => hx
  have q (z : Sc X 0) (g : Fills U z) : aug z = 0 := by
    obtain ⟨d,_,rfl⟩ := g
    exact aug_bd d
  rcases h c (cell y) hc (carries_cell f) (by trivial) (by trivial) with r|r|r
  · exact r
  · exact (one_ne_zero ((aug_cell _).symm.trans (q _ r))).elim
  have t := q _ r
  rw [map_add,e,zero_add,aug_cell] at t
  exact (one_ne_zero t).elim

lemma remove_chart (p : a ∉ L) (_u : L.Nonempty) (h : m < 2*L.card) :
    Reduces (pieces ∅ (insert a L)) (pieces ∅ L) m := by
  rw [pieces_insert]
  have g := open_cover (common_open (insert a ∅)) (pieces_open ∅ L)
  have b : TopBound (common (insert a ∅)) 0 := common_top a ∅ (notMem_empty _)
  have e : common (insert a ∅) ∩ pieces ∅ L = active a (axes L) :=
    (pieces_inter ∅ L a).trans (active_eq p)
  cases m with
  | zero =>
    have t : (common (insert a ∅) ∩ pieces ∅ L).Nonempty := by
      rw [e]
      exact active_nonempty a (axes_ne p) (card_pos.mp (by rw [axes_card];omega))
    exact reduce_zero g (connected_of_thin b.thin (t.mono Set.inter_subset_left)) t
  | succ m =>
    apply reduce_step g (b.high _ (Nat.succ_pos _))
    rw [e]
    exact active_below (axes_ne p) (by rw [axes_card];omega)

lemma pieces_parity (u : L.Nonempty) (m : ℕ) :
    Thin (pieces ∅ L) m ∧ (m % 2 = 1 → High (pieces ∅ L) m) := by
  induction L using Finset.induction_on with
  | empty => simp at u
  | @insert a L p ih =>
    have t := pieces_top ∅ (insert a L) (by simp) u
    rw [card_empty,zero_add,card_insert_of_notMem p,Nat.add_sub_cancel] at t
    rcases lt_trichotomy m (2*L.card) with h|h|h
    · have l := card_pos.mp (show 0 < L.card by omega)
      have q := remove_chart p l h
      have f : pieces ∅ L ⊆ pieces ∅ (insert a L) := by rw [pieces_insert];exact Set.subset_union_right
      exact ⟨q.thin f (ih l).1,fun e => q.high f ((ih l).2 e)⟩
    · subst m
      exact ⟨t.thin,fun e => by omega⟩
    exact ⟨fun c _ a _ e _ => .inl (t.high _ h c a e),fun _ => t.high _ h⟩

lemma space_parity (n m : ℕ) :
    Thin (Set.univ : Set (Space n)) m ∧ (m%2 = 1 → High (Set.univ : Set (Space n)) m) := by
  have e : pieces ∅ (univ : Finset (Idx n)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨a,h⟩ := chart_cover x
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨mem_univ _,by simpa [common]⟩⟩
  rw [←e]
  exact pieces_parity univ_nonempty _

end Affine

end CapVolume.Top
