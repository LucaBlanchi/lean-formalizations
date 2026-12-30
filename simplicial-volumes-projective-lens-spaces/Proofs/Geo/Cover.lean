module

public import Proofs.Geo.Mesh
import Mathlib.Analysis.SpecificLimits.Basic

/-! Small chains for a two-set cover whose relative interiors cover. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

open Filter

def Cover (U V : Set X) := ∀ x ∈ U ∪ V, (∃ R : Set X, IsOpen R ∧ x ∈ R ∧
  (∀ y ∈ U ∪ V, y ∈ R → y ∈ U)) ∨ ∃ R : Set X, IsOpen R ∧ x ∈ R ∧
  (∀ y ∈ U ∪ V, y ∈ R → y ∈ V)

lemma open_cover (h : IsOpen U) (t : IsOpen V) : Cover U V := by
  rintro x (a|b)
  · exact .inl ⟨_,h,a,fun _ _ g => g⟩
  exact .inr ⟨_,t,b,fun _ _ g => g⟩

def Small (U V : Set X) (x : Sing X m) := Within U x ∨ Within V x

lemma Cover.radius (p : Cover U V) {x : Sing X (m+1)} (h : Within (U ∪ V) x) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Body (m+1),
      (∀ z, dist (weights z) (weights t) < r → run x z ∈ U) ∨
      (∀ z, dist (weights z) (weights t) < r → run x z ∈ V) := by
  have emb : Topology.IsEmbedding (weights (m:=m)) := StdSimplex.isEmbedding_toFun_comp_weights _ _
  have small (t : Body (m+1)) : ∃ W : Set (Vec (m+1)), IsOpen W ∧ weights t ∈ W ∧
      ((∀ z, weights z ∈ W → run x z ∈ U) ∨ (∀ z, weights z ∈ W → run x z ∈ V)) := by
    rcases p _ (h t) with ⟨R,a,b,c⟩|⟨R,a,b,c⟩
    · obtain ⟨W,u,e⟩ := emb.isInducing.isOpen_iff.mp (a.preimage (run x).continuous)
      have q (z : Body (m+1)) : weights z ∈ W ↔ run x z ∈ R := Set.ext_iff.mp e z
      exact ⟨_,u,(q _).mpr b,.inl fun z m => c _ (h z) ((q _).mp m)⟩
    obtain ⟨W,u,e⟩ := emb.isInducing.isOpen_iff.mp (a.preimage (run x).continuous)
    have q (z : Body (m+1)) : weights z ∈ W ↔ run x z ∈ R := Set.ext_iff.mp e z
    exact ⟨_,u,(q _).mpr b,.inr fun z m => c _ (h z) ((q _).mp m)⟩
  choose W o u g using small
  have := compact m
  have hs : Set.range weights ⊆ ⋃ i, W i := by
    rintro _ ⟨t,rfl⟩
    exact Set.mem_iUnion.mpr ⟨t,u t⟩
  obtain ⟨r,l,d⟩ := lebesgue_number_lemma_of_metric (isCompact_range emb.continuous) o hs
  refine ⟨r,l,fun t => ?_⟩
  obtain ⟨i,f⟩ := d _ (Set.mem_range_self t)
  exact (g i).imp (fun a z m => a z (f m)) (fun a z m => a z (f m))

lemma Cover.cell_small (p : Cover U V) {x : Sing X (m+1)} (h : Within (U ∪ V) x) :
    ∀ᶠ k : ℕ in atTop, Carries (Small U V) (iterate (A:=A) k (cell x)) := by
  obtain ⟨r,l,d⟩ := p.radius h
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg m) (ratio_lt m)
  filter_upwards [t.eventually (gt_mem_nhds l)] with k hk
  change ratio m ^ k < r at hk
  have q : iterate (A:=A) k (cell x) = push (run x) (iterate (A:=A) k (cell (model (m+1)))) := by
    rw [←iterate_push,push_model]
  rw [q]
  have z : Carries (fun y => y ∈ (iterate (A:=A) k (cell (model (m+1)))).support)
      (iterate (A:=A) k (cell (model (m+1)))) := fun _ h => h
  refine z.map (f:=push (run x)) fun y hy => ?_
  rw [push_cell]
  apply carries_cell
  have a := d (run y (StdSimplex.single 0))
  rcases a with a|a
  · exact .inl (fun u => a _ ((mesh _ _ hy u _).trans_lt hk))
  exact .inr (fun u => a _ ((mesh _ _ hy u _).trans_lt hk))

lemma Cover.small {c : Sc A X m} (p : Cover U V) (h : Inside (U ∪ V) c) :
    ∀ᶠ k : ℕ in atTop, Carries (Small U V) (iterate k c) := by
  have t : ∀ᶠ k : ℕ in atTop, ∀ x ∈ c.support, Carries (Small U V) (iterate (A:=A) k (cell x)) :=
    (eventually_all_finset _).mpr fun x e => by
      cases m with
      | zero => exact Eventually.of_forall fun _ _ _ => Or.inl (fun u => isEmptyElim u)
      | succ m => exact p.cell_small (h x e)
  filter_upwards [t] with k hk
  have z : Carries (fun x => x ∈ c.support) c := fun _ m => m
  exact z.map hk

end CyclicBar.Geo
