module

public import Proofs.Cross.Separation

/-! Closedness and connectedness of the product witnesses. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma sphere_connected (k : ℕ) : ConnectedSpace (Sphere (2*k+2)) := by
  let X := Sphere (2*k+2)
  have q : High ℤ (Set.univ : Set X) 1 :=
    (globe_full (A:=ℤ) k 1).acyclic _ (by omega)
  refine @ConnectedSpace.mk _ _ ⟨?_⟩ ⟨tip (by omega : 2*0 < 2*k+2)⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V u v h d
  rw [Set.univ_inter] at d
  by_contra e
  obtain ⟨x,_,a⟩ := Set.not_subset.mp (fun t => e (.inr t))
  obtain ⟨y,_,b⟩ := Set.not_subset.mp (fun t => e (.inl t))
  let s (t : X) : Sing X 1 := ContinuousMap.const _ t
  have g : Cycle (cell (A:=ℤ) (s x) - cell (s y)) := by
    change bd _ = 0
    rw [map_sub,bd_vertex,bd_vertex,sub_self]
  have z := (fill_disjoint u v (Set.disjoint_iff_inter_eq_empty.mpr d)
    (carries_cell (show Within U (s x) from fun _ => (h (Set.mem_univ x)).resolve_right a))
    (carries_cell (show Within V (s y) from fun _ => (h (Set.mem_univ y)).resolve_left b))
    ((q _ (inside_univ _) g).mono h)).1
  obtain ⟨w,_,t⟩ := z
  have p := congrArg (bd (m:=0) (A:=ℤ)) t
  rw [bd_bd,bd_vertex] at p
  simpa [cell,X] using congrArg (fun c : Sc ℤ X 0 => c (empty X)) p

lemma lens_connected (r k : ℕ) [NeZero r] : ConnectedSpace (Odd r k) := by
  let := sphere_connected k
  exact (πL_surj (allowed_odd k r)).connectedSpace (πL _).continuous

lemma lens_compact (r k : ℕ) [NeZero r] : CompactSpace (Odd r k) := by
  let := sphere_compact (2*k+2)
  unfold Odd Lens
  infer_instance

lemma lens_t2 (r k : ℕ) [NeZero r] : T2Space (Odd r k) := by
  let h := allowed_odd k r
  let p := πL h
  have g : IsOpenQuotientMap p := ⟨πL_surj _,p.continuous,(cover h).isOpenMap⟩
  rw [t2_iff_isClosed_diagonal,←(g.prodMap g).isQuotientMap.isClosed_preimage]
  let S (a : ZMod r) := {w : Sphere (2*k+2) × Sphere (2*k+2) | deck h a w.2 = w.1}
  have t : Prod.map p p ⁻¹' Set.diagonal (Odd r k) = ⋃ a, S a := by
    ext x
    rw [Set.mem_preimage, Set.mem_diagonal_iff, Set.mem_iUnion]
    exact eq_fiber
  rw [t]
  exact isClosed_iUnion_of_finite fun a =>
    isClosed_eq ((deck h a).continuous.comp continuous_snd) continuous_fst

end CyclicBar.Geo
