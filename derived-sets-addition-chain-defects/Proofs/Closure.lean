module

public import Proofs.Stability

/-! Identification of the closures and their first Cantor–Bendixson derivatives. -/
@[expose] public section
namespace AdditionDefects
open Filter Set Topology

variable {s : Bool} {x : ℝ}

theorem stable_subset (s : Bool) : stableDefects s ⊆ defects s := by
  rintro _ ⟨n,hn,_,rfl⟩
  exact ⟨n,hn,rfl⟩

theorem defects_subset (s : Bool) : defects s ⊆ padded s := by
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n,hn,0,by simp⟩

theorem padded_succ (hx : x ∈ padded s) : x+1 ∈ padded s := by
  obtain ⟨n,hn,k,rfl⟩ := hx
  exact ⟨n,hn,k+1,by simp [add_assoc]⟩

theorem closed_padded (s : Bool) : IsClosed (padded s) := by
  rw [isClosed_iff_derivedSet_subset,deletion_result]
  rintro _ ⟨x,hx,rfl⟩
  exact padded_succ hx

theorem stable_next (s : Bool) :
    (fun x : ℝ => x+1) '' stableDefects s ⊆ closure (stableDefects s) := by
  rintro _ ⟨_,⟨n,hn,hs,rfl⟩,rfl⟩
  apply mem_closure_of_tendsto (approach_limit _)
  filter_upwards [extension_result hs hn] with k hk
  exact ⟨_,((minimal s hn).extend k).pos,hk.1,
    by rw [defect,defect,hk.2,approach_eq hn]⟩

theorem closure_padded (s : Bool) : closure (stableDefects s) = padded s := by
  refine le_antisymm (closure_minimal ((stable_subset s).trans (defects_subset s))
    (closed_padded s)) ?_
  have step : (fun x : ℝ => x+1) '' closure (stableDefects s) ⊆ closure (stableDefects s) :=
    (image_closure_subset_closure_image (continuous_id.add continuous_const)).trans
      (closure_minimal (stable_next s) isClosed_closure)
  intro x hx
  obtain ⟨d,hd,k,rfl⟩ := stable_decomposition hx
  clear hx
  induction k with
  | zero => simpa using (subset_closure hd : d ∈ closure (stableDefects s))
  | succ k ih => exact step ⟨_,ih,by simp [add_assoc]⟩

theorem closure_all (s : Bool) : closure (defects s) = padded s := by
  refine le_antisymm (closure_minimal (defects_subset s) (closed_padded s)) ?_
  rw [← closure_padded]
  exact closure_mono (stable_subset s)

theorem padded_stable (s : Bool) :
    padded s = {x | ∃ d ∈ stableDefects s, ∃ k : ℕ, x = d + k} := by
  ext x
  refine ⟨fun h => stable_decomposition h, ?_⟩
  rintro ⟨_,⟨n,hn,_,rfl⟩,k,rfl⟩
  exact ⟨n,hn,k,rfl⟩

end AdditionDefects
