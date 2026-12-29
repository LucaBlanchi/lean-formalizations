module

public import Proofs.Stability

/-! Identification of the closures and their first Cantor–Bendixson derivatives. -/
@[expose] public section
namespace AMC
open Filter Set Topology

variable {x : ℝ}

theorem stable_subset : stableDefects ⊆ defects := by
  rintro _ ⟨n,hn,_,rfl⟩
  exact ⟨n,hn,rfl⟩

theorem defects_subset : defects ⊆ padded := by
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨n,hn,0,by simp⟩

theorem padded_succ (hx : x ∈ padded) : x+1 ∈ padded := by
  obtain ⟨n,hn,k,rfl⟩ := hx
  exact ⟨n,hn,k+1,by simp [add_assoc]⟩

theorem closed_padded : IsClosed (padded) := by
  rw [isClosed_iff_derivedSet_subset,deletion_result]
  rintro _ ⟨x,hx,rfl⟩
  exact padded_succ hx

theorem stable_next :
    (fun x : ℝ => x+1) '' stableDefects ⊆ closure (stableDefects) := by
  rintro _ ⟨_,⟨n,hn,hs,rfl⟩,rfl⟩
  apply mem_closure_of_tendsto (approach_limit hn (length n))
  filter_upwards [extension_result hs hn] with k hk
  exact ⟨_,(show 1 < n^(2^k)+1 by have := big_square hn k; omega),hk.1,
    by rw [defect,hk.2]; rfl⟩

theorem closure_padded : closure (stableDefects) = padded := by
  refine le_antisymm (closure_minimal ((stable_subset).trans (defects_subset))
    (closed_padded)) ?_
  have step : (fun x : ℝ => x+1) '' closure (stableDefects) ⊆ closure (stableDefects) :=
    (image_closure_subset_closure_image (continuous_id.add continuous_const)).trans
      (closure_minimal (stable_next) isClosed_closure)
  intro x hx
  obtain ⟨d,hd,k,rfl⟩ := stable_decomposition hx
  clear hx
  induction k with
  | zero => simpa using (subset_closure hd : d ∈ closure (stableDefects))
  | succ k ih => exact step ⟨_,ih,by simp [add_assoc]⟩

theorem closure_all : closure (defects) = padded := by
  refine le_antisymm (closure_minimal (defects_subset) (closed_padded)) ?_
  rw [← closure_padded]
  exact closure_mono (stable_subset)

theorem padded_stable :
    padded = {x | ∃ d ∈ stableDefects, ∃ k : ℕ, x = d + k} := by
  ext x
  refine ⟨fun h => stable_decomposition h, ?_⟩
  rintro ⟨_,⟨n,hn,_,rfl⟩,k,rfl⟩
  exact ⟨n,hn,k,rfl⟩

end AMC
