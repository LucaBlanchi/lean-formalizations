module

public import AiMath.QuantumQueryVendor.PaperLib.Computability.QuantumQuery.Grover

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open _root_.QuantumQuery
attribute [local instance] Classical.propDecidable

/-- Finite output disintegration, adapted verbatim from the pinned Grover
backend's private helper (Apache-2.0; provenance in query-backend/PROVENANCE). -/
theorem recovery_prob_eq_sum_singleton {D R Ω : Type*} [Fintype Ω]
    (A : QuantumAlgorithm D R Ω) (f : D→R) (C : Set Ω) :
    A.prob f C=∑ω∈Finset.univ.filter (·∈C),A.prob f {ω} := by
  classical
  rw [A.prob_def]; simp_rw [A.prob_def]
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s:=Finset.univ.filter (fun s=>A.output s∈C)) (t:=Finset.univ.filter (·∈C))
    (g:=A.output) (fun s hs=>by simp [(Finset.mem_filter.mp hs).2])
    (fun s=>‖(A.finalState f).ofLp s‖^2)).symm
  refine hfib.trans (Finset.sum_congr rfl fun ω hω=>Finset.sum_congr ?_ fun _ _=>rfl)
  have hmem : ω∈C := (Finset.mem_filter.mp hω).2
  ext s
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_singleton_iff]
  exact ⟨fun h=>h.2,fun h=>⟨h ▸ hmem,h⟩⟩

 theorem recovery_prob_sum {D R Ω : Type*} [Fintype Ω]
    (A : QuantumAlgorithm D R Ω) (f : D→R) : ∑ω,A.prob f {ω}=1 := by
  have h:=recovery_prob_eq_sum_singleton A f Set.univ
  rw [A.prob_univ f] at h
  simpa using h.symm

 theorem recovery_prob_zero_of_outside {D R Ω : Type*}
    (A : QuantumAlgorithm D R Ω) (f : D→R) (C : Set Ω)
    (hC : A.prob f C=1) (ω : Ω) (hω : ω∉C) : A.prob f {ω}=0 := by
  apply le_antisymm _ (A.prob_nonneg f _)
  have hsub : ({ω}:Set Ω)⊆Cᶜ := by intro z hz; simpa only [Set.mem_singleton_iff] using hz ▸ hω
  have h:=A.prob_mono f hsub
  rw [A.prob_compl f C,hC,sub_self] at h
  exact h

 theorem recovery_union_subset_one {D R ι : Type*} [DecidableEq ι]
    (A : QuantumAlgorithm D R (Finset ι)) (f : D→R) (S E : Finset ι)
    (hA : A.prob f {F|F⊆S}=1) (hE : E⊆S) :
    (A.mapOutput (fun F=>E∪F)).prob f {F|F⊆S}=1 := by
  rw [A.prob_postcomp]
  apply le_antisymm (A.prob_le_one f _)
  rw [←hA]
  apply A.prob_mono f
  intro F hF
  exact Finset.union_subset hE hF

 theorem recovery_union_fail_le {D R ι : Type*} [DecidableEq ι]
    (A : QuantumAlgorithm D R (Finset ι)) (f : D→R) (S E : Finset ι) (hE : E⊆S) :
    (A.mapOutput (fun F=>E∪F)).prob f ({S}ᶜ)≤A.prob f ({S}ᶜ) := by
  rw [A.prob_postcomp]
  apply A.prob_mono f
  intro F hF hFS
  apply hF
  simp only [Set.mem_singleton_iff] at hFS ⊢
  rw [hFS,Finset.union_eq_right.mpr hE]

 theorem recovery_union_complete_fail_zero {D R ι : Type*} [DecidableEq ι]
    (A : QuantumAlgorithm D R (Finset ι)) (f : D→R) (S : Finset ι)
    (hA : A.prob f {F|F⊆S}=1) :
    (A.mapOutput (fun F=>S∪F)).prob f ({S}ᶜ)=0 := by
  rw [A.prob_postcomp]
  apply le_antisymm _ (A.prob_nonneg f _)
  have hsub : ((fun F=>S∪F)⁻¹' ({S}:Set (Finset ι))ᶜ)⊆({F:Finset ι|F⊆S}ᶜ) := by
    intro F hF hFS
    apply hF
    simp only [Set.mem_singleton_iff]
    exact Finset.union_eq_left.mpr hFS
  have h:=A.prob_mono f hsub
  rw [A.prob_compl f _,hA,sub_self] at h
  exact h

#print axioms recovery_union_fail_le
#print axioms recovery_union_complete_fail_zero
end AiMath.Quantum
