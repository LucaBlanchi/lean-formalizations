module
public import Proofs.Carriers

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open ComplexConjugate
open scoped InnerProductSpace

variable {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
lemma graph_norm (u : ι → E) (v : ι → F)
    (h : ∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j))
    (x : E × F) (hx : x ∈ (Submodule.span ℂ (Set.range fun i => (u i,v i))).topologicalClosure) :
    ‖x.1‖ = ‖x.2‖ := by
  let G := Submodule.span ℂ (Set.range fun i => (u i,v i))
  have eq (a : E × F) (ha : a ∈ G) (b : E × F) (hb : b ∈ G) :
      inner ℂ a.1 b.1 = inner ℂ a.2 b.2 := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb => obtain ⟨j,rfl⟩ := hb; exact h i j
      | zero => simp
      | add _ _ _ _ h1 h2 => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,h1,h2]
      | smul _ _ _ h1 => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,h1]
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,h1,h2]
    | smul _ _ _ h1 => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,h1]
  have sub : (G : Set (E × F)) ⊆ {a | ‖a.1‖ = ‖a.2‖} := by
    intro a ha
    have H := eq a ha a ha
    simp only [inner_self_eq_norm_sq_to_K] at H
    norm_cast at H
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H
  exact closure_minimal sub (isClosed_eq continuous_fst.norm continuous_snd.norm) hx

lemma gram (u : ι → E) (v : ι → F)
    (h : ∀ i j, inner ℂ (u i) (u j) = inner ℂ (v i) (v j))
    (hu : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (hv : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤) :
    ∃ U : E ≃ₗᵢ[ℂ] F, ∀ i, U (u i) = v i := by
  let G := (Submodule.span ℂ (Set.range fun i => (u i,v i))).topologicalClosure
  have : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let x (i : ι) : G := ⟨(u i,v i),Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)⟩
  let A : G →ₗᵢ[ℂ] E := ⟨(LinearMap.fst ℂ E F).comp G.subtype,by
    intro a
    change ‖a.val.1‖ = ‖a.val‖
    rw [Prod.norm_def,graph_norm u v h _ a.property,max_self]⟩
  let B : G →ₗᵢ[ℂ] F := ⟨(LinearMap.snd ℂ E F).comp G.subtype,by
    intro a
    change ‖a.val.2‖ = ‖a.val‖
    rw [Prod.norm_def,graph_norm u v h _ a.property,max_self]⟩
  have sa : Surjective A := by
    have sub : Submodule.span ℂ (Set.range u) ≤ LinearMap.range A.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨x i,rfl⟩)
    intro a
    have ha : a ∈ (Submodule.span ℂ (Set.range u)).topologicalClosure := by rw [hu]; trivial
    exact closure_minimal (show _ ⊆ Set.range A from sub) A.isometry.isClosedEmbedding.isClosed_range ha
  have sb : Surjective B := by
    have sub : Submodule.span ℂ (Set.range v) ≤ LinearMap.range B.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨x i,rfl⟩)
    intro b
    have hb : b ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by rw [hv]; trivial
    exact closure_minimal (show _ ⊆ Set.range B from sub) B.isometry.isClosedEmbedding.isClosed_range hb
  let e := LinearIsometryEquiv.ofSurjective A sa
  refine ⟨e.symm.trans (LinearIsometryEquiv.ofSurjective B sb),fun i => ?_⟩
  change B (e.symm (e (x i))) = v i
  rw [e.symm_apply_apply]
  rfl

end SpectralMultiplicity.Raj
