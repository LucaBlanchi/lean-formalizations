module

public import AiMath.QuantumRestrictedSharp

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators InnerProductSpace Matrix

theorem restricted_sharp_bessel_fintype
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [Fintype ι] [DecidableEq ι] (hd : 1≤Fintype.card ι)
    {v : ι→H} (hunit : ∀j,‖v j‖=1) {B : ℝ} (hB : 0<B)
    (hbessel : ∀x:H,∑j,‖⟪x,v j⟫_𝕜‖^2≤B*‖x‖^2) :
    ∃σ : Finset ι, ⌊(Fintype.card ι:ℝ)/(4*B)⌋₊≤σ.card ∧
      ∀a:ι→𝕜, (1/4:ℝ)*(∑j∈σ,‖a j‖^2)≤‖∑j∈σ,a j • v j‖^2 := by
  let e := Fintype.equivFin ι
  have hb : ∀x:H,∑j,‖⟪x,v (e.symm j)⟫_𝕜‖^2≤B*‖x‖^2 := by
    intro x
    rw [e.symm.sum_comp (fun j : ι => ‖⟪x,v j⟫_𝕜‖^2)]
    exact hbessel x
  obtain ⟨σ,hcard,hr⟩ := restricted_sharp_bessel hd (fun j => hunit (e.symm j)) hB hb
  refine ⟨σ.map e.symm.toEmbedding,by simpa using hcard,fun a => ?_⟩
  simpa only [Finset.sum_map,Function.Embedding.coeFn_mk,Equiv.toEmbedding_apply,Function.comp_apply] using
    hr (a ∘ e.symm)

end AiMath.Quantum
