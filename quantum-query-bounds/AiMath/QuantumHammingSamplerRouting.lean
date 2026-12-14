module

public import AiMath.QuantumHammingSamplerOneQuery

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.Quantum PaperLib.QueryComplexity

theorem hamming_optionPhase_route {r n : ℕ} (route : Fin r→Fin n)
    (x : Cube n) (p : Option (Fin r)) :
    optionPhase (p.map route) x=optionPhase p (fun i=>x (route i)) := by
  cases p <;> rfl

/-- The remaining-coordinate oracle is implemented with the original input
oracle, using a known route. No additional queries read or build the route. -/
theorem hammingSamplerK_routed_one_query (n r : ℕ) (hn : 0<n) (hr : 0<r)
    (route : Fin r→Fin n) :
    letI : NeZero r := ⟨hr.ne'⟩
    let label := fun p : HammingSamplerPort r=>(hammingSamplerSignal r p).map route
    ∃ V : ValueState (Fin n) (ZMod 2) (HammingSamplerPort r)≃ₗᵢ[ℂ]
        ValueState (Fin n) (ZMod 2) (HammingSamplerPort r),
      ∀x : Cube n,∀v : EuclideanSpace ℂ (HammingSamplerPort r),
        V (modAddOracle 2 x (V.symm (taggedPhaseEmbedding hn label v)))=
          taggedPhaseEmbedding hn label (hammingSamplerK r (fun i=>x (route i)) v) := by
  letI : NeZero r := ⟨hr.ne'⟩
  let label := fun p : HammingSamplerPort r=>(hammingSamplerSignal r p).map route
  let E := taggedPhaseEmbedding hn label
  obtain ⟨V,hV⟩ := hamming_unitary_lift_isometry E (hammingSamplerUnitary r)
  have hinv (v : EuclideanSpace ℂ (HammingSamplerPort r)) :
      V.symm (E v)=E ((hammingSamplerUnitary r).symm v) := by
    apply V.injective
    rw [V.apply_symm_apply,hV,LinearIsometryEquiv.apply_symm_apply]
  have hquery (x : Cube n) (v : EuclideanSpace ℂ (HammingSamplerPort r)) :
      modAddOracle 2 x (E v)=E (hammingSignalUnitary r (fun i=>x (route i)) v) := by
    have hh := taggedPhaseEmbedding_oracle hn label x v.ofLp
    have he : WithLp.toLp 2 (fun p=>(optionPhase (label p) x:ℂ)*v.ofLp p)=
        hammingSignalUnitary r (fun i=>x (route i)) v := by
      ext p
      rw [hammingSignalUnitary_apply]
      change (optionPhase ((hammingSamplerSignal r p).map route) x:ℂ)*v.ofLp p=_
      rw [hamming_optionPhase_route]
    rw [he] at hh
    exact hh
  refine ⟨V,fun x v=>?_⟩
  change V (modAddOracle 2 x (V.symm (E v)))=E (hammingSamplerK r (fun i=>x (route i)) v)
  rw [hinv,hquery,hV,hammingSamplerK_apply]

#print axioms hammingSamplerK_routed_one_query
end AiMath.Quantum
