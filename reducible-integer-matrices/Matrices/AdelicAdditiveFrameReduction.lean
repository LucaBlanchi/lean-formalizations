module

public import Matrices.AdelicAdditiveFrames
public import Matrices.CentralizerRecur

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n a : ℕ}

def frameRegion (K : Type*) [Field K] [NumberField K] (b : Fin (n+1)) :
    Set (AdelicGL K (n+1)) :=
  {g | centralizerCol (additiveSection 0 b (centralizerCol g)) = centralizerCol g →
      (additiveSection 0 b (centralizerCol g))⁻¹*g ∈ centralizerFibreSet K n}

theorem frameRegion_measurable (K : Type*) [Field K] [NumberField K] (b : Fin (n+1)) :
    MeasurableSet (frameRegion K b) := by
  have hc := centralizerCol_measurable (K:=K) (n:=n)
  have he := (additiveSection_measurable 0 b).comp hc
  have hh := measurableSet_eq_fun (hc.comp he) hc
  have hu := (he.inv.mul measurable_id') (centralizerFibreSet_measurable K n)
  simp only [frameRegion,imp_iff_not_or]
  exact hh.compl.union hu

theorem frameRegion_stab (b : Fin (n+1)) (x : AdelicVector K (n+1))
    (hx : centralizerCol (additiveSection 0 b x) = x)
    (u : AdelicVector K n) (Y : AdelicGL K n) :
    additiveSection 0 b x * additiveStabilizer u Y ∈ frameRegion K b ↔
      Y ∈ centralizerCell K n ∧ u ∈ adelicVectorCell K n := by
  have he : centralizerCol (additiveSection 0 b x * additiveStabilizer u Y) = x :=
    (funext fun i => additiveStabilizer_first _ u Y i).trans hx
  simp only [frameRegion,Set.mem_ofPred_eq,he,hx,inv_mul_cancel_left,centralizerFibreSet_stab,
    forall_const]

theorem frameRegion_first (b : Fin (n+1)) (hb : 0 ≠ b) (g : AdelicGL K (n+1))
    (x : Fin (n+1) → K) (hx : x ≠ 0) :
    ∃ γ : GL (Fin (n+1)) K, γ.val.col 0 = x ∧
      g * principalGLMap (𝓞 K) K (n+1) γ ∈ frameRegion K b := by
  obtain ⟨A,hA⟩ := centralizer_extend_column hb hx
  let G := g * principalGLMap (𝓞 K) K (n+1) A
  let s := additiveSection 0 b (centralizerCol G)
  by_cases hs : centralizerCol s = centralizerCol G
  · have hh (i : Fin (n+1)) : (G.val * (1 : AdelicGL K (n+1)).val) i 0 = s.val i 0 := by
      rw [Units.val_one,mul_one]
      exact congrFun hs.symm i
    obtain ⟨u,Y,hY⟩ := additiveStabilizer_factor G 1 s hh
    rw [mul_one] at hY
    obtain ⟨δ,Z,hZ,v,hv,he⟩ := centralizer_reduce_stabilizer u Y
    obtain ⟨B,hB⟩ := δ.property
    have heq : g * principalGLMap (𝓞 K) K (n+1) (A*B) = s * additiveStabilizer v Z := by
      rw [map_mul,hB,←mul_assoc]
      change G * δ.val = _
      rw [hY,mul_assoc,he]
    have hcol : centralizerCol (g * principalGLMap (𝓞 K) K (n+1) (A*B)) = centralizerCol G := by
      rw [heq]
      exact (funext fun i => additiveStabilizer_first s v Z i).trans hs
    refine ⟨A*B,?_,?_⟩
    · have hp : g.val *ᵥ (principalGLMap (𝓞 K) K (n+1) (A*B)).val.col 0 =
          g.val *ᵥ (principalGLMap (𝓞 K) K (n+1) A).val.col 0 := by
        rw [← Matrix.col_mul_eq_mulVec_col,← Matrix.col_mul_eq_mulVec_col]
        exact hcol
      have h := congrArg (fun y => g.inv *ᵥ y) hp
      simp only [Matrix.mulVec_mulVec,g.inv_val,Matrix.one_mulVec] at h
      exact (funext fun i => diagonalAdele_injective K (congrFun h i)).trans (funext hA)
    · intro _
      rw [hcol,heq,show additiveSection 0 b (centralizerCol G) = s from rfl,inv_mul_cancel_left]
      exact (centralizerFibreSet_stab _ _).mpr ⟨hZ,hv⟩
  · exact ⟨A,funext hA,fun h => (hs h).elim⟩

end
end Matrices
