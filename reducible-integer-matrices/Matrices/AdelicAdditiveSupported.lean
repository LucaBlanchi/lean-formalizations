module

public import Matrices.AdelicAdditivePlace
public import Matrices.AdelicAdditiveLocal

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def additiveGLAt (n : ℕ) (i : AdditivePlace K) :
    AdelicGL K n →* GL (Fin n) (additiveField i) :=
  Units.map (additiveEval i).mapMatrix.toMonoidHom

theorem additiveGLAt_lift (S : Subgroup (AdelicGL K n))
    (hd : ∀ u, additiveDiag u ∈ S)
    (ht : ∀ i j hij c, additiveShear i j hij c ∈ S)
    (i : AdditivePlace K) (a : GL (Fin n) (additiveField i)) :
    ∃ g ∈ S, additiveGLAt n i g = a ∧ ∀ j, j ≠ i → additiveGLAt n j g = 1 := by
  let T : Subgroup (AdelicGL K n) := S ⊓ ⨅ j, ⨅ (_ : j ≠ i), (additiveGLAt n j).ker
  have he (g) : g ∈ T ↔ g ∈ S ∧ ∀ j, j ≠ i → additiveGLAt n j g = 1 := by
    simp [T,Subgroup.mem_iInf]
  suffices hh : ∃ g ∈ T, g.val.map (additiveEval i) = a.val by
    obtain ⟨g,hg,h⟩ := hh
    exact ⟨g,((he g).mp hg).1,Units.ext h,((he g).mp hg).2⟩
  apply additiveLocal_lift (additiveEval i) T
  · intro d h
    choose u hu hv using (fun j => additiveEval_unit i (d j) (h j))
    refine ⟨u,hu,(he _).mpr ⟨hd u,fun j hj => ?_⟩⟩
    apply Units.ext
    change (additiveDiag u).val.map (additiveEval j) = 1
    rw [additiveDiag_map]
    simp [fun k => hv k j hj]
  · intro b c h t
    obtain ⟨x,hx,hx'⟩ := additiveEval_single i t
    refine ⟨x,hx,(he _).mpr ⟨ht b c h x,fun j hj => ?_⟩⟩
    apply Units.ext
    change (additiveShear b c h x).val.map (additiveEval j) = 1
    rw [additiveShear_map,hx' j hj,transvection_zero]
  · exact (GeneralLinearGroup.det a).ne_zero

end
end Matrices
