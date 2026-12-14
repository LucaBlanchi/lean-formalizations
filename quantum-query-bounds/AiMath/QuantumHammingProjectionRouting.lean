module

public import AiMath.QuantumHammingWordReindex
public import AiMath.QuantumHammingPreparationGates

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

 theorem dataReindex_predProj {α β:Type*} [Fintype α] [Fintype β]
    (e:α≃β) (p:α → Bool) (v:EuclideanSpace ℂ α) :
    wordDataReindex e (predProj p v)=
      predProj (fun b=>p (e.symm b)) (wordDataReindex e v) := by
  ext b
  change (predProj p v).ofLp (e.symm b)=(predProj (fun b=>p (e.symm b)) (wordDataReindex e v)).ofLp b
  rw [predProj_apply,predProj_apply]
  rfl

theorem dataReindex_fiberUnitary {Ω Ω' B A:Type*}
    [Fintype Ω] [Fintype Ω'] [Fintype B] [Fintype A]
    (e:Ω≃Ω') (f:Ω'≃B×A)
    (U:B → EuclideanSpace ℂ A≃ₗᵢ[ℂ]EuclideanSpace ℂ A)
    (v:EuclideanSpace ℂ Ω) :
    (wordDataReindex e).symm (fiberUnitary f U (wordDataReindex e v))=
      fiberUnitary (e.trans f) U v := by
  rw [show (wordDataReindex e).symm=wordDataReindex e.symm from
    LinearIsometryEquiv.piLpCongrLeft_symm e]
  ext p
  change (fiberUnitary f U (wordDataReindex e v)).ofLp (e p)=_
  rw [fiberUnitary_apply,fiberUnitary_apply]
  rfl

/-- A controlled unitary cannot change the old control label. Therefore
any finer passing predicate cannot receive amplitude from failed old labels.
This holds on the whole Hilbert space, not only initialized states. -/
theorem fiberUnitary_no_reentry {Ω B A:Type*} [Fintype Ω] [Fintype B] [Fintype A]
    (e:Ω≃B×A) (old:B → Bool) (next:Ω → Bool)
    (hnext:∀p,next p=true → old (e p).1=true)
    (U:B → EuclideanSpace ℂ A≃ₗᵢ[ℂ]EuclideanSpace ℂ A)
    (v:EuclideanSpace ℂ Ω) :
    predProj next (fiberUnitary e U v)=
      predProj next (fiberUnitary e U (predProj (fun p=>old (e p).1) v)) := by
  ext p
  rw [predProj_apply,predProj_apply]
  cases hp:next p with
  | false=>rfl
  | true=>
    have ho:=hnext p hp
    have he:
        (WithLp.toLp 2 (fun a=>(predProj (fun p=>old (e p).1) v).ofLp (e.symm ((e p).1,a))))=
        WithLp.toLp 2 (fun a=>v.ofLp (e.symm ((e p).1,a))) := by
      ext a
      rw [predProj_apply]
      simp [ho]
    simp only [ite_true]
    rw [fiberUnitary_apply,fiberUnitary_apply,he]

#print axioms fiberUnitary_no_reentry
end AiMath.Quantum.Hamming
