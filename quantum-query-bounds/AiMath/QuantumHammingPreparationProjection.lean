module

public import AiMath.QuantumHammingHistoryStates
public import AiMath.QuantumHammingCanonicalWord

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- The fixed oracle encoding commutes with any known data-basis mask. -/
theorem canonical_predProj {n:ℕ} (hn:0<n) {σ:Type*} [Fintype σ]
    (p:σ→Bool) (v:EuclideanSpace ℂ σ) :
    predProj (fun q:Fin n×ZMod 2×σ=>p q.2.2) (canonicalWordEmbedding hn v)=
      canonicalWordEmbedding hn (predProj p v) := by
  ext q
  simp only [predProj_apply,canonicalWordEmbedding,taggedPhaseEmbedding_apply]
  cases hp:p q.2.2 <;>simp [hp]

 theorem predProj_known_control {ι σ:Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]
    (old:ι→Bool) (p:σ→Bool) (i:ι) (hi:old i=true) (v:EuclideanSpace ℂ σ) :
    predProj (fun q:ι×σ=>old q.1&&p q.2) (prodState (ket i) v)=
      prodState (ket i) (predProj p v) := by
  ext q
  rw [predProj_apply]
  simp only [prodState_apply]
  change (if old q.1&&p q.2 then (ket i).ofLp q.1*v.ofLp q.2 else 0)=
    (ket i).ofLp q.1*(predProj p v).ofLp q.2
  rw [predProj_apply]
  by_cases hq:q.1=i
  · simp [hq,hi,ket_apply]
  · simp [ket_apply,hq]

 theorem predProj_snd_product {ι σ:Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]
    (p:σ→Bool) (i:ι) (v:EuclideanSpace ℂ σ) :
    predProj (fun q:ι×σ=>p q.2) (prodState (ket i) v)=prodState (ket i) (predProj p v) := by
  simpa only [Bool.true_and] using predProj_known_control (fun _:ι=>true) p i rfl v

 theorem predProj_flag_slice {σ:Type*} [Fintype σ]
    (v:EuclideanSpace ℂ (Bool×σ)) :
    predProj (fun q:Bool×σ=>q.1) v=prodState (ket true) (condState true v) := by
  ext q
  rw [predProj_apply]
  rcases q with ⟨b,i⟩
  cases b <;>simp [prodState_apply,ket_apply,condState_apply]

#print axioms canonical_predProj
#print axioms predProj_flag_slice
end AiMath.Quantum.Hamming
