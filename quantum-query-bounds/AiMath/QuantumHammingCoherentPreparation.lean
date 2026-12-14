module

public import AiMath.QuantumHammingPreparationNorm
public import AiMath.QuantumHammingWordSequence
public import AiMath.QuantumHammingProductDeficit

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

noncomputable def extendHistoryWords {n L:ℕ} {W:Type*} [Fintype W]
    (G:Fin L → BitUnitaryWord n W) (k:ℕ) : BitUnitaryWord n W :=
  if hk:k<L then G ⟨k,hk⟩ else BitUnitaryWord.free (LinearIsometryEquiv.refl ℂ _)

/-- Coherent preparation of the whole up-state packet, with all failure
histories retained. The known target label has not yet been erased and the
known estimated coin rotation has not yet been applied. This is one actual
physical query word, chosen before x, with its all-branch query cap. -/
theorem coherent_up_preparation_exists (n L:ℕ) (hn:0<n) (c η:ℝ)
    (hc:0<c) (hc1:c≤1) (hη:0≤η) (hηC:η≤c/4)
    (coeff:Fin (n+1) → ℝ) (hmass:(∑t,(coeff t)^2)=1) :
    ∃m:ℕ,∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → 
      ∃Q:BitUnitaryWord n (FullPreparationPort n L),Q.queries=L*(2*m+1) ∧
        ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card → 
          (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η) → 
          ‖Q.run x (initialPreparationPacket n L hn coeff)-
            (∑t,(coeff t:ℂ) •historyRadialBasis n L hn L x t)‖^2≤
            2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2)) := by
  obtain ⟨m,hm⟩:=preparation_history_rounds_exists n L hn c η hc hc1 hη hηC
  refine ⟨m,fun βhat hhat=>?_⟩
  obtain ⟨G,hG,hKeep,hGood⟩:=hm βhat hhat
  let GN:=extendHistoryWords G
  let Q:=BitUnitaryWord.sequence GN L
  have hqueries:Q.queries=L*(2*m+1) := by
    apply BitUnitaryWord.sequence_queries_uniform
    intro k hk
    simp only [GN,extendHistoryWords,dif_pos hk]
    exact hG ⟨k,hk⟩
  refine ⟨Q,hqueries,fun x hsite hclose=>?_⟩
  obtain ⟨a,ha,hStep⟩:=hGood x hsite hclose
  let aN:ℕ → Fin (n+1) → ℝ:=fun k t=>if hk:k<L then a ⟨k,hk⟩ t else 1
  let initial:=initialPreparationPacket n L hn coeff
  let actual:=Q.run x initial
  let U:=fun k:ℕ=>((GN k).operator x).toLinearMap
  let P:=fun k:ℕ=>(predProj (physicalHistoryPredicate n L k)).toLinearMap
  let states:=fun k:ℕ=>historyRadialBasis n L hn k x
  have hstart:P 0 initial=∑t,(coeff t:ℂ) •states 0 t := by
    change predProj (physicalHistoryPredicate n L 0) (initialPreparationPacket n L hn coeff)=_
    rw [initialPreparationPacket_eq n L hn coeff x]
    simp only [map_sum,map_smul,historyRadialBasis_pass,states]
  have hkeep:∀k<L,∀v,P (k+1) (U k v)=P (k+1) (U k (P k v)) := by
    intro k hk v
    simpa only [P,U,GN,extendHistoryWords,dif_pos hk,ContinuousLinearMap.coe_coe,LinearEquiv.coe_coe,LinearEquiv.coe_toLinearMap,LinearIsometryEquiv.coe_toLinearEquiv] using hKeep x ⟨k,hk⟩ v
  have hstep:∀k<L,∀t,P (k+1) (U k (states k t))=
      (aN k t:ℂ) •states (k+1) t := by
    intro k hk t
    simpa only [P,U,states,GN,extendHistoryWords,aN,dif_pos hk,ContinuousLinearMap.coe_coe,LinearEquiv.coe_coe,LinearEquiv.coe_toLinearMap,LinearIsometryEquiv.coe_toLinearEquiv] using hStep ⟨k,hk⟩ t
  have hprojection:P L actual=
      ∑t,((coeff t*flaggedAmplitude aN L t:ℝ):ℂ) •states L t := by
    have he:=flaggedEvolution_projection U P states coeff aN initial L hstart hkeep hstep
    have hr:=BitUnitaryWord.run_sequence GN L x initial
    change Q.run x initial=flaggedEvolution U initial L at hr
    rw [←hr] at he
    exact he
  have hnorm:‖actual‖=1 :=by
    change ‖Q.run x initial‖=1
    rw [Q.run_norm]
    exact initialPreparationPacket_norm n L hn coeff hmass
  let δ:ℝ:=(Real.pi^2/(2*c^2))*η^2
  have hdef (t:Fin (n+1)):1-flaggedAmplitude aN L t≤(L:ℝ)*δ :=by
    have he:=prefix_product_deficit (fun i=>aN i t) δ L
      (fun i hi=>by
        simp only [aN,dif_pos hi]
        exact ⟨(ha ⟨i,hi⟩ t).1.le,(ha ⟨i,hi⟩ t).2.1⟩)
      (fun i hi=>by
        simp only [aN,dif_pos hi]
        exact (ha ⟨i,hi⟩ t).2.2)
    exact he.2.2
  exact coherent_packet_distance_le (states L)
    (historyRadialBasis_orthonormal n L hn L x hsite) coeff (fun t=>flaggedAmplitude aN L t)
    actual (P L) (isOrthogonalProj_predProj _).2
    (historyRadialBasis_pass n L hn L x) hprojection hnorm hmass ((L:ℝ)*δ) hdef

#print axioms coherent_up_preparation_exists
end AiMath.Quantum.Hamming
