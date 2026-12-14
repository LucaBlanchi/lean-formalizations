module

public import AiMath.QuantumHammingCoherentPreparation

@[expose] public section

namespace AiMath.Quantum.Hamming
open scoped BigOperators
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/- The following finite specifications are interfaces to actual query words.
The final theorem discharges every interface by the checked constructions.
The purpose is to put one amplification count before n,L and eta. -/

abbrev FixedMatchedCap (n m:ℕ) (hn:0<n) (c η βhat:ℝ) : Prop :=
  ∃P:BitUnitaryWord n (PreparationPort n),P.queries=2*m+1 ∧
        ∀x j (hj:j<min (colorSet x false).card (colorSet x true).card),
        |radialBeta n j x-βhat|≤η → 
        ∃z:EuclideanSpace ℂ (PreparationPort n),∃amp:ℝ,
          P.run x (canonicalWordEmbedding hn (preparationRadialState n j x false true))=
            canonicalWordEmbedding hn z ∧
          predProj (preparationSuccessPredicate n) z=
            (amp:ℂ) •preparationRadialState n (j+1) x true false ∧
          0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2

abbrev FixedFlaggedCap (n m:ℕ) (hn:0<n) (c η βhat:ℝ) : Prop :=
  ∃P:BitUnitaryWord n (Bool×PreparationPort n),P.queries=2*m+1 ∧
        ∀x j (hj:j<min (colorSet x false).card (colorSet x true).card),
        |radialBeta n j x-βhat|≤η → 
        ∃z:EuclideanSpace ℂ (Bool×PreparationPort n),∃amp:ℝ,
          P.run x (canonicalWordEmbedding hn
            (prodState (ket false) (preparationRadialState n j x false true)))=
            canonicalWordEmbedding hn z ∧
          condState true z=(amp:ℂ) •preparationRadialState n (j+1) x true true ∧
          0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2

abbrev FixedTargetCap (n m:ℕ) (hn:0<n) (c η βhat:ℝ) (k:ℕ) : Prop :=
  ∃P:BitUnitaryWord n (Fin (n+1)×(Bool×PreparationPort n)),P.queries=2*m+1 ∧
        ∀x (t:Fin (n+1))
        (hj:k<t.val → k<min (colorSet x false).card (colorSet x true).card)
        (hclose:k<t.val → |radialBeta n k x-βhat|≤η),
        ∃z:EuclideanSpace ℂ (Bool×PreparationPort n),∃amp:ℝ,
          P.run x (canonicalWordEmbedding hn (prodState (ket t)
            (prodState (ket false) (preparationRadialState n (min t.val k) x false true))))=
            canonicalWordEmbedding hn (prodState (ket t) z) ∧
          condState true z=
            (amp:ℂ) •preparationRadialState n (min t.val (k+1)) x true true ∧
          0<amp ∧amp≤1 ∧1-amp≤(Real.pi^2/(2*c^2))*η^2

abbrev FixedRoundsCap (n L m:ℕ) (hn:0<n) (c η:ℝ) (βhat:Fin L → ℝ) : Prop :=
  ∃G:Fin L  →  BitUnitaryWord n (FullPreparationPort n L),
        (∀k,(G k).queries=2*m+1) ∧
        (∀x k v,predProj (physicalHistoryPredicate n L (k.val+1)) ((G k).operator x v)=
          predProj (physicalHistoryPredicate n L (k.val+1))
            ((G k).operator x (predProj (physicalHistoryPredicate n L k.val) v))) ∧
        ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card  →  
          (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η)  →  
          ∃a:Fin L  →  Fin (n+1)  →  ℝ,
            (∀k t,0<a k t ∧a k t≤1 ∧1-a k t≤(Real.pi^2/(2*c^2))*η^2) ∧
            ∀k t,predProj (physicalHistoryPredicate n L (k.val+1))
              ((G k).operator x (historyRadialBasis n L hn k.val x t))=
              (a k t:ℂ) •historyRadialBasis n L hn (k.val+1) x t

abbrev FixedCoherentCap (n L m:ℕ) (hn:0<n) (c η:ℝ) (coeff:Fin (n+1) → ℝ) (βhat:Fin L → ℝ) : Prop :=
  ∃Q:BitUnitaryWord n (FullPreparationPort n L),Q.queries=L*(2*m+1) ∧
        ∀x:Cube n,L≤min (colorSet x false).card (colorSet x true).card  →  
          (∀k:Fin L,|radialBeta n k.val x-βhat k|≤η)  →  
          ‖Q.run x (initialPreparationPacket n L hn coeff)-
            (∑t,(coeff t:ℂ) •historyRadialBasis n L hn L x t)‖^2≤
            2*((L:ℝ)*((Real.pi^2/(2*c^2))*η^2))

theorem fixed_matched_cap (n m:ℕ) (hn:0<n) (c η:ℝ)
    (hc:0<c) (hc1:c≤1) (hη:0≤η) (hηC:η≤c/4)
    (hphase:let N:ℝ:=2*(m:ℝ)+1;let θ:=Real.pi/(2*N);
      0<N ∧0<Real.sin θ ∧Real.sin θ≤c/2 ∧
      N*Real.arcsin (Real.sin θ)=Real.pi/2 ∧N*Real.sin θ≤Real.pi/2) :
    ∀βhat:ℝ,c≤βhat → FixedMatchedCap n m hn c η βhat := by
  obtain ⟨hN,hs,hsC,hcenter,hNs⟩:=hphase
  intro βhat hhat
  let s:=Real.sin (Real.pi/(2*(2*(m:ℝ)+1)))
  have hh:0<βhat:=lt_of_lt_of_le hc hhat
  have hb0:0≤s/βhat:=div_nonneg hs.le hh.le
  have hb1:s/βhat≤(1/2:ℝ):=(div_le_iff₀ hh).2 (by linarith)
  have hrad:0≤1-(s/βhat)^2 :=by nlinarith
  have ha:(Real.sqrt (1-(s/βhat)^2))^2+(s/βhat)^2=1 :=by
    rw [Real.sq_sqrt hrad]
    ring
  exact matched_preparation_program n hn m c βhat s (Real.sqrt (1-(s/βhat)^2)) η
    hc hc1 hhat hs.le hsC ha hη hηC hcenter hNs

theorem fixed_flagged_cap (n m:ℕ) (hn:0<n) (c η:ℝ)
    (hLocal:∀βhat:ℝ,c≤βhat → FixedMatchedCap n m hn c η βhat) :
    ∀βhat:ℝ,c≤βhat → FixedFlaggedCap n m hn c η βhat := by
  intro βhat hhat
  obtain ⟨A,hA,hAr⟩:=hLocal βhat hhat
  let L:=BitUnitaryWord.family (fun _:Bool=>A) (2*m+1)
  obtain ⟨B,hB,hBr⟩:=canonical_free_word_exists hn (flaggedPreparation n)
  refine ⟨L.andThen B,?_,fun x j hj hclose=>?_⟩
  · change (2*m+1)+B.queries=2*m+1
    omega
  · obtain ⟨z,amp,hAz,hproj,hamp⟩:=hAr x j hj hclose
    refine ⟨flaggedPreparation n (prodState (ket false) z),amp,?_,?_,hamp⟩
    · rw [BitUnitaryWord.run_andThen]
      change B.run x ((BitUnitaryWord.family (fun _:Bool=>A) (2*m+1)).run x
        (canonicalWordEmbedding hn (prodState (ket false) (preparationRadialState n j x false true))))=_
      rw [←wordFamily_canonicalEncoding hn false (preparationRadialState n j x false true),
        BitUnitaryWord.run_family _ _ (fun _=>hA),hAz,wordFamily_canonicalEncoding hn false z,hBr]
    · exact flaggedPreparation_pass_slice n (j+1) x z (amp:ℂ) hproj

theorem fixed_target_cap (n m:ℕ) (hn:0<n) (c η:ℝ)
    (hFlag:∀βhat:ℝ,c≤βhat → FixedFlaggedCap n m hn c η βhat) :
    ∀βhat:ℝ,c≤βhat → ∀k:ℕ,FixedTargetCap n m hn c η βhat k := by
  intro βhat hhat k
  obtain ⟨A,hA,hAr⟩:=hFlag βhat hhat
  obtain ⟨I,hI,hIr⟩:=inactive_preparation_word_exists n hn (2*m+1)
  let F:Fin (n+1) → BitUnitaryWord n (Bool×PreparationPort n):=
    fun t=>if k<t.val then A else I
  have hF:∀t,(F t).queries=2*m+1 :=by
    intro t
    dsimp [F]
    split_ifs <;>assumption
  refine ⟨BitUnitaryWord.family F (2*m+1),rfl,fun x t hj hclose=>?_⟩
  by_cases ht:k<t.val
  · have hmin:min t.val k=k:=Nat.min_eq_right ht.le
    have hnext:min t.val (k+1)=k+1:=Nat.min_eq_right ht
    obtain ⟨z,amp,hAz,hpass,hamp⟩:=hAr x k (hj ht) (hclose ht)
    refine ⟨z,amp,?_,?_,hamp⟩
    · rw [hmin,←wordFamily_canonicalEncoding,BitUnitaryWord.run_family F _ hF]
      rw [show F t=A by simp [F,ht]]
      change wordFamilyState t (A.run x (canonicalWordEmbedding hn
        (prodState (ket false) (preparationRadialState n k x false true))))=_
      rw [hAz,wordFamily_canonicalEncoding]
    · rw [hnext]
      exact hpass
  · have hmin:min t.val k=t.val:=Nat.min_eq_left (Nat.le_of_not_gt ht)
    have hnext:min t.val (k+1)=t.val:=Nat.min_eq_left (by omega)
    let v:=preparationRadialState n t.val x true true
    refine ⟨prodState (ket true) v,1,?_,?_,by norm_num,le_refl _,?_⟩
    · rw [hmin,←wordFamily_canonicalEncoding,BitUnitaryWord.run_family F _ hF]
      rw [show F t=I by simp [F,ht]]
      change wordFamilyState t (I.run x (canonicalWordEmbedding hn
        (prodState (ket false) (prodState (ket false) (matchingRadialPhysicalState n t.val x true)))))=_
      rw [hIr,wordFamily_canonicalEncoding]
      rfl
    · simp [hnext,v,condState_prodState,ket_apply]
    · simp only [sub_self]
      positivity

theorem fixed_rounds_cap (n L m:ℕ) (hn:0<n) (c η:ℝ)
    (hTarget:∀βhat:ℝ,c≤βhat → ∀k:ℕ,FixedTargetCap n m hn c η βhat k) :
    ∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → FixedRoundsCap n L m hn c η βhat := by
  intro βhat hhat
  choose Q hQ hQr using (fun k:Fin L=>hTarget (βhat k) (hhat k) k.val)
  let G:Fin L  →  BitUnitaryWord n (FullPreparationPort n L):=fun k=>historyRoundWord n L k (Q k)
  refine ⟨G,fun k=>hQ k,?_,fun x hsite hclose=>?_⟩
  · intro x k v
    exact historyRoundWord_no_reentry n L k (Q k) x v
  · have hlocal (k:Fin L) (t:Fin (n+1)) :=
      hQr k x t (fun _=>lt_of_lt_of_le k.isLt hsite) (fun _=>hclose k)
    choose z a hrun hpass hamp using hlocal
    refine ⟨a,hamp,fun k t=>?_⟩
    have he:=historyRoundWord_action n L hn k (Q k) x t
      (matchingRadialPhysicalState n (min t.val k.val) x true)
      (matchingRadialPhysicalState n (min t.val (k.val+1)) x true)
      (z k t) (a k t:ℂ) (hrun k t) (hpass k t)
    simpa only [historyRadialBasis,BitUnitaryWord.operator_apply] using he

theorem fixed_coherent_cap (n L m:ℕ) (hn:0<n) (c η:ℝ)
    (coeff:Fin (n+1) → ℝ) (hmass:(∑t,(coeff t)^2)=1) (βhat:Fin L → ℝ)
    (hRounds:FixedRoundsCap n L m hn c η βhat) :
    FixedCoherentCap n L m hn c η coeff βhat := by
  obtain ⟨G,hG,hKeep,hGood⟩:=hRounds
  let GN:=extendHistoryWords G
  let Q:=BitUnitaryWord.sequence GN L
  have hqueries:Q.queries=L*(2*m+1) := by
    apply BitUnitaryWord.sequence_queries_uniform
    intro k hk
    simp only [GN,extendHistoryWords,dif_pos hk]
    exact hG ⟨k,hk⟩
  refine ⟨Q,hqueries,fun x hsite hclose=>?_⟩
  obtain ⟨a,ha,hStep⟩:=hGood x hsite hclose
  let aN:ℕ  →  Fin (n+1)  →  ℝ:=fun k t=>if hk:k<L then a ⟨k,hk⟩ t else 1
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

/-- The amplification count is uniform in n, L, eta, the coefficient
packet and the bias estimate. In particular eta may now vary with n. -/
theorem uniform_coherent_up_preparation (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∃m:ℕ,∀n L:ℕ,∀hn:0<n,∀η:ℝ,0≤η → η≤c/4 → 
      ∀coeff:Fin (n+1) → ℝ,(∑t,(coeff t)^2)=1 → 
      ∀βhat:Fin L → ℝ,(∀k,c≤βhat k) → FixedCoherentCap n L m hn c η coeff βhat := by
  obtain ⟨m,hphase⟩:=exists_matched_odd_amplification hc hc1
  refine ⟨m,fun n L hn η hη hηC coeff hmass βhat hhat=>?_⟩
  have hLocal:=fixed_matched_cap n m hn c η hc hc1 hη hηC hphase
  have hFlag:=fixed_flagged_cap n m hn c η hLocal
  have hTarget:=fixed_target_cap n m hn c η hFlag
  have hRounds:=fixed_rounds_cap n L m hn c η hTarget βhat hhat
  exact fixed_coherent_cap n L m hn c η coeff hmass βhat hRounds

#print axioms uniform_coherent_up_preparation
end AiMath.Quantum.Hamming
