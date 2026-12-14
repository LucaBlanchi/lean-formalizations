module

public import AiMath.QuantumRestrictedTail
public import AiMath.QuantumSOSFourier

@[expose] public section
namespace AiMath.Quantum
open scoped BigOperators Matrix

 theorem quantum_sos_one_feasible (n q : ℕ) (f : Cube n→Bool) :
    (1:ℝ)∈sosFeasibleErrors (LinearMap.range (cutoffMatrix n q).mulVecLin) f := by
  refine ⟨0,isSOS_zero _,?_,?_⟩
  · simpa only [Pi.zero_apply,sub_zero] using isSOS_one _ (cutoff_one_mem n q)
  · intro x
    cases f x <;> norm_num

 theorem quantum_sos_nonneg (n q : ℕ) :
    0≤worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin) := by
  let V := LinearMap.range (cutoffMatrix n q).mulVecLin
  have hn (f : Cube n→Bool) : 0≤sosError V f := by
    apply le_csInf ⟨1,quantum_sos_one_feasible n q f⟩
    rintro e ⟨p,hp,hpc,he⟩
    exact (abs_nonneg _).trans (he (fun _=>false))
  have hb : BddAbove (Set.range (sosError V)) := by
    refine ⟨1,?_⟩
    rintro e ⟨f,rfl⟩
    exact csInf_le (sosFeasibleErrors_bddBelow V f) (quantum_sos_one_feasible n q f)
  exact (hn (fun _=>false)).trans (le_csSup hb (Set.mem_range_self _))

 theorem quantum_sos_compression (n q : ℕ) (A : Finset (Cube n)) (β : ℝ)
    (hβ : 0≤β) (hβ1 : β<1) (hA : A.Nonempty)
    (hprincipal : ∀v:Cube n→ℝ,(∀x∉A,v x=0)→
      v ⬝ᵥ (cutoffMatrix n q*ᵥv)≤β*(v ⬝ᵥv)) :
    (1-β)*A.card/((1-β)*A.card+β*((Fintype.card (Cube n):ℝ)-A.card))≤
      sosError (LinearMap.range (cutoffMatrix n q).mulVecLin) (fun x=>decide (x∈A)) := by
  apply le_csInf ⟨1,quantum_sos_one_feasible n q _⟩
  rintro e ⟨p,hp,hpc,he⟩
  obtain ⟨m,a,ha,haeq⟩ := (fourier_complexSOS_iff n q p).mpr hp
  have hmass : (∑x∈A,p x)≤β*∑x,p x := by
    have hh := sos_restriction_mass A β a ha
      (fun g hg=>cutoff_complex_restriction A β hβ hprincipal g hg)
    simpa only [←haeq] using hh
  apply compression_of_restriction A p β e hβ hβ1 hA hmass
  · intro x hx
    have hh := (abs_le.mp (he x)).1
    simp only [decide_eq_true hx,ite_true] at hh
    linarith
  · intro x hx
    have hh := (abs_le.mp (he x)).2
    simpa [hx] using hh

 theorem worstSOSError_ge_restricted (n q : ℕ) (A : Finset (Cube n)) (c : ℝ)
    (hc : 0<c) (hc1 : c≤1) (hA : A.Nonempty)
    (hR : ∀v:Cube n→ℝ,(∀x∉A,v x=0)→c*(∑x,(v x)^2)≤v ⬝ᵥ ((1-cutoffMatrix n q)*ᵥv)) :
    c*(A.card:ℝ)/(Fintype.card (Cube n):ℝ)≤
      worstSOSError (LinearMap.range (cutoffMatrix n q).mulVecLin) := by
  let V := LinearMap.range (cutoffMatrix n q).mulVecLin
  have hcomp := quantum_sos_compression n q A (1-c) (by linarith) (by linarith) hA
    (supported_cutoff_from_complement n q A c hR)
  have hprod := compression_fraction_ge_product (Fintype.card (Cube n)) A.card c
    (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hA.card_pos)
    (by exact_mod_cast Finset.card_le_univ A) hc hc1
  have hb : BddAbove (Set.range (sosError V)) := by
    refine ⟨1,?_⟩
    rintro e ⟨f,rfl⟩
    exact csInf_le (sosFeasibleErrors_bddBelow V f) (quantum_sos_one_feasible n q f)
  have hsup := le_csSup hb
    (show sosError V (fun x=>decide (x∈A))∈Set.range (sosError V) from ⟨_,rfl⟩)
  apply hprod.trans
  apply le_trans _ hsup
  convert hcomp using 1 <;> ring

#print axioms worstSOSError_ge_restricted
end AiMath.Quantum
