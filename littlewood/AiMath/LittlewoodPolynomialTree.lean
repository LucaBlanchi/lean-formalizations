module

public import AiMath.LittlewoodDenseExposure
public import AiMath.LittlewoodLocalTest
public import AiMath.LittlewoodHistory
public import AiMath.LittlewoodFixedParity

@[expose] public section

namespace AiMath.Littlewood
open scoped Classical

/-- The four raw bits at a dense-factor reveal. -/
noncomputable def fourBitsEquiv : Fin 16 ≃ FourBits :=
  (finCongr (show 16 = Fintype.card FourBits by decide)).trans
    (Fintype.equivFin FourBits).symm

lemma samples_nodup : samples.Nodup := by decide

lemma samples_finset : samples.toFinset = Finset.univ := by
  ext x
  simp [mem_samples x]

lemma fourBits_filter_card (p : FourBits → Bool) :
    (Finset.univ.filter (fun k : Fin 16 => p (fourBitsEquiv k))).card =
      (samples.filter p).length := by
  have he : (Finset.univ.filter (fun k : Fin 16 => p (fourBitsEquiv k))).card =
      (Finset.univ.filter (fun x : FourBits => p x)).card :=
    Finset.card_equiv fourBitsEquiv (by intro i; simp)
  rw [he, ← samples_finset, ← List.toFinset_filter]
  exact List.toFinset_card_of_nodup (samples_nodup.filter _)

/-- Reveals are strictly before the middle coefficient of both factors. -/
abbrev RevealIndex (d e : ℕ) := { j : ℕ // 0<j ∧ 2*j<d ∧ 2*j<e }

def revealCap {d e : ℕ} (T : Finset ℕ) (j : RevealIndex d e) : ℕ :=
  if j.val ∈ T then 16 else 12

/-- For fixed exceptional prescriptions this is an actual adaptive tree on
polynomial lift bits. The right side at a node is computed before its four
fresh bits are assigned. Exceptional steps impose no test. -/
noncomputable def polynomialTree {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool) (T : Finset ℕ)
    (rpl rph rql rqh : ℕ → ZMod 8) :
    (js : List (RevealIndex d e)) → (Fin d → Bool) → (Fin e → Bool) →
      BoundedExposure 16 (js.map (revealCap T))
  | [], _, _ => .leaf true
  | j::js, u, v => .node
      (Finset.univ.filter fun k : Fin 16 => j.val ∈ T ∨
        (signCurrent (revealedProducts a u b v j.val j.property.1
          j.property.2.1 j.property.2.2 (fourBitsEquiv k)) : ZMod 8) =
          polynomialPrescriptionRhs a u b v j.val T rpl rph rql rqh)
      (fun k => polynomialTree a b T rpl rph rql rqh js
        (revealWord u j.val j.property.1 j.property.2.1
          ((fourBitsEquiv k).1,(fourBitsEquiv k).2.1))
        (revealWord v j.val j.property.1 j.property.2.2
          ((fourBitsEquiv k).2.2.1,(fourBitsEquiv k).2.2.2)))

/-- Local 3/4 bounds imply validity of the polynomial tree for every history.
The oddness premise is explicitly required for each tested index; no claim
about the final competitor event is smuggled into this premise. -/
theorem polynomialTree_valid {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool)
    (ha : ∀ h : 0<d, a ⟨0,h⟩=true) (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (RevealIndex d e))
    (ho : ∀ j ∈ js, j.val ∉ T → ∀ u v,
      OddResidues (revealedProducts a u b v j.val j.property.1
        j.property.2.1 j.property.2.2 (false,false,false,false)))
    (u : Fin d → Bool) (v : Fin e → Bool) :
    BoundedValid (polynomialTree a b T rpl rph rql rqh js u v) := by
  induction js generalizing u v with
  | nil => trivial
  | cons j js ih =>
    constructor
    · by_cases hjT : j.val ∈ T
      · simp only [revealCap, hjT, reduceIte]
        exact (Finset.card_le_univ _).trans_eq (by decide)
      · simp only [revealCap, hjT, reduceIte]
        have hd0 : 0<d := by have h := j.property.2.1; omega
        have he0 : 0<e := by have h := j.property.2.2; omega
        have hf : (fun x : FourBits =>
            (signCurrent (revealedProducts a u b v j.val j.property.1
              j.property.2.1 j.property.2.2 x) : ZMod 8) ==
                polynomialPrescriptionRhs a u b v j.val T rpl rph rql rqh) =
            (fun x : FourBits => (signCurrent (affineResidues
              (revealedProducts a u b v j.val j.property.1 j.property.2.1
                j.property.2.2 (false,false,false,false)) x) : ZMod 8) ==
                polynomialPrescriptionRhs a u b v j.val T rpl rph rql rqh) := by
          funext x
          rw [revealedProducts_eq_affine a u b v j.val j.property.1
            j.property.2.1 j.property.2.2 (ha hd0) (hb he0) x]
        have htest : (samples.filter (fun x =>
          (signCurrent (revealedProducts a u b v j.val j.property.1
            j.property.2.1 j.property.2.2 x) : ZMod 8) ==
              polynomialPrescriptionRhs a u b v j.val T rpl rph rql rqh)).length ≤ 12 := by
          rw [hf]
          exact affine_local_test_mod_eight _ (ho j (by simp) hjT u v) _
        have hc := fourBits_filter_card (fun x =>
          (signCurrent (revealedProducts a u b v j.val j.property.1
            j.property.2.1 j.property.2.2 x) : ZMod 8) ==
              polynomialPrescriptionRhs a u b v j.val T rpl rph rql rqh)
        simpa [hjT] using hc.trans_le htest
    · intro k
      exact ih (fun j hj => ho j (by simp [hj])) _ _

/-- Exact finite counting bound, with factor 16 at exceptional reveals and
factor 12 at every other reveal. -/
theorem polynomialTree_count {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool)
    (ha : ∀ h : 0<d, a ⟨0,h⟩=true) (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (RevealIndex d e))
    (ho : ∀ j ∈ js, j.val ∉ T → ∀ u v,
      OddResidues (revealedProducts a u b v j.val j.property.1
        j.property.2.1 j.property.2.2 (false,false,false,false)))
    (u : Fin d → Bool) (v : Fin e → Bool) :
    acceptedCount (polynomialTree a b T rpl rph rql rqh js u v) ≤
      (js.map (revealCap T)).prod :=
  bounded_exposure_count _ (polynomialTree_valid a b ha hb T rpl rph rql rqh js ho u v)

/-- The oddness hypothesis can be checked once over the fixed binary
factors. It does not impose any condition on sampled histories. -/
theorem polynomialTree_count_fixed_parity {d e : ℕ}
    (a : Fin d → Bool) (b : Fin e → Bool)
    (ha : ∀ h : 0<d, a ⟨0,h⟩=true) (hb : ∀ h : 0<e, b ⟨0,h⟩=true)
    (T : Finset ℕ) (rpl rph rql rqh : ℕ → ZMod 8)
    (js : List (RevealIndex d e))
    (ho : ∀ j ∈ js, j.val ∉ T → FixedOdd a b j.val)
    (u : Fin d → Bool) (v : Fin e → Bool) :
    acceptedCount (polynomialTree a b T rpl rph rql rqh js u v) ≤
      (js.map (revealCap T)).prod := by
  apply polynomialTree_count a b ha hb T rpl rph rql rqh js
  intro j hj hjT u' v'
  have hd0 : 0<d := by have h := j.property.2.1; omega
  have he0 : 0<e := by have h := j.property.2.2; omega
  exact (revealedProducts_odd_iff a u' b v' j.val j.property.1
    j.property.2.1 j.property.2.2 (ha hd0) (hb he0) _).mpr (ho j hj hjT)

#print axioms polynomialTree_count_fixed_parity
#print axioms polynomialTree_valid
#print axioms polynomialTree_count
end AiMath.Littlewood
