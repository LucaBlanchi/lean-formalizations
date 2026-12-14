module

public import AiMath.QuantumHammingAmplificationExact
public import AiMath.QuantumHammingRadialWalk

@[expose] public section

namespace AiMath.Quantum.Hamming
open Cslib Cslib.Quantum PaperLib.QueryComplexity
open Papers.arxiv_2608_00741
attribute [local instance] Classical.propDecidable

/-- Copy the known acceptance predicate to a fresh flag, reversibly.
The amplitude-amplification ancilla alone is not an acceptance flag. -/
def predicateFlagEquiv {κ:Type*} (p:κ→Bool) : Bool×κ≃Bool×κ where
  toFun q:=(Bool.xor q.1 (p q.2),q.2)
  invFun q:=(Bool.xor q.1 (p q.2),q.2)
  left_inv q:=by
    rcases q with ⟨b,i⟩
    change ((b ^^ p i) ^^ p i,i)=(b,i)
    simp [Bool.xor_assoc]
  right_inv q:=by
    rcases q with ⟨b,i⟩
    change ((b ^^ p i) ^^ p i,i)=(b,i)
    simp [Bool.xor_assoc]

noncomputable def predicateFlagUnitary {κ:Type*} [Fintype κ] (p:κ→Bool) :
    EuclideanSpace ℂ (Bool×κ)≃ₗᵢ[ℂ]EuclideanSpace ℂ (Bool×κ) :=
  reindexUnitary (predicateFlagEquiv p)

 theorem predicateFlagUnitary_pass_slice {κ:Type*} [Fintype κ] (p:κ→Bool)
    (v:EuclideanSpace ℂ κ) :
    condState true (predicateFlagUnitary p (prodState (ket false) v))=predProj p v := by
  ext i
  rw [condState_apply, predicateFlagUnitary, reindexUnitary_apply, prodState_apply]
  change (ket false).ofLp (Bool.xor true (p i))*v.ofLp i=(predProj p v).ofLp i
  rw [predProj_apply]
  cases hp:p i <;>simp [hp,ket_apply]

 theorem predicateFlagUnitary_fail_slice {κ:Type*} [Fintype κ] (p:κ→Bool)
    (v:EuclideanSpace ℂ κ) :
    condState false (predicateFlagUnitary p (prodState (ket false) v))=v-predProj p v := by
  ext i
  rw [condState_apply, predicateFlagUnitary, reindexUnitary_apply, prodState_apply]
  change (ket false).ofLp (Bool.xor false (p i))*v.ofLp i=v.ofLp i-(predProj p v).ofLp i
  rw [predProj_apply]
  cases hp:p i <;>simp [hp,ket_apply]

noncomputable def preparationCoinReset (n:ℕ) :
    EuclideanSpace ℂ (PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (PreparationPort n) :=
  tensorUnitary (LinearIsometryEquiv.refl ℂ _) (matchingFreeCoin n)

/-- Old flags are never touched. The fresh flag records the FULL predicate
Pi. On its passing component only, a known coin flip restores the up coin.
The local AA ancilla remains stored and is not reset or postselected. -/
noncomputable def flaggedPreparation (n:ℕ) :
    EuclideanSpace ℂ (Bool×PreparationPort n)≃ₗᵢ[ℂ]EuclideanSpace ℂ (Bool×PreparationPort n) :=
  (predicateFlagUnitary (preparationSuccessPredicate n)).trans
    (ctrlUnitary (fun flag=>if flag then preparationCoinReset n else LinearIsometryEquiv.refl ℂ _))

 theorem flaggedPreparation_pass_slice (n j:ℕ) (x:Cube n)
    (v:EuclideanSpace ℂ (PreparationPort n)) (amp:ℂ)
    (h:predProj (preparationSuccessPredicate n) v=
      amp •preparationRadialState n j x true false) :
    condState true (flaggedPreparation n (prodState (ket false) v))=
      amp •preparationRadialState n j x true true := by
  change condState true (ctrlUnitary (fun flag:Bool=>if flag then preparationCoinReset n else LinearIsometryEquiv.refl ℂ _)
    (predicateFlagUnitary (preparationSuccessPredicate n) (prodState (ket false) v)))=_
  rw [condState_ctrlUnitary]
  change preparationCoinReset n (condState true (predicateFlagUnitary _ _))=_
  rw [predicateFlagUnitary_pass_slice,h,map_smul]
  congr 1
  change tensorUnitary (LinearIsometryEquiv.refl ℂ _) (matchingFreeCoin n)
    (prodState (ket true) (matchingRadialPhysicalState n j x false))=_
  rw [tensorUnitary_prodState,matchingFreeCoin_radialState]
  rfl

/-- Old history labels are conserved by a controlled unitary. Therefore a
failed old history cannot return to the enlarged all-pass subspace, without
conditioning the program on that history. -/
theorem controlled_fresh_flag_no_reentry {ι κ:Type*} [Fintype ι] [Fintype κ]
    (oldGood:ι→Bool)
    (U:ι→EuclideanSpace ℂ (Bool×κ)≃ₗᵢ[ℂ]EuclideanSpace ℂ (Bool×κ))
    (v:EuclideanSpace ℂ (ι×(Bool×κ))) :
    predProj (fun q:ι×(Bool×κ)=>oldGood q.1&&q.2.1) (ctrlUnitary U v)=
      predProj (fun q:ι×(Bool×κ)=>oldGood q.1&&q.2.1)
        (ctrlUnitary U (predProj (fun q:ι×(Bool×κ)=>oldGood q.1) v)) := by
  ext q
  rw [predProj_apply,predProj_apply]
  cases ho:oldGood q.1 with
  | false=>simp [ho]
  | true=>
    have he:condState q.1 (predProj (fun q:ι×(Bool×κ)=>oldGood q.1) v)=condState q.1 v := by
      ext i
      change (predProj (fun q:ι×(Bool×κ)=>oldGood q.1) v).ofLp (q.1,i)=v.ofLp (q.1,i)
      rw [predProj_apply]
      simp [ho]
    change (if true&&q.2.1 then (U q.1 (condState q.1 v)).ofLp q.2 else 0)=
      (if true&&q.2.1 then
        (U q.1 (condState q.1 (predProj (fun q:ι×(Bool×κ)=>oldGood q.1) v))).ofLp q.2 else 0)
    rw [he]

#print axioms predicateFlagUnitary_pass_slice
#print axioms flaggedPreparation_pass_slice
#print axioms controlled_fresh_flag_no_reentry
end AiMath.Quantum.Hamming
