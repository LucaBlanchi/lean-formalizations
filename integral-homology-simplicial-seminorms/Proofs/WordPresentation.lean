module

public import Proofs.WordGroup

@[expose] public section

namespace ZeroSeminorm.Words

open Primrec FreeGroup

variable {α G : Type} [Group G] [Primcodable α] [DecidableEq α]

theorem normal_test {S : Set (RawWord α)} (h : CE S) :
    CE (fun w : RawWord α => FreeGroup.mk w ∈ Subgroup.normalClosure (FreeGroup.mk '' S)) := by
  have t : CE (fun p : Factor α × RawWord α × List (Factor α) => p.1.2.1 ∈ S) :=
    h.comp (fst.comp (snd.comp fst))
  have g : PrimrecPred (fun p : RawWord α × List (Factor α) =>
      FreeGroup.reduce (formalProd p.2) = FreeGroup.reduce p.1) :=
    Primrec.eq.comp (reduce_pr.comp (prod_pr.comp snd)) (reduce_pr.comp fst)
  refine ((t.allList snd).and (basic g)).ex.of_iff ?_
  intro w
  simp only [normal_iff]
  apply exists_congr
  intro l
  exact and_congr_right (fun _ => ⟨fun e => by rw [← reduce.self (L:=w),← reduce.self
    (L:=formalProd l),e],fun e => congrArg FreeGroup.toWord e⟩)

def rawName (α : Type) [Primcodable α] (n : ℕ) : RawWord α :=
  (Encodable.decode n).getD default

omit [DecidableEq α] in
theorem rawName_pr : Primrec (rawName α) := option_getD_default.comp Primrec.decode

def decoding (S : Set (RawWord α)) (e : G ≃* PresentedGroup (FreeGroup.mk '' S))
    (n : ℕ) := e.symm (PresentedGroup.mk _ (FreeGroup.mk (rawName α n)))

theorem effective {S : Set (RawWord α)} (e : G ≃* PresentedGroup (FreeGroup.mk '' S)) (h : CE S) :
    ∃ A : Names G, A.read = decoding S e := by
  refine ⟨⟨decoding S e,?_,?_⟩,rfl⟩
  · intro x
    obtain ⟨y,hy⟩ := PresentedGroup.mk_surjective _ (e x)
    refine ⟨Encodable.encode y.toWord,?_⟩
    simp [decoding,rawName,Encodable.encodek,mk_toWord,hy]
  · have R : Primrec (fun p : ℕ × ℕ => invRev (rawName α p.1) ++ rawName α p.2) :=
      list_append.comp (inverse_pr.comp (rawName_pr.comp fst)) (rawName_pr.comp snd)
    refine ((normal_test h).comp
      (list_append.comp (R.comp fst) (inverse_pr.comp (R.comp snd)))).of_iff ?_
    intro p
    simp only [← PresentedGroup.mk_eq_one_iff,← mul_mk,← inv_mk,decoding]
    rw [_root_.map_mul,_root_.map_inv,mul_inv_eq_one]
    rw [← e.symm.injective.eq_iff]
    simp only [_root_.map_mul,_root_.map_inv]

omit [DecidableEq α] in
theorem finite_test {s : Set α} (hs : s.Finite) : PrimrecPred (fun a => a ∈ s) := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact (Primrec.eq.comp (const 1) (const 0)).of_eq (by simp)
  | @insert x s _ _ ih => exact ((Primrec.eq.comp Primrec.id (const x)).or ih).of_eq (by simp)

theorem effective_fp (G : Type) [Group G] [Group.IsFinitelyPresented G] : Nonempty (Names G) := by
  obtain ⟨n,S,h,⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G:=G)
  let W := FreeGroup.toWord '' S
  have hW : FreeGroup.mk '' W = S := by
    simp only [W,Set.image_image,mk_toWord,Set.image_id']
  have E : Nonempty (G ≃* PresentedGroup (FreeGroup.mk '' W)) := by rw [hW]; exact ⟨e⟩
  obtain ⟨e'⟩ := E
  obtain ⟨A,_⟩ := effective e' (basic (finite_test (h.image FreeGroup.toWord)))
  exact ⟨A⟩

end ZeroSeminorm.Words
