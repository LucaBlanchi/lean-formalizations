module
public import Proofs.Volume.Cables
public import Proofs.Volume.DiagonalCode
@[expose] public noncomputable section
namespace ZeroSeminorm.Vol
open Function Set Filter Real
open scoped Topology

open Words Primrec FreeGroup
open scoped commutatorElement

def equation (x y : W) := x ++ invRev y
lemma equation_pr : Primrec₂ equation := Primrec₂.mk (list_append.comp fst (inverse_pr.comp snd))

def extra (L i d : ℕ) (w : W) : Prop :=
  w = equation (slot 2 i ++ slot 3 i) (slot 3 i ++ slot 4 i ++ slot 3 i ++ slot 2 i) ∨
  w = equation (slot 2 i ++ slot 4 i) (slot 4 i ++ slot 3 i ++ slot 2 i) ∨
  w = equation (slot 0 i) (repeatW (slot 2 i) (L*(d+1)+1)) ∨
  w = equation (slot 1 i) (commW (slot 3 i) (slot 4 i))

def rel (L : ℕ) : Set W := {w | ∃ i : ℕ,
    w = commW (slot 0 i) (slot 1 i) ∨ ∃ d ∈ out i, extra L i d w}

lemma rel_ce (L : ℕ) : CE (rel L) := by
  let Z := W × ℕ × ℕ × ℕ
  let test (p : Z) :=
    p.1 = commW (slot 0 p.2.1) (slot 1 p.2.1) ∨
      Nat.Partrec.Code.evaln p.2.2.2 (machine p.2.1) p.2.1 = some p.2.2.1 ∧ extra L p.2.1 p.2.2.1 p.1
  have pm : Primrec machine := option_getD_default.comp (Primrec.decode.comp (snd.comp unpair))
  have p : Primrec (fun a : Z => a.2.1) := fst.comp snd
  have d : Primrec (fun a : Z => a.2.2.1) := fst.comp (snd.comp snd)
  have f (i : ℕ) := (slot_pr i).comp p
  have m := Nat.Partrec.Code.primrec_evaln.comp (((snd.comp (snd.comp snd)).pair (pm.comp p)).pair p)
  have len := nat_add.comp (nat_mul.comp (const L) (nat_add.comp d (const 1))) (const 1)
  have pr : PrimrecPred test := (Primrec.eq.comp fst (commW_pr.comp (f 0) (f 1))).or
    ((Primrec.eq.comp m (option_some.comp d)).and
      ((Primrec.eq.comp fst (equation_pr.comp (list_append.comp (f 2) (f 3))
        (list_append.comp (list_append.comp (list_append.comp (f 3) (f 4)) (f 3)) (f 2)))).or
      ((Primrec.eq.comp fst (equation_pr.comp (list_append.comp (f 2) (f 4))
        (list_append.comp (list_append.comp (f 4) (f 3)) (f 2)))).or
      ((Primrec.eq.comp fst (equation_pr.comp (f 0) (repeatW_pr.comp (f 2) len))).or
        (Primrec.eq.comp fst (equation_pr.comp (f 1) (commW_pr.comp (f 3) (f 4))))))))
  refine ⟨_,inferInstance,_,pr,?_⟩
  intro w
  constructor
  · rintro ⟨i,h|⟨j,h,e⟩⟩
    · exact ⟨(i,0,0),Or.inl h⟩
    obtain ⟨t,ht⟩ := Nat.Partrec.Code.evaln_complete.mp h
    exact ⟨(i,j,t),Or.inr ⟨ht,e⟩⟩
  rintro ⟨⟨i,j,t⟩,h|⟨h,e⟩⟩
  · exact ⟨i,Or.inl h⟩
  exact ⟨i,Or.inr ⟨j,Nat.Partrec.Code.evaln_sound h,e⟩⟩

end ZeroSeminorm.Vol
