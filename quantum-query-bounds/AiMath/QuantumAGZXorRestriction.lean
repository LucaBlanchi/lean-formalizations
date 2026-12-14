module

public import AiMath.QuantumAGZRestrictions

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.BitString PaperLib.QueryComplexity

 def agzDiagonal {n : ℕ} (f : Cube (n+1)→Bool) (i : Fin (n+1)) (k : Fin n) : Cube n→Bool :=
  fun y=>f (i.insertNth (y k) y)

 def agzDiagonalEquiv {n : ℕ} (i : Fin (n+1)) (k : Fin n) :
    Cube n≃{x : Cube (n+1)//x i=x (i.succAbove k)} where
  toFun y := ⟨i.insertNth (y k) y,by simp⟩
  invFun x := i.removeNth x.1
  left_inv y := Fin.removeNth_insertNth _ _ _
  right_inv x := by
    apply Subtype.ext
    change i.insertNth (x.1 (i.succAbove k)) (i.removeNth x.1)=x.1
    rw [←x.property,Fin.insertNth_self_removeNth]

 theorem agzDiagonal_isNeedle_iff {n : ℕ} (f : Cube (n+1)→Bool)
    (i : Fin (n+1)) (k : Fin n) :
    IsNeedle (agzDiagonal f i k)↔IsNeedle (fun x : {x : Cube (n+1)//x i=x (i.succAbove k)}=>f x.1) := by
  have hh := isNeedle_equiv_iff (agzDiagonalEquiv i k) (agzDiagonal f i k)
  have he : (fun x : {x : Cube (n+1)//x i=x (i.succAbove k)}=>
      agzDiagonal f i k ((agzDiagonalEquiv i k).symm x))=(fun x=>f x.1) := by
    funext x
    change f (i.insertNth (x.1 (i.succAbove k)) (i.removeNth x.1))=f x.1
    rw [←x.property,Fin.insertNth_self_removeNth]
  rw [he] at hh
  exact hh.symm

/-- One Deutsch query decides whether the identified bits differ. The
remaining readout is executed only in the equal-bit branch. -/
theorem readout_of_xor_diagonal {n T : ℕ} (f : Cube (n+1)→Bool)
    (i : Fin (n+1)) (k : Fin n) (b : Bool)
    (hcross : ∀x,x i≠x (i.succAbove k)→f x=b)
    (hdiag : ReadoutComputableInMod 2 (agzDiagonal f i k) T) :
    ReadoutComputableInMod 2 f (T+1) := by
  have hbranch : ∀a : Bool,ReadoutComputableInMod 2
      (fun x : Cube (n+1)=>if a then b else agzDiagonal f i k (x ∘i.succAbove)) T := by
    intro a
    cases a with
    | false => simpa using hdiag.subinstance i.succAboveEmb
    | true => simpa using (readoutComputableInMod_const b).pad (Nat.zero_le T)
  have hh := (readoutComputableInMod_xor_of_two_dvd (d:=2) (by decide) i (i.succAbove k)).bind hbranch
  have he : (fun x : Cube (n+1)=>if x i !=x (i.succAbove k) then b else
      agzDiagonal f i k (x ∘i.succAbove))=f := by
    funext x
    by_cases hxi : x i=x (i.succAbove k)
    · have hnot : (x i !=x (i.succAbove k))=false := by simp [hxi]
      rw [hnot]
      change f (i.insertNth (x (i.succAbove k)) (i.removeNth x))=f x
      rw [←hxi,Fin.insertNth_self_removeNth]
    · have hyes : (x i !=x (i.succAbove k))=true := by cases hi : x i <;> cases hj : x (i.succAbove k) <;> simp_all
      rw [hyes]
      exact (hcross x hxi).symm
  rw [he,Nat.add_comm 1 T] at hh
  exact hh

#print axioms readout_of_xor_diagonal
end AiMath.Quantum
