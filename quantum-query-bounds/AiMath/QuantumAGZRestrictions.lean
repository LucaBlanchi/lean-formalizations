module

public import AiMath.QuantumAGZNeedles
public import AiMath.QuantumAGZVendor.PaperLib.Computability.QueryComplexity.ExactQuantumComposition
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.BitString PaperLib.QueryComplexity

 def agzRestriction {n : ℕ} (f : Cube (n+1)→Bool) (i : Fin (n+1)) (b : Bool) : Cube n→Bool :=
  fun y=>f (i.insertNth b y)

 theorem agz_restrict_reconstruct {n : ℕ} (f : Cube (n+1)→Bool) (i : Fin (n+1)) (x : Cube (n+1)) :
    agzRestriction f i (x i) (x ∘i.succAbove)=f x := by
  change f (i.insertNth (x i) (i.removeNth x))=f x
  rw [Fin.insertNth_self_removeNth]

/-- The classical first-bit branch is realized by the proved adaptive exact
readout composition, with one additional standard bit query. -/
theorem readout_of_restrictions {n T : ℕ} (f : Cube (n+1)→Bool) (i : Fin (n+1))
    (h : ∀b,ReadoutComputableInMod 2 (agzRestriction f i b) T) :
    ReadoutComputableInMod 2 f (T+1) := by
  letI : NeZero (n+1) := ⟨by omega⟩
  have hb (b : Bool) : ReadoutComputableInMod 2
      (fun x : Cube (n+1)=>agzRestriction f i b (x ∘i.succAbove)) T :=
    (h b).subinstance i.succAboveEmb
  have hh := (readoutComputableInMod_coord (d:=2) (by omega) i).bind hb
  have he : (fun x : Cube (n+1)=>agzRestriction f i (x i) (x ∘i.succAbove))=f :=
    funext (agz_restrict_reconstruct f i)
  rw [he,Nat.add_comm 1 T] at hh
  exact hh

 theorem isNeedle_restriction_iff_face {n : ℕ} (f : Cube (n+1)→Bool)
    (i : Fin (n+1)) (b : Bool) :
    IsNeedle (agzRestriction f i b)↔∃c,FaceNeedle f i b c := by
  classical
  rw [isNeedle_iff_indicator]
  constructor
  · rintro ⟨y,c,hy⟩
    refine ⟨c,i.insertNth b y,(by simp),fun x hx=>?_⟩
    have he : i.insertNth b (i.removeNth x)=x := by
      rw [←hx,Fin.insertNth_self_removeNth]
    have hh := hy (i.removeNth x)
    change f (i.insertNth b (i.removeNth x))=_ at hh
    rw [he] at hh
    have heq : i.removeNth x=y↔x=i.insertNth b y := by
      constructor
      · intro hxy; rw [←he,hxy]
      · intro hxy; rw [hxy,Fin.removeNth_insertNth]
    simpa only [heq] using hh
  · rintro ⟨c,p,hpi,hp⟩
    refine ⟨i.removeNth p,c,fun y=>?_⟩
    have hh := hp (i.insertNth b y) ((by simp))
    have heq : i.insertNth b y=p↔y=i.removeNth p := by
      constructor
      · intro he; simpa using congrArg (i.removeNth) he
      · intro he; rw [he,←hpi,Fin.insertNth_self_removeNth]
    simpa only [agzRestriction,heq] using hh

#print axioms readout_of_restrictions
#print axioms isNeedle_restriction_iff_face
end AiMath.Quantum
