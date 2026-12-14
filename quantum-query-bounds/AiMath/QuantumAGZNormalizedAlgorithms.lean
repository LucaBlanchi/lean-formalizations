module

public import AiMath.QuantumAGZAllOneFaces
public import AiMath.QuantumAGZNAE
public import AiMath.QuantumAGZThreshold

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.BitString PaperLib.QueryComplexity

 theorem agzZeroCoordinates_card {n : ℕ} (x : Cube n) :
    (agzZeroCoordinates x).card=n-weight x := by
  simpa [agzZeroCoordinates] using card_filter_eq_false_eq_card_sub_weight x

 theorem readout_normalized_all_zero (n : ℕ) (f : Cube (n+1)→Bool)
    (D : ZeroFaceNeedleData (n+1) f) (hzero : ∀i j,j≠i→D.point i j=false)
    (hnot : ¬IsNeedle f) : ReadoutComputableInMod 2 f n := by
  have h01 : (fun _ : Fin (n+1)=>false)≠(fun _=>true) := by
    intro hh
    have hi := congrFun hh (Fin.last n)
    cases hi
  have hf0 : f (fun _=>false)=false := by
    simpa using D.all_zero_values hzero (fun _=>false) h01
  have hf1 : f (fun _=>true)=false := by
    cases hh : f (fun _=>true) with
    | false => rfl
    | true =>
      apply (hnot ?_).elim
      refine ⟨(fun _=>false),true,by simpa using hf0,fun x hx=>?_⟩
      by_cases hx1 : x=(fun _=>true)
      · simpa [hx1] using hh
      · simpa [hx] using D.all_zero_values hzero x hx1
  have he : f=agzNAE (n+1) := by
    funext x
    by_cases hx1 : x=(fun _=>true)
    · subst x; simp [agzNAE,hf1]
    · have hh := D.all_zero_values hzero x hx1
      by_cases hx0 : x=(fun _=>false) <;> simp [agzNAE,hx0,hx1] at hh ⊢ <;> exact hh
  rw [he]
  exact readout_nae n

 theorem readout_normalized_all_one (n : ℕ) (hn : 3≤n+1) (f : Cube (n+1)→Bool)
    (D : ZeroFaceNeedleData (n+1) f) (hone : ∀i j,j≠i→D.point i j=true) :
    ReadoutComputableInMod 2 f n := by
  have houtside (x : Cube (n+1)) (hx : x≠(fun _=>true)) :
      f x=if weight x=n then false else true := by
    have hh := D.all_one_values hone x hx
    have hw := weight_le_length x
    rw [agzZeroCoordinates_card] at hh
    have he : n+1-weight x=1↔weight x=n := by omega
    simpa only [he] using hh
  cases hf1 : f (fun _=>true) with
  | true =>
    have he : f=(fun x=> !(exactFun (n+1) n x)) := by
      funext x
      by_cases hx : x=(fun _=>true)
      · subst x
        simp [exactFun,weight,hf1]
      · rw [houtside x hx]
        by_cases hw : weight x=n <;> simp [exactFun,hw]
    letI : NeZero (n+1) := ⟨by omega⟩
    have hh := (readoutComputableInMod_exact (n:=n+1) (k:=n) (by omega)).map Bool.not
    have hbudget : max n (n+1-n)=n := by omega
    rw [hbudget] at hh
    rw [he]
    exact hh
  | false =>
    have he : f=(fun x : Cube (n+1)=> !(decide (n≤weight x))) := by
      funext x
      by_cases hx : x=(fun _=>true)
      · subst x
        simp [weight,hf1]
      · rw [houtside x hx]
        have hz := (agzZeroCoordinates_nonempty x hx).card_pos
        rw [agzZeroCoordinates_card] at hz
        have hw : weight x<n+1 := by omega
        by_cases heq : weight x=n
        · simp [heq]
        · have hlt : weight x<n := by omega
          simp [heq,show ¬n≤weight x by omega]
    have hh := (readout_threshold_predecessor (n+1) hn).map Bool.not
    have hbudget : n+1-1=n := by omega
    simp only [hbudget] at hh
    rw [he]
    exact hh

#print axioms readout_normalized_all_zero
#print axioms readout_normalized_all_one
end AiMath.Quantum
