module

public import AiMath.QuantumAGZMixedFaces

@[expose] public section

namespace AiMath.Quantum

def agzInputMask {n : ℕ} (b x : Cube n) : Cube n := fun i=>xor (x i) (b i)

 theorem agzInputMask_involutive {n : ℕ} (b : Cube n) : Function.Involutive (agzInputMask b) := by
  intro x
  funext i
  cases hx : x i <;> cases hb : b i <;> simp [agzInputMask,hx,hb]

 def agzMaskEquiv {n : ℕ} (b : Cube n) : Cube n≃Cube n :=
  Function.Involutive.toPerm (agzInputMask b) (agzInputMask_involutive b)

 def agzNormalizeFunction {n : ℕ} (f : Cube n→Bool) (b : Cube n) (c : Bool) : Cube n→Bool :=
  fun x=>if c then f (agzInputMask b x) else !(f (agzInputMask b x))

 theorem agzNormalize_isNeedle_iff {n : ℕ} (f : Cube n→Bool) (b : Cube n) (c : Bool) :
    IsNeedle (agzNormalizeFunction f b c)↔IsNeedle f := by
  have hh : IsNeedle (fun x=>f (agzInputMask b x))↔IsNeedle f :=
    isNeedle_equiv_iff (agzMaskEquiv b) f
  cases c with
  | true => exact hh
  | false => exact (isNeedle_complement_iff _).trans hh

/-- Normalize all chosen faces simultaneously by coordinate masks and one
output negation. The point data and orientation are transported explicitly. -/
theorem agz_normalized_face_data {n : ℕ} (f : Cube n→Bool) (b : Cube n) (c : Bool)
    (hfaces : ∀i,FaceNeedle f i (b i) c) :
    Nonempty (ZeroFaceNeedleData n (agzNormalizeFunction f b c)) := by
  classical
  choose p hpi hp using hfaces
  refine ⟨{ point :=fun i=>agzInputMask b (p i), on_face :=?_, values :=?_ }⟩
  · intro i
    change xor (p i i) (b i)=false
    rw [hpi i]
    cases b i <;> rfl
  · intro i x hxi
    have hmaski : agzInputMask b x i=b i := by
      change xor (x i) (b i)=b i
      rw [hxi]
      cases b i <;> rfl
    have hh := hp i (agzInputMask b x) hmaski
    have heq : agzInputMask b x=p i↔x=agzInputMask b (p i) := by
      constructor
      · intro he
        have hs := congrArg (agzInputMask b) he
        rwa [agzInputMask_involutive b x] at hs
      · intro he
        rw [he,agzInputMask_involutive b (p i)]
    change (if c then f (agzInputMask b x) else !(f (agzInputMask b x)))=
      if x=agzInputMask b (p i) then false else true
    rw [hh]
    simp only [heq]
    cases c <;> by_cases hx : x=agzInputMask b (p i) <;> simp [hx]

#print axioms agz_normalized_face_data
end AiMath.Quantum
