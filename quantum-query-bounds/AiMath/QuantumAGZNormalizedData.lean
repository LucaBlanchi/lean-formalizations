module

public import AiMath.QuantumAGZRestrictions
public import AiMath.QuantumAGZNormalizeFaces
public import AiMath.QuantumAGZFaceCompatibility

@[expose] public section

namespace AiMath.Quantum
open Cslib Cslib.BitString PaperLib.QueryComplexity

/-- Selected exceptional faces have a common orientation. No uniqueness of
the selected coordinate value is assumed or needed. -/
theorem agz_normalized_data_of_faces {n : ℕ} (hn : 4≤n) (f : Cube n→Bool)
    (hfaces : ∀i,∃b c,FaceNeedle f i b c) :
    ∃b : Cube n,∃c : Bool,Nonempty (ZeroFaceNeedleData n (agzNormalizeFunction f b c)) := by
  classical
  choose b c hc using hfaces
  let i₀ : Fin n := ⟨0,by omega⟩
  have he (i : Fin n) : c i=c i₀ := by
    by_cases hi : i=i₀
    · rw [hi]
    · exact faceNeedle_baselines_agree hn f i i₀ (Ne.symm hi) (b i) (b i₀) (c i) (c i₀) (hc i) (hc i₀)
  refine ⟨b,c i₀,agz_normalized_face_data f b (c i₀) (fun i=>?_)⟩
  rw [←he i]
  exact hc i

 theorem agz_normalized_data_of_restriction_needles {n : ℕ} (hn : 4≤n+1)
    (f : Cube (n+1)→Bool) (hfaces : ∀i,∃b,IsNeedle (agzRestriction f i b)) :
    ∃b : Cube (n+1),∃c : Bool,Nonempty (ZeroFaceNeedleData (n+1) (agzNormalizeFunction f b c)) := by
  apply agz_normalized_data_of_faces hn f
  intro i
  obtain ⟨b,hb⟩ := hfaces i
  obtain ⟨c,hc⟩ := (isNeedle_restriction_iff_face f i b).mp hb
  exact ⟨b,c,hc⟩

 theorem readout_of_normalization {n T : ℕ} (f : Cube n→Bool) (b : Cube n) (c : Bool)
    (h : ReadoutComputableInMod 2 (agzNormalizeFunction f b c) T) :
    ReadoutComputableInMod 2 f T := by
  have hh := h.compXorMask b
  change ReadoutComputableInMod 2 (fun x=>agzNormalizeFunction f b c (agzInputMask b x)) T at hh
  have hi (x : Cube n) : agzInputMask b (agzInputMask b x)=x := agzInputMask_involutive b x
  cases c with
  | true => simpa [agzNormalizeFunction,hi] using hh
  | false =>
    have hm := hh.map Bool.not
    simpa [Function.comp_def,agzNormalizeFunction,hi] using hm

#print axioms agz_normalized_data_of_restriction_needles
#print axioms readout_of_normalization
end AiMath.Quantum
