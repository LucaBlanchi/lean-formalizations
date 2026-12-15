module

public import Matrices.PrescribedValuationPivot
public import Matrices.AdelicAdditiveFiniteStab
public import Matrices.AdelicAdditiveFinite

@[expose] public section

namespace Matrices.Prescribed
open Matrix NumberField IsDedekindDomain
noncomputable section

abbrev FinRing (K : Type) [Field K] [NumberField K] := FiniteAdeleRing (𝓞 K) K

variable {K : Type} [Field K] [NumberField K] {a n : ℕ}

def finVal (v : HeightOneSpectrum (𝓞 K)) : FinRing K →+* v.adicCompletion K :=
  ⟨⟨⟨fun x => x v,rfl⟩,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩

theorem finite_pivot (X : Matrix (Fin a) (Fin n) (FinRing K))
    (Y : Matrix (Fin n) (Fin a) (FinRing K)) (h : X * Y = 1) :
    ∃ M : Matrix (Fin a) (Fin n) (FinRing K), ∃ N : Matrix (Fin n) (Fin a) (FinRing K),
      (∀ i j,M i j ∈ (integralFiniteMap K).range) ∧
      (∀ i j,N i j ∈ (integralFiniteMap K).range) ∧ X * N * M = X := by
  have he (v : HeightOneSpectrum (𝓞 K)) :
      X.map (finVal v) * Y.map (finVal v) = 1 := by
    rw [← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]
  choose m l hm hl hp using fun v : HeightOneSpectrum (𝓞 K) =>
    valuation_minor Valued.v _ _ (he v)
  let M := Matrix.of (fun i j => integralFiniteMap K (fun v => ⟨m v i j,hm v i j⟩))
  let N := Matrix.of (fun i j => integralFiniteMap K (fun v => ⟨l v i j,hl v i j⟩))
  refine ⟨M,N,fun i j => ⟨_,rfl⟩,fun i j => ⟨_,rfl⟩,?_⟩
  have hh (v : HeightOneSpectrum (𝓞 K)) : (X*N*M).map (finVal v) = X.map (finVal v) := by
    rw [Matrix.map_mul,Matrix.map_mul]
    exact hp v
  apply Matrix.ext
  intro i j
  ext v : 1
  exact congrArg (fun A => A i j) (hh v)

/-- An adelic generating family of full rank can be normalized simultaneously
at every finite place. M and N witness equality of the two integral spans. -/
theorem finite_saturate (X : Matrix (Fin a) (Fin n) (FinRing K))
    (Y : Matrix (Fin n) (Fin a) (FinRing K)) (h : X * Y = 1) :
    ∃ g : FiniteAdelicGL K a, (∀ i j,(g.inv * X) i j ∈ (integralFiniteMap K).range) ∧
      ∃ N : Matrix (Fin n) (Fin a) (FinRing K),
        (∀ i j,N i j ∈ (integralFiniteMap K).range) ∧ (g.inv * X) * N = 1 := by
  obtain ⟨M,N,hM,hN,hX⟩ := finite_pivot X Y h
  have hi : X*N*(M*Y) = 1 := by rw [← Matrix.mul_assoc,hX,h]
  let g : FiniteAdelicGL K a := ⟨X*N,M*Y,hi,mul_eq_one_comm.mp hi⟩
  have hm : g.inv * X = M := by
    calc g.inv * X = g.inv * (g.val * M) := congrArg (g.inv * ·) hX.symm
         _ = M := by rw [← Matrix.mul_assoc,g.inv_val,Matrix.one_mul]
  refine ⟨g,by rw [hm];exact hM,N,hN,?_⟩
  rw [Matrix.mul_assoc]
  exact g.inv_val

end
end Matrices.Prescribed
