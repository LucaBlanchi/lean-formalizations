module

public import AiMath.QuantumAGZMixedFaces

@[expose] public section

namespace AiMath.Quantum

/-- In the mixed-literal case, identifying the two equal-bit coordinates
leaves a function with two inputs of each value. It is not a needle. -/
theorem ZeroFaceNeedleData.mixed_diagonal_not_isNeedle {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (i j k l : Fin n)
    (hji : j≠i) (hki : k≠i) (hkj : k≠j)
    (hli : l≠i) (hlj : l≠j) (hlk : l≠k)
    (hij : D.point i j=false) (hik : D.point i k=true) :
    ¬IsNeedle (fun x : {x : Cube n // x i=x j}=>f x.1) := by
  have he := D.points_eq_of_zero i j hij
  have hpki : D.point k i=true := (D.exception_bits_symmetric k i).trans hik
  have hpkj : D.point k j=true := by
    rw [D.exception_bits_symmetric k j,←he]
    exact hik
  let p : {x : Cube n //x i=x j} := ⟨D.point i,by rw [D.on_face,hij]⟩
  let r : {x : Cube n //x i=x j} := ⟨D.point k,by rw [hpki,hpkj]⟩
  let u : {x : Cube n //x i=x j} := ⟨fun _=>false,rfl⟩
  let v : {x : Cube n //x i=x j} :=
    ⟨Function.update (fun _=>false) l true,by simp [Ne.symm hli,Ne.symm hlj]⟩
  have huv : u≠v := by
    intro hh
    have hl := congrArg (fun x : {x : Cube n //x i=x j}=>x.1 l) hh
    simp [u,v] at hl
  have hpr : p≠r := by
    intro hh
    have hi := congrArg (fun x : {x : Cube n //x i=x j}=>x.1 i) hh
    change D.point i i=D.point k i at hi
    rw [D.on_face,hpki] at hi
    cases hi
  have hfu : f u.1=true := by
    have hne : u.1≠D.point i := by
      intro hh
      have hk := congrFun hh k
      change false=D.point i k at hk
      rw [hik] at hk
      cases hk
    simpa [hne] using D.values i u.1 rfl
  have hfv : f v.1=true := by
    have hne : v.1≠D.point i := by
      intro hh
      have hk := congrFun hh k
      have hvk : v.1 k=false := by simp [v,Ne.symm hlk]
      rw [hvk,hik] at hk
      cases hk
    have hvi : v.1 i=false := by simp [v,Ne.symm hli]
    simpa [hne] using D.values i v.1 hvi
  exact not_isNeedle_of_two_each (fun x : {x : Cube n //x i=x j}=>f x.1)
    u v p r huv hpr hfu hfv (D.point_value i) (D.point_value k)

#print axioms ZeroFaceNeedleData.mixed_diagonal_not_isNeedle
end AiMath.Quantum
