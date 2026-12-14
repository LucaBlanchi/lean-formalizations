module

public import AiMath.QuantumAGZFaceCompatibility

@[expose] public section

namespace AiMath.Quantum

/-- Normalized selected coordinate faces: each has baseline one and one
zero exception. These are combinatorial data, not an algorithm hypothesis. -/
structure ZeroFaceNeedleData (n : ℕ) (f : Cube n→Bool) where
  point : Fin n→Cube n
  on_face : ∀i,point i i=false
  values : ∀i x,x i=false→f x=if x=point i then false else true

 theorem ZeroFaceNeedleData.point_value {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (i : Fin n) : f (D.point i)=false := by
  simpa using D.values i (D.point i) (D.on_face i)

 theorem ZeroFaceNeedleData.points_eq_of_zero {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (i j : Fin n) (hij : D.point i j=false) :
    D.point i=D.point j := by
  have hh := D.values j (D.point i) hij
  rw [D.point_value i] at hh
  by_contra he
  simp [he] at hh

 theorem ZeroFaceNeedleData.exception_bits_symmetric {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (i j : Fin n) : D.point i j=D.point j i := by
  cases hij : D.point i j with
  | false =>
    have he := D.points_eq_of_zero i j hij
    have hpji : D.point j i=false := by rw [←he,D.on_face]
    exact hpji.symm
  | true =>
    cases hji : D.point j i with
    | true => rfl
    | false =>
      have he := D.points_eq_of_zero j i hji
      have hh := D.on_face j
      rw [he,hij] at hh
      cases hh

/-- The mixed-literal case has a one-query XOR shortcut: on unequal bits
i,j the function is constantly one. -/
theorem ZeroFaceNeedleData.mixed_cross_constant {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (i j : Fin n) (hij : D.point i j=false)
    (x : Cube n) (hx : x i≠x j) : f x=true := by
  have he := D.points_eq_of_zero i j hij
  cases hxi : x i with
  | false =>
    have hxj : x j=true := by cases h : x j <;> simp_all
    have hne : x≠D.point i := fun h=>by have hh:=congrFun h j; rw [hxj,hij] at hh; cases hh
    simpa [hne] using D.values i x hxi
  | true =>
    have hxj : x j=false := by cases h : x j <;> simp_all
    have hpji : D.point j i=false := by rw [←he,D.on_face]
    have hne : x≠D.point j := fun h=>by have hh:=congrFun h i; rw [hxi,hpji] at hh; cases hh
    simpa [hne] using D.values j x hxj

#print axioms ZeroFaceNeedleData.exception_bits_symmetric
#print axioms ZeroFaceNeedleData.mixed_cross_constant
end AiMath.Quantum
