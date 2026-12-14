module

public import AiMath.QuantumAGZFaceCases

@[expose] public section

namespace AiMath.Quantum

noncomputable def agzZeroCoordinates {n : ℕ} (x : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>x i=false)

 theorem agzZeroCoordinates_singleton_iff {n : ℕ} (x : Cube n) (i : Fin n) :
    agzZeroCoordinates x={i}↔x=(fun j=>if j=i then false else true) := by
  constructor
  · intro hh
    funext j
    by_cases hji : j=i
    · subst j
      have hm : i∈agzZeroCoordinates x := by rw [hh]; simp
      simpa [agzZeroCoordinates] using hm
    · have hnot : j∉agzZeroCoordinates x := by rw [hh]; simpa using hji
      have hxf : x j≠false := by simpa [agzZeroCoordinates] using hnot
      cases hj : x j <;> simp_all
  · intro hh
    subst x
    ext j
    by_cases hji : j=i <;> simp [agzZeroCoordinates,hji]

 theorem agzZeroCoordinates_nonempty {n : ℕ} (x : Cube n) (hx : x≠(fun _=>true)) :
    (agzZeroCoordinates x).Nonempty := by
  by_contra hn
  apply hx
  funext i
  have hi : x i≠false := by
    intro hif
    exact hn ⟨i,by simp [agzZeroCoordinates,hif]⟩
  cases hxi : x i <;> simp_all

 theorem ZeroFaceNeedleData.all_one_values {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (hone : ∀i j,j≠i→D.point i j=true)
    (x : Cube n) (hx : x≠(fun _=>true)) :
    f x=if (agzZeroCoordinates x).card=1 then false else true := by
  obtain ⟨i,hi⟩ := agzZeroCoordinates_nonempty x hx
  have hxi : x i=false := by simpa [agzZeroCoordinates] using hi
  have heq : (agzZeroCoordinates x).card=1↔x=D.point i := by
    rw [D.all_one_point hone i,←agzZeroCoordinates_singleton_iff]
    constructor
    · intro hc
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hc
      have hij : i=j := by simpa [hj] using hi
      simpa [hij] using hj
    · intro hs
      simp [hs]
  simpa only [heq] using D.values i x hxi

#print axioms ZeroFaceNeedleData.all_one_values
end AiMath.Quantum
