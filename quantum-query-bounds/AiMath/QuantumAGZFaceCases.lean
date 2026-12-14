module

public import AiMath.QuantumAGZMixedFaces

@[expose] public section

namespace AiMath.Quantum

/-- The selected exceptional faces fall into exactly the three structural
cases used by AGZ: all unnegated, all negated, or a mixed row. -/
theorem ZeroFaceNeedleData.structural_cases {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) :
    (∀i j,j≠i→D.point i j=false) ∨
    (∀i j,j≠i→D.point i j=true) ∨
    (∃i j k,j≠i ∧k≠i ∧D.point i j=false ∧D.point i k=true) := by
  classical
  by_cases hmix : ∃i j k,j≠i ∧k≠i ∧D.point i j=false ∧D.point i k=true
  · exact Or.inr (Or.inr hmix)
  have hrow (r s t : Fin n) (hs : s≠r) (ht : t≠r) (hps : D.point r s=true) :
      D.point r t=true := by
    cases hpt : D.point r t with
    | true => rfl
    | false => exact (hmix ⟨r,t,s,ht,hs,hpt,hps⟩).elim
  by_cases hzero : ∀i j,j≠i→D.point i j=false
  · exact Or.inl hzero
  push_neg at hzero
  obtain ⟨i,k,hki,hik⟩ := hzero
  have hik' : D.point i k=true := by cases hh : D.point i k <;> simp_all
  refine Or.inr (Or.inl (fun r s hsr=>?_))
  by_cases hri : r=i
  · subst r
    exact hrow i k s hki hsr hik'
  · have hpri : D.point r i=true :=
      (D.exception_bits_symmetric r i).trans (hrow i k r hki hri hik')
    exact hrow r i s (Ne.symm hri) hsr hpri

 theorem ZeroFaceNeedleData.all_zero_point {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (hzero : ∀i j,j≠i→D.point i j=false) (i : Fin n) :
    D.point i=(fun _=>false) := by
  funext j
  by_cases hji : j=i
  · subst j; exact D.on_face i
  · exact hzero i j hji

 theorem ZeroFaceNeedleData.all_zero_values {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (hzero : ∀i j,j≠i→D.point i j=false)
    (x : Cube n) (hx : x≠(fun _=>true)) :
    f x=if x=(fun _=>false) then false else true := by
  have hex : ∃i,x i=false := by
    by_contra hn
    apply hx
    funext i
    cases hi : x i <;> simp_all
  obtain ⟨i,hi⟩ := hex
  rw [←D.all_zero_point hzero i]
  exact D.values i x hi

 theorem ZeroFaceNeedleData.all_one_point {n : ℕ} {f : Cube n→Bool}
    (D : ZeroFaceNeedleData n f) (hone : ∀i j,j≠i→D.point i j=true) (i : Fin n) :
    D.point i=(fun j=>if j=i then false else true) := by
  funext j
  by_cases hji : j=i
  · subst j; simp [D.on_face]
  · simp [hji,hone i j hji]

#print axioms ZeroFaceNeedleData.structural_cases
#print axioms ZeroFaceNeedleData.all_zero_values
end AiMath.Quantum
