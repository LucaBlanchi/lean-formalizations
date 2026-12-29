module

public import Proofs.Threshold

@[expose] public section
open Matrix
namespace BoundaryMinors
variable {F I X : Type*} [DecidableEq F] {p P J k : ℕ}

theorem restrict {B : Matrix X F ℤ} (h : Boundary P J B) (s : I → X) :
    Boundary P J (B.submatrix s id) := by
  obtain ⟨a,b,t,e⟩ := h
  exact ⟨fun i => a (s i),fun i => b (s i),fun i => t (s i),fun i => e (s i)⟩

theorem finite_faces [Fintype I] (B : Matrix I F ℤ) (e : Boundary P J B) :
    ∃ S : Finset F, Boundary P J (B.submatrix id (Subtype.val : ↥S → F)) ∧
      ∀ f ∉ S, ∀ i, B i f = 0 := by
  classical
  obtain ⟨a,b,h,g⟩ := e
  let S := Finset.univ.biUnion (fun i : I => Finset.univ.biUnion (fun j : Fin P =>
      insert (a i j) (b i j).toFinset))
  have ha (i : I) (j : Fin P) : a i j ∈ S := by
    simp only [S,Finset.mem_biUnion]
    exact ⟨i,Finset.mem_univ _,j,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
  have hb (i : I) (j : Fin P) (f : F) (t : b i j = some f) : f ∈ S := by
    simp only [S,Finset.mem_biUnion]
    exact ⟨i,Finset.mem_univ _,j,Finset.mem_univ _,by simp [t]⟩
  let w (i : I) (j : Fin P) : Option ↥S :=
    match t : b i j with
    | none => none
    | some f => some ⟨f,hb i j f t⟩
  refine ⟨S,⟨fun i j => ⟨a i j,ha i j⟩,w,?_,?_⟩,?_⟩
  · intro i j n
    rw [← h i j n]
    unfold w
    split <;> simp_all only [Option.isSome_none,Option.isSome_some]
  · intro i f
    rw [submatrix_apply,id_eq,g]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold w
    split <;> simp_all only [dot,Option.some.injEq,Subtype.ext_iff,reduceCtorEq,↓reduceIte]
  · intro f t i
    rw [g]
    refine Finset.sum_eq_zero fun j _ => ?_
    have d : a i j ≠ f := fun u => t (u ▸ ha i j)
    have v : b i j ≠ some f := fun u => t (hb i j f u)
    simp [dot,d,v]

theorem lift_any [Fintype I] (hp : p.Prime) (l : J < P) (h : 2 ≤ P)
    (B : Matrix I F ℤ) (e : Boundary P J B)
    (large : D P J (Fintype.card I) < (p:ℤ)^k)
    (x : I → ℤ) (hx : ∀ i, (p:ℤ)^k ∣ (x ᵥ* B) i) :
    ∃ y : I → ℤ, y ᵥ* B = 0 ∧ ∀ i, (p:ℤ) ∣ y i - x i := by
  obtain ⟨S,hS,g⟩ := finite_faces B e
  obtain ⟨y,hy,r⟩ := lift hp l h _ hS large x (fun i => hx i.val)
  refine ⟨y,?_,r⟩
  ext f
  by_cases t : f ∈ S
  · exact congrFun hy ⟨f,t⟩
  simp [vecMul,dotProduct,g f t]

end BoundaryMinors
