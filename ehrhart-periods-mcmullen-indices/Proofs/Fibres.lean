module

public import Proofs.Cross

@[expose] public section
namespace EhrhartCaps
open Set
variable {ι J : Type}

def push (u : ℝ) (x : ι → ℝ) : Option ι → ℝ
  | none => u
  | some i => x i

@[simp] theorem push_none (u : ℝ) (x : ι → ℝ) : push u x none = u := rfl
@[simp] theorem push_some (u : ℝ) (x : ι → ℝ) (i : ι) : push u x (some i) = x i := rfl

theorem push_inj (u : ℝ) : Function.Injective (push (ι:=ι) u) :=
  fun _ _ h => funext fun i => congrFun h (some i)

theorem grid_push {u : ℝ} {x : ι → ℝ} (h : ∃ z : ℤ, u = z) (hx : Grid x) :
    Grid (push u x) := fun i => by cases i with
  | none => exact h
  | some i => exact hx i

theorem push_poly {P : Set (ι → ℝ)} {D : ℕ} (u : ℝ) (hu : ∃ z : ℤ, D*u=z)
    (h : Polytope P D) : Polytope (push u '' P) D := by
  apply h.image
  · intro x y a b e
    ext i
    cases i <;> simp [←add_mul,e]
  · intro x hx i
    cases i with
    | none => exact hu
    | some i => exact hx i

theorem count_fibres (P : Set (Option ι → ℝ)) (s : Finset J) (t : J → ℝ)
    (F : J → Set (ι → ℝ)) (cnt : J → ℕ)
    (ht : Function.Injective t)
    (hf : ∀ i ∈ s, (F i).Finite ∧ (F i).ncard = cnt i)
    (h : ∀ x, x ∈ P ↔ ∃ i ∈ s, x none = t i ∧ x ∘ some ∈ F i) :
    P.Finite ∧ P.ncard = ∑ i ∈ s, cnt i := by
  let G (i : s) := push (t i.val) '' F i.val
  have e : P = ⋃ i : s, G i := by
    ext x
    rw [h,Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi,he,hx⟩
      exact ⟨⟨i,hi⟩,_,hx, by ext j; cases j <;> simp [he]⟩
    · rintro ⟨⟨i,hi⟩,y,hy,rfl⟩
      exact ⟨i,hi,rfl,hy⟩
  have fin (i : s) : (G i).Finite := (hf _ i.property).1.image _
  have cnt' (i : s) : (G i).ncard = cnt i.val := by
    unfold G; rw [Set.ncard_image_of_injective _ (push_inj _)]
    exact (hf _ i.property).2
  have hd : Pairwise fun i j : s => Disjoint (G i) (G j) := by
    intro i j hne
    rw [Set.disjoint_left]
    rintro _ ⟨_,_,rfl⟩ ⟨_,_,h⟩
    exact hne (Subtype.ext (ht (congrFun h.symm none)))
  rw [e,ncard_iUnion_of_finite fin hd,finsum_eq_sum_of_fintype]
  exact ⟨finite_iUnion fin,by simp only [cnt',Finset.sum_coe_sort]⟩

end EhrhartCaps
