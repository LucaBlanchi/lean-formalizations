module

public import Proofs.Atoms

@[expose] public section
open Matrix
namespace JSJLocal.Minors
variable {n P J : ℕ}

theorem expand (v : Fin n → Fin P → Fin n → ℤ) :
    (Matrix.of (fun i => ∑ j, v i j)).det =
      ∑ c : Fin n → Fin P, (Matrix.of (fun i => v i (c i))).det := by
  exact (detRowAlternating (n:=Fin n) (R:=ℤ)).toMultilinearMap.map_sum v

theorem count_balanced (l : J ≤ P) :
    (Finset.univ.filter (fun c : Fin n → Fin P => ∀ i, (c i).val < J)).card = J^n := by
  let f : (Fin n → Fin J) → (Fin n → Fin P) := fun c i => Fin.castLE l (c i)
  have he : (Finset.univ.filter (fun c : Fin n → Fin P => ∀ i, (c i).val < J)) =
      Finset.univ.image f := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h; exact ⟨fun i => ⟨(c i).val,h i⟩,rfl⟩
    · rintro ⟨v,rfl⟩ i; exact (v i).isLt
  have inj : Function.Injective f := by
    intro x y g
    funext i
    exact Fin.ext (congrArg (Fin.val (n:=P)) (congrFun g i))
  rw [he,Finset.card_image_of_injective _ inj]
  simp [Fintype.card_pi]

/-- At least J choices in each row are differences, so the J^n corresponding
terms vanish. This avoids finding the unicyclic components of any graph. -/
theorem sum_bound (hn : 0 < n) (l : J ≤ P) (v : Fin n → Fin P → Fin n → ℤ)
    (a : ∀ i j, Atom (v i j)) (b : ∀ i j, j.val < J → ∑ k, v i j k = 0) :
    |(Matrix.of (fun i => ∑ j, v i j)).det| ≤ (P : ℤ)^n - (J : ℤ)^n := by
  rw [expand]
  let w (c : Fin n → Fin P) := (Matrix.of (fun i => v i (c i))).det
  let s := (Finset.univ.filter (fun c : Fin n → Fin P => ∀ i, (c i).val < J))
  have hs : s ⊆ Finset.univ := Finset.subset_univ _
  have z : ∑ c ∈ s, w c = 0 := by
    refine Finset.sum_eq_zero fun c hc => balanced _ hn fun i => ?_
    exact b _ _ ((Finset.mem_filter.mp hc).2 i)
  change |∑ c, w c| ≤ _
  rw [← Finset.sum_sdiff hs,z,add_zero]
  calc
    _ ≤ ∑ c ∈ Finset.univ \ s, |w c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Finset.univ \ s, (1:ℤ) := Finset.sum_le_sum fun c _ =>
      unimodular (Matrix.of (fun i => v i (c i))) fun i => a _ _
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset hs,
        Nat.cast_sub (Finset.card_le_card hs),count_balanced l]
      simp [Fintype.card_pi]

end JSJLocal.Minors
