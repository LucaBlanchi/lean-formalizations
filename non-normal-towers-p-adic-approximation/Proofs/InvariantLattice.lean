module

public import Proofs.Representation
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.GroupTheory.IndexNSmul

/-! A finite rational representation admits an invariant integral lattice.
We include generators of the fixed subspace to avoid a denominator argument. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Module Set

variable {Q V : Type} [Group Q] [AddCommGroup V] [Module ℚ V]
  (ρ : Q →* Module.End ℚ V) (S : Subgroup Q)

def StableLattice (M : Submodule ℤ V) := ∀ g : Q, ∀ v ∈ M, ρ g v ∈ M

def sectionLattice (M : Submodule ℤ V) : Submodule ℤ (linFixed ρ S) :=
  M.comap ((linFixed ρ S).subtype.restrictScalars ℤ)

def sectionInclusion (M : Submodule ℤ V) : sectionLattice ρ S M →ₗ[ℤ] M where
  toFun x := ⟨x.val.val,x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sectionInj (M : Submodule ℤ V) : Function.Injective (sectionInclusion ρ S M) :=
  fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun y : M => y.val) he))

lemma invariant_lattice [Finite Q] [FiniteDimensional ℚ V] :
    ∃ M : Submodule ℤ V, StableLattice ρ M ∧ M.IsLattice ℚ ∧
      (sectionLattice ρ S M).IsLattice ℚ := by
  let a := finBasis ℚ V
  let b := finBasis ℚ (linFixed ρ S)
  let A := range a ∪ range (fun i => (b i).val)
  let T := Set.image2 (fun (g : Q) x => ρ g x) univ A
  let M := Submodule.span ℤ T
  have fg : M.FG := Submodule.fg_span ((finite_univ).image2 _ ((finite_range _).union (finite_range _)))
  have inc : A ⊆ M := fun y hy => Submodule.subset_span
    ⟨1,mem_univ _,y,hy,by dsimp only; rw [map_one]; rfl⟩
  have top : M.IsLattice ℚ := by
    refine ⟨fg,top_unique ?_⟩
    rw [←a.span_eq]
    exact Submodule.span_mono (fun _ hx => inc (Or.inl hx))
  refine ⟨M,?_,top,?_⟩
  · intro g x hx
    apply Submodule.span_induction (p:=fun x _ => ρ g x ∈ M) _ _ _ _ hx
    · rintro _ ⟨h,_,y,hy,rfl⟩
      exact Submodule.subset_span ⟨g*h,mem_univ _,y,hy,by dsimp only; rw [map_mul]; rfl⟩
    · rw [map_zero]; exact M.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact M.add_mem hx hy
    · intro k x _ he; rw [map_zsmul]; exact M.smul_mem k he
  · have := Submodule.IsLattice.finite ℚ M
    refine ⟨Module.Finite.iff_fg.mp (Module.Finite.of_injective (sectionInclusion ρ S M)
      (sectionInj ρ S M)),top_unique ?_⟩
    rw [←b.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact inc (Or.inr ⟨i,rfl⟩)

abbrev residue (M : Type) [AddCommGroup M] (q : ℕ) :=
  M ⧸ (nsmulAddMonoidHom (α:=M) q).range

lemma residue_card (M : Submodule ℤ V) [M.IsLattice ℚ] (q : ℕ) :
    Nat.card (residue M q) = q ^ finrank ℚ V := by
  have := Submodule.IsLattice.finite ℚ M
  have := Submodule.IsLattice.free ℚ M
  rw [← AddSubgroup.index_eq_card,AddSubgroup.index_range_nsmul,
    finrank,finrank,Submodule.IsLattice.rank' ℚ M]

end NonNormalTower
