module

public import Proofs.Geo.Square

/-! An explicit integral multiple of a rational column-space vector. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]


open Matrix Module
variable {J G : Type} {s : ℕ}

variable [Fintype G]

lemma broad_zero (M : Matrix J G ℤ) (a : Fin n → J)
    (h : Submodule.span ℚ (Set.range ((rational M).row ∘ a)) =
        Submodule.span ℚ (Set.range (rational M).row))
    (v : G → ℤ) (e : ∀ i, (M *ᵥ v) (a i) = 0) : M *ᵥ v = 0 := by
  let y (i : G) := (v i : ℚ)
  have f (i : J) : (rational M).row i ⬝ᵥ y = ((M *ᵥ v) i : ℚ) := by
    simp [rational,y,mulVec,dotProduct]
  funext i
  apply Int.cast_injective (α:=ℚ)
  rw [←f,Pi.zero_apply,Int.cast_zero]
  have z : (rational M).row i ∈ Submodule.span ℚ (Set.range ((rational M).row ∘ a)) := by
    rw [h];exact Submodule.subset_span (Set.mem_range_self _)
  generalize (rational M).row i = z₀ at z ⊢
  induction z using Submodule.span_induction with
  | mem w t => obtain ⟨j,rfl⟩ := t;rw [Function.comp_apply,f,e,Int.cast_zero]
  | zero => rw [zero_dotProduct]
  | add x z _ _ p q => rw [add_dotProduct,p,q,zero_add]
  | smul b x _ p => rw [smul_dotProduct,p,smul_zero]

def pad (c : Fin n → G) (v : Fin n → ℤ) (x : G) : ℤ :=
  ∑ i, if c i = x then v i else 0

lemma pad_eq (M : Matrix J G ℤ) (a : Fin n → J) (c : Fin n → G) (v : Fin n → ℤ) (i : Fin n) :
    (M *ᵥ pad c v) (a i) = ((M.submatrix a c) *ᵥ v) i := by
  simp only [mulVec,dotProduct,pad,mul_sum,submatrix_apply]
  rw [sum_comm]
  simp [mul_ite]

lemma lattice_eq (M : Matrix J G ℤ) (a : Fin n → J) (c : Fin n → G)
    (h : Submodule.span ℚ (Set.range ((rational M).row ∘ a)) =
        Submodule.span ℚ (Set.range (rational M).row))
    {m : ℤ} (hm : m ≠ 0) {y : J → ℤ} {u : G → ℤ} (v : M *ᵥ u = m • y) :
    ∃ x : G → ℤ, M *ᵥ x = (M.submatrix a c).det • y := by
  let B := M.submatrix a c
  let x := pad c (B.cramer (y ∘ a))
  have p := broad_zero M a h (m • x - B.det • u) (by
    intro i
    rw [mulVec_sub,mulVec_smul,mulVec_smul,v,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,
      Pi.smul_apply,pad_eq M a c]
    change m • (B *ᵥ B.cramer (y ∘ a)) i - B.det • m • y (a i) = 0
    rw [mulVec_cramer,Pi.smul_apply,Function.comp_apply,smul_comm m,sub_self])
  rw [mulVec_sub,mulVec_smul,mulVec_smul,v,sub_eq_zero,smul_comm B.det] at p
  exact ⟨x,smul_right_injective _ hm p⟩

lemma lattice_bound [Fintype J] (M : Matrix J G ℤ)
    (e : ∀ n (a : Fin n → J) (c : Fin n → G), Function.Injective c →
      ∀ i, Double c ((M.submatrix a c) i))
    {m : ℤ} (hm : m ≠ 0) {y : J → ℤ} {u : G → ℤ} (v : M *ᵥ u = m • y) :
    ∃ (d : ℤ) (x : G → ℤ), d ≠ 0 ∧ |d| ≤ 2^(rational M).rank ∧ M *ᵥ x = d • y := by
  obtain ⟨a,c,i,h,t⟩ := square_integral M
  obtain ⟨x,p⟩ := lattice_eq M a c h hm v
  exact ⟨_,x,t,det_bound _ c i (e _ a c i),p⟩

end CyclicBar.Geo
