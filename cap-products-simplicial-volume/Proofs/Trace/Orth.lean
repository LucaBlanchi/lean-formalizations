module

public import Proofs.Trace.Rank

/-! Adjoint injections between algebraic images. -/
@[expose] public noncomputable section
namespace CapVolume.Trace
open Finset
open scoped ENNReal InnerProductSpace Classical

universe u
variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : VonNeumannAlgebra H} {B : VonNeumannAlgebra K} {ξ : H} {η : K}
  {m n k : ℕ} {D : Type u} [Ring D]


def dagger {E : Type u} [Star E] (a : Mat E n m) : Mat E m n :=
  fun i j => star (a j i)

theorem pos_sum (x : Fin m → Alg A) (h : ∑ i, x i * star (x i) = 0) : x = 0 := by
  funext j
  apply star_injective
  rw [Pi.zero_apply,star_zero]
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  have he : ∑ i, ‖(star (x i)).val z‖ ^ 2 = 0 := by
    simp only [norm_inner,star_star]
    rw [← Complex.re_sum,← inner_sum,← val_sum,h]
    change (⟪z,(0 : H)⟫_ℂ).re = 0
    simp
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he j (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem annih (a : Mat (Alg A) n m) (x : Fin m → Alg A)
    (hx : x ∈ (row a).range) (he : row (dagger a) x = 0) : x = 0 := by
  apply pos_sum
  obtain ⟨y,hy⟩ := hx
  calc
    _ = ∑ i, x i * star (row a y i) := by rw [hy]
    _ = ∑ j, row (dagger a) x j * star (y j) := by
      change ∑ i, x i * star (∑ j, y j * a j i) =
        ∑ j, (∑ i, x i * star (a j i)) * star (y j)
      simp only [star_sum,star_mul,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [he]

theorem inj_dagger (a : Mat (Alg A) n m) :
    Function.Injective ((row (dagger a)).domRestrict (row a).range) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  exact Subtype.ext (annih a x.val x.property hx)

theorem image_le (L : Dimension (Alg A)) (a : Mat (Alg A) n m)
    (U : Submodule (Alg A) (Fin m → Alg A)) (h : (row a).range ≤ U) :
    L.size (row a).range ≤ L.size ((row (dagger a)).domRestrict U).range := by
  let g := (row (dagger a)).domRestrict U
  let t := g.rangeRestrict.comp (Submodule.inclusion h)
  apply L.monotone t
  intro x y he
  apply inj_dagger a
  exact congrArg Subtype.val he

theorem image_size (L : Dimension (Alg A)) (a : Mat (Alg A) n m)
    (U : Submodule (Alg A) (Fin m → Alg A)) (h : (row a).range ≤ U) :
    L.size ((row (dagger a)).domRestrict U).range = L.size (row a).range := by
  refine le_antisymm ?_ (image_le L a U h)
  have he : dagger (dagger a) = a := by ext i j;simp [dagger]
  have hi := image_le L (dagger a) ⊤ le_top
  rw [he,LinearMap.range_domRestrict,Submodule.map_top] at hi
  refine le_trans ?_ hi
  have hh : ((row (dagger a)).domRestrict U).range ≤ (row (dagger a)).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  exact L.monotone (Submodule.inclusion hh) (Submodule.inclusion_injective hh)

end CapVolume.Trace
