module

public import Proofs.Frequencies

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

abbrev Grid (p M : ℕ) (K : Type) := ZMod (p^M) → ZMod (p^M) → K

variable (p M : ℕ) (K : Type) [Field K]

/-- Right translation by the generator in the normal cyclic subgroup. -/
def A : Module.End K (Grid p M K) where
  toFun f x y := f x (y + ((1+p^2*x.val : ℕ) : ZMod (p^M)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [hp : Fact p.Prime]

/-- Averaging over the complementary cyclic subgroup. -/
def P : Module.End K (Grid p M K) where
  toFun f _ := ((p^M : ℕ) : K)⁻¹ • ∑ x, f x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply, sum_add_distrib,smul_add]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,← Finset.smul_sum,RingHom.id_apply]
    apply smul_comm

variable [NeZero (p : K)] [IsAlgClosed K] {p M K}

def coeff (i : Freq p M K) : Grid p M K →ₗ[K] Fibre (p^M) K where
  toFun f x := (transform p M K).symm (f x) i
  map_add' f g := by funext x; simp
  map_smul' c f := by funext x; simp

theorem coeff_ext {f g : Grid p M K} (h : ∀ i, coeff i f = coeff i g) : f=g := by
  funext x
  apply (transform p M K).symm.injective
  funext i
  exact congrFun (h i) x

theorem coeff_all (f : Freq p M K → Fibre (p^M) K) :
    ∃ g : Grid p M K, ∀ i, coeff i g = f i := by
  refine ⟨fun x => transform p M K (fun i => f i x),?_⟩
  intro i
  funext x
  simp [coeff]

theorem transform_eval (f : Freq p M K → K) (y : ZMod (p^M)) :
    transform p M K f y = ∑ i, f i * wave i y := by
  change Fintype.linearCombination K wave f y = _
  rw [Fintype.linearCombination_apply,Finset.sum_apply]
  rfl

theorem coeff_A (i : Freq p M K) (f : Grid p M K) :
    coeff i (A p M K f) = lamp _ p (root i) (coeff i f) := by
  funext x
  suffices (transform p M K).symm (A p M K f x) =
      fun j => root j ^ (1+p^2*x.val) * (transform p M K).symm (f x) j from congrFun this i
  apply (transform p M K).injective
  rw [LinearEquiv.apply_symm_apply]
  funext y
  let z := (transform p M K).symm (f x)
  change f x (y+((1+p^2*x.val : ℕ) : ZMod (p^M))) =
    transform p M K (fun j => root j ^ (1+p^2*x.val) * z j) y
  conv_lhs => rw [← (transform p M K).apply_symm_apply (f x)]
  rw [transform_eval,transform_eval]
  apply sum_congr rfl
  intro j hj
  rw [wave_translate]
  change z j * _ = _
  ring

theorem coeff_P (i : Freq p M K) (f : Grid p M K) :
    coeff i (P p M K f) = average _ K (coeff i f) := by
  funext x
  change (transform p M K).symm (((p^M : ℕ) : K)⁻¹ • ∑ j, f j) i = _
  rw [map_smul,map_sum,Pi.smul_apply,Finset.sum_apply]
  rfl

end PadicBetti.Affine
