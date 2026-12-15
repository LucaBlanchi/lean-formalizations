module

public import Matrices.AdelicAdditiveExtend

@[expose] public section

namespace Matrices
open NumberField IsDedekindDomain TopologicalSpace Set Filter
open scoped Classical Topology
noncomputable section

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]

theorem FiniteCompatible.extension_add {f : K → E} (h : FiniteCompatible f)
    (hf : ∀ a b, f (a+b) = f a + f b) (x y : FiniteAdd K) :
    h.extension (x+y) = h.extension x + h.extension y := by
  refine (finiteLevel_dense K).induction_on₂
    (p:=fun x y => h.extension (x+y) = h.extension x + h.extension y)
    (isClosed_eq (h.continuous.comp (continuous_fst.add continuous_snd))
      ((h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd))) ?_ x y
  intro a b
  rw [← map_add,h.on_diagonal,h.on_diagonal,h.on_diagonal,hf,map_add]

theorem FiniteCompatible.extension_mul {f : K → E} (h : FiniteCompatible f)
    (hf : ∀ a b, f (a*b) = f a * f b) (x y : FiniteAdd K) :
    h.extension (x*y) = h.extension x * h.extension y := by
  refine (finiteLevel_dense K).induction_on₂
    (p:=fun x y => h.extension (x*y) = h.extension x * h.extension y)
    (isClosed_eq (h.continuous.comp (continuous_fst.mul continuous_snd))
      ((h.continuous.comp continuous_fst).mul (h.continuous.comp continuous_snd))) ?_ x y
  intro a b
  rw [← map_mul,h.on_diagonal,h.on_diagonal,h.on_diagonal,hf,map_mul]

theorem finiteExtension_compatible (K : Type*) [Field K] [NumberField K] :
    FiniteCompatible (algebraMap ℚ K) := by
  apply finiteCompatible_linear (Algebra.linearMap ℚ K)
  intro a
  change algebraMap ℚ K _ ∈ _
  rw [← Rat.ringOfIntegersEquiv_apply_coe,map_intCast]
  exact ⟨_,map_intCast _ _⟩

def finiteExtensionMap (K : Type*) [Field K] [NumberField K] : FiniteAdd ℚ →+* FiniteAdd K where
  toFun := (finiteExtension_compatible K).extension
  map_zero' := by simpa using (finiteExtension_compatible K).on_diagonal 0
  map_one' := by simpa using (finiteExtension_compatible K).on_diagonal 1
  map_add' := (finiteExtension_compatible K).extension_add (map_add _)
  map_mul' := (finiteExtension_compatible K).extension_mul (map_mul _)

theorem finiteExtensionMap_continuous (K : Type*) [Field K] [NumberField K] :
    Continuous (finiteExtensionMap K) := (finiteExtension_compatible K).continuous

@[simp] theorem finiteExtensionMap_diagonal (K : Type*) [Field K] [NumberField K] (q : ℚ) :
    finiteExtensionMap K (algebraMap ℚ (FiniteAdd ℚ) q) =
      algebraMap K (FiniteAdd K) (algebraMap ℚ K q) := (finiteExtension_compatible K).on_diagonal _

end
end Matrices
