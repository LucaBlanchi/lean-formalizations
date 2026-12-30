module
public import Proofs.Raj.Pieces

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology
open ComplexConjugate
open scoped RealInnerProductSpace

abbrev Shift := ℤ → Circle

def rotate (n : ℤ) (x : Shift) : Shift := fun i => x (n+i)

@[fun_prop] lemma cont_rotate (n : ℤ) : Continuous (rotate n) := by
  unfold rotate; fun_prop

inductive Word
  | one
  | letter (i : ℤ)
  | prod (a b : Word)
  | star (a : Word)

namespace Word

def value : Word → C(Shift,ℂ)
  | one => 1
  | letter j => ⟨fun x => x j,by fun_prop⟩
  | prod a b => value a * value b
  | star a => Star.star (value a)

def poly : Word → C(Torus,ℂ)
  | one => 0
  | letter j => fourier j
  | prod a b => poly a + poly b
  | star a => -poly a

def moved (n : ℤ) : Word → Word
  | one => one
  | letter j => letter (n+j)
  | prod a b => prod (moved n a) (moved n b)
  | star a => star (moved n a)

def sites : Word → Finset ℤ
  | one => ∅
  | letter j => {j}
  | prod a b => sites a ∪ sites b
  | star a => sites a

lemma moved_value (n : ℤ) (a : Word) (x : Shift) :
    (moved n a).value x = a.value (rotate n x) := by
  induction a <;> simp [moved,value,rotate, *]

lemma moved_poly (n : ℤ) (a : Word) (x : Torus) :
    (moved n a).poly x = fourier n x * a.poly x := by
  induction a <;> simp [moved,poly,-fourier_apply,fourier_add,mul_add, *]

lemma poly_conj (a : Word) (x : Torus) : a.poly (-x) = conj (a.poly x) := by
  induction a <;> simp [poly, *,smul_neg]

lemma unit (a : Word) (x : Shift) : ‖a.value x‖ = 1 := by
  induction a <;> simp [value, *]

def alg : StarSubalgebra ℂ C(Shift,ℂ) where
  carrier := Submodule.span ℂ (Set.range value)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := Submodule.subset_span ⟨one,rfl⟩
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨one,rfl⟩)
  mul_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem f h =>
      obtain ⟨a,rfl⟩ := h
      induction hy using Submodule.span_induction with
      | mem g h =>
        obtain ⟨b,rfl⟩ := h
        exact Submodule.subset_span ⟨prod a b,rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
      | smul _ _ _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hf hg => rw [add_mul]; exact Submodule.add_mem _ hf hg
    | smul _ _ _ hf => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hf
  star_mem' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g h =>
      obtain ⟨b,rfl⟩ := h
      exact Submodule.subset_span ⟨star b,rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hf hg => rw [star_add]; exact Submodule.add_mem _ hf hg
    | smul _ _ _ hf => rw [star_smul]; exact Submodule.smul_mem _ _ hf

lemma dense : (Submodule.span ℂ (Set.range value)).topologicalClosure = ⊤ := by
  have H : alg.SeparatesPoints := by
    intro x y h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    refine ⟨_,⟨value (letter j),Submodule.subset_span ⟨_,rfl⟩,rfl⟩,?_⟩
    exact fun eq => hj (Circle.coe_injective eq)
  exact congrArg (fun A : StarSubalgebra ℂ C(Shift,ℂ) => A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ H)

end Word

end SpectralMultiplicity.Raj
