module

public import Proofs.Base
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public noncomputable section

namespace PadicBetti.Affine

open Classical Finset

variable {p M : ℕ} [hp : Fact p.Prime] {K E : Type} [Field K] [Field E] [Algebra K E]
variable [NeZero (p : K)] [NeZero (p : E)] {j : ℕ} {c : Bool} {w u v : ℤ_[p]}

def extendVec (E : Type) [Field E] [Algebra K E] [NeZero (p : E)] :
    inputs j c K w u v M →ₗ[K] inputs j c E w u v M where
  toFun x := ⟨_,transport_mem (algebraMap K E).toAddMonoidHom x.property⟩
  map_add' x y := by apply Subtype.ext; exact map_add (transport _) _ _
  map_smul' r x := by
    apply Subtype.ext
    funext a b
    change algebraMap K E (r * x.val a b) = r • algebraMap K E (x.val a b)
    rw [map_mul,Algebra.smul_def]

theorem extend_eval (x : inputs j c K w u v M) (a b : ZMod (p^M)) :
    (extendVec E x).val a b = algebraMap K E (x.val a b) := rfl

variable {ι : Type} [Fintype ι] (B : Module.Basis ι K (inputs j c K w u v M))

theorem independent_ext :
    LinearIndependent E (fun i => extendVec E (B i)) := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  let d := Module.Basis.ofVectorSpace K E
  apply d.ext_elem
  intro t
  rw [map_zero,Finsupp.zero_apply,← Module.Basis.coord_apply]
  apply (Fintype.linearIndependent_iff.mp B.linearIndependent) (fun j => d.coord t (f j)) _ i
  apply Subtype.ext
  funext a b
  have he := congrArg (fun x : inputs j c E w u v M => d.coord t (x.val a b)) h
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
    extend_eval,Submodule.coe_zero,Pi.zero_apply,map_zero,map_sum] at he ⊢
  simp_rw [smul_eq_mul, mul_comm (f _) (algebraMap _ _ _),← Algebra.smul_def,map_smul] at he
  simpa only [smul_eq_mul,mul_comm] using he

omit [NeZero (p:K)] [NeZero (p:E)] in
theorem finite_entries (x : Grid p M E) {α : Type} (D : Module.Basis α K E) :
    ∃ T : Finset α, ∀ a b, ∑ i ∈ T, (D.coord i (x a b)) • D i = x a b := by
  let T := univ.biUnion (fun a => univ.biUnion (fun b => (D.repr (x a b)).support))
  refine ⟨T, fun a b => ?_⟩
  have h : (D.repr (x a b)).support ⊆ T := fun i hi =>
    mem_biUnion.mpr ⟨a,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,hi⟩⟩
  have e := D.linearCombination_repr (x a b)
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ h _ (by simp)] at e
  exact e

theorem span_ext :
    ⊤ ≤ Submodule.span E (Set.range fun i => extendVec E (B i)) := by
  intro x _
  let D := Module.Basis.ofVectorSpace K E
  obtain ⟨T,hT⟩ := finite_entries x.val D
  let f (i : Module.Basis.ofVectorSpaceIndex K E) : inputs j c K w u v M :=
    ⟨_,transport_mem (D.coord i).toAddMonoidHom x.property⟩
  have e : x = ∑ i ∈ T, D i • extendVec E (f i) := by
    apply Subtype.ext
    funext a b
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,extend_eval]
    rw [← hT a b]
    apply sum_congr rfl
    intro i hi
    rw [Algebra.smul_def,smul_eq_mul,mul_comm]
    rfl
  rw [e]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  rw [← B.sum_repr (f i),map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_smul]
  apply Submodule.smul_of_tower_mem
  exact Submodule.subset_span (Set.mem_range_self t)

theorem descent (E : Type) [Field E] [Algebra K E] [NeZero (p : E)] :
    Module.finrank K (inputs j c K w u v M) = Module.finrank E (inputs j c E w u v M) := by
  let b := Module.finBasis K (inputs j c K w u v M)
  let d := Module.Basis.mk (independent_ext (E := E) b) (span_ext b)
  rw [Module.finrank_eq_card_basis d,Fintype.card_fin]

end PadicBetti.Affine
