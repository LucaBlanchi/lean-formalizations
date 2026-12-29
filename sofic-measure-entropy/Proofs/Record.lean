module

public import Proofs.Marginals
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {A : Type}

def recordAt (I : Finset A) : Bits A →ₗ[F] Bits I :=
  LinearMap.pi (fun i : I => LinearMap.proj i.val)

lemma record_bijective [Fintype A] (D : Submodule F (Bits A)) :
    ∃ I : Finset A, Function.Bijective ((recordAt I).comp D.subtype) := by
  let valid := fun I : Finset A => ∀ x : Bits A, ∃ y : D, ∀ i ∈ I, y.val i = x i
  have hn : (univ.filter valid).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ => ⟨0,by simp⟩⟩⟩
  obtain ⟨I,hI,hmax⟩ := Finset.exists_max_image (univ.filter valid) Finset.card hn
  have hv := (mem_filter.mp hI).2
  refine ⟨I,?_,?_⟩
  · intro y z e
    by_contra hne
    obtain ⟨j,hj⟩ : ∃ j, (y-z).val j ≠ 0 := by
      by_contra! h
      exact hne (sub_eq_zero.mp (Subtype.ext (funext h)))
    have he (i : A) (hi : i ∈ I) : (y-z).val i = 0 :=
      sub_eq_zero.mpr (congrFun e ⟨i,hi⟩)
    have hout : j ∉ I := fun h => hj (he _ h)
    have he' : valid (insert j I) := by
      intro x
      obtain ⟨u,hu⟩ := hv x
      refine ⟨u + ((x j - u.val j) / (y-z).val j) • (y-z),?_⟩
      intro i hi
      change u.val i + _ * (y-z).val i = x i
      rcases mem_insert.mp hi with rfl | hi
      · rw [div_mul_cancel₀ _ hj,add_sub_cancel]
      · rw [he _ hi,mul_zero,add_zero,hu _ hi]
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,he'⟩)
    rw [card_insert_of_notMem hout] at this
    exact Nat.not_succ_le_self _ this
  · intro x
    obtain ⟨z,hz⟩ := hv (fun i => if hi : i ∈ I then x ⟨i,hi⟩ else 0)
    refine ⟨z,funext fun i => ?_⟩
    change z.val i = x i
    rw [hz i i.property,dite_eq_left i.property]

lemma cardinal_fiber {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [Finite M] (f : M →ₗ[F] N) {y : N} (h : y ∈ LinearMap.range f) :
    Nat.card {x : M // f x = y} = 2 ^ Module.finrank F (LinearMap.ker f) := by
  obtain ⟨x,rfl⟩ := h
  let e : {a : M // f a = f x} ≃ LinearMap.ker f :=
    { toFun := fun a => ⟨a.val-x,by simp [a.property]⟩
      invFun := fun b => ⟨b.val+x,by simp [LinearMap.mem_ker.mp b.property]⟩
      left_inv := fun a => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun b => Subtype.ext (add_sub_cancel_right _ _) }
  rw [Nat.card_congr e,Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod]

end SoficEntropy
