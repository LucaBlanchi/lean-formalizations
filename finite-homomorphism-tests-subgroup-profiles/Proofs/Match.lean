module
public import Proofs.Minors
@[expose] public section
noncomputable section
namespace TwoProfiles
open Matrix Module Polynomial Classical
variable {K : Type} [Field K] {I J : Type} [Fintype I] [Fintype J]
open Finset
section
variable {U V R : Type} [Fintype U] [Fintype V] [Fintype R]

def hits (f : U → Set R) (s : Set R) (t : Finset R) :=
  univ.filter fun x => s ⊆ f x ∧ ∀ y ∈ t, y ∉ f x

theorem counts (f : U → Set R) (g : V → Set R)
    (h : ∀ s : Set R, Fintype.card {x // s ⊆ f x} = Fintype.card {x // s ⊆ g x})
    (s : Set R) (t : Finset R) : (hits f s t).card = (hits g s t).card := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa [hits,Fintype.card_subtype] using h s
  | @insert a t _ ih =>
    have split {X : Type} [Fintype X] (v : X → Set R) :
        (hits v (insert a s) t).card + (hits v s (insert a t)).card = (hits v s t).card := by
      convert card_filter_add_card_filter_not (s := hits v s t) (fun x => a ∈ v x) using 2
      all_goals congr 1; ext; simp [hits,Set.insert_subset_iff]; tauto
    have e := split f
    rw [ih s, ih (insert a s)] at e
    exact Nat.add_left_cancel (e.trans (split g).symm)

theorem match_sets (f : U → Set R) (g : V → Set R)
    (h : ∀ s : Set R, Fintype.card {x // s ⊆ f x} = Fintype.card {x // s ⊆ g x}) :
    ∃ e : U ≃ V, ∀ x, f x = g (e x) := by
  have k (s : Set R) : Fintype.card {x // f x = s} = Fintype.card {x // g x = s} := by
    have eq {X : Type} [Fintype X] (v : X → Set R) :
        Fintype.card {x // v x = s} = (hits v s (sᶜ).toFinset).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp only [hits,mem_filter,mem_univ,true_and,Set.mem_toFinset,Set.mem_compl_iff]
      exact ⟨by rintro rfl; exact ⟨le_rfl,fun _ e => e⟩,
        fun ⟨p,q⟩ => Set.Subset.antisymm (fun y hy => byContradiction fun hn => q y hn hy) p⟩
    rw [eq f,eq g,counts f g h]
  let e (s : Set R) := Fintype.equivOfCardEq (k s)
  refine ⟨Equiv.ofFiberEquiv e,fun x => ?_⟩
  exact (e (f x) ⟨x,rfl⟩).property.symm
end

variable {F : Type} [Field F] [Algebra F K] [Fintype K]

theorem same_card (A B : Matrix I J F) (a b : K)
    (ha : Fintype.card J < (minpoly F a).natDegree)
    (hb : Fintype.card J < (minpoly F b).natDegree) :
    Fintype.card (LinearMap.ker (pencil A B a).mulVecLin) =
    Fintype.card (LinearMap.ker (pencil A B b).mulVecLin) := by
  have h := le_antisymm (pencil_le A B a b ha hb) (pencil_le A B b a hb ha)
  rw [Module.card_eq_pow_finrank (K := K), Module.card_eq_pow_finrank (K := K)
    (V := LinearMap.ker (pencil A B b).mulVecLin)]
  unfold Matrix.rank at h
  have hi := (pencil A B a).mulVecLin.finrank_range_add_finrank_ker
  have hj := (pencil A B b).mulVecLin.finrank_range_add_finrank_ker
  rw [h] at hi
  rw [Nat.add_left_cancel (hi.trans hj.symm)]

abbrev Row (F J : Type) := (J → F) × (J → F)

def sys (a : K) (x : J → K) : Row F J →ₗ[F] K where
  toFun r := ∑ j, (a*algebraMap F K (r.1 j) + algebraMap F K (r.2 j))*x j
  map_add' r s := by
    simp [mul_add,add_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' c r := by
    simp [Algebra.smul_def,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem iso_match [Fintype F] (a b : K)
    (ha : Fintype.card J < (minpoly F a).natDegree)
    (hb : Fintype.card J < (minpoly F b).natDegree) :
    ∃ e : (J → K) ≃ (J → K), ∀ x, LinearMap.ker (sys (F := F) a x) = LinearMap.ker (sys (F := F) b (e x)) := by
  let f (z : K) (x : J → K) := (LinearMap.ker (sys (F := F) z x) : Set (Row F J))
  suffices hh : ∀ s : Set (Row F J), Fintype.card {x // s ⊆ f a x} = Fintype.card {x // s ⊆ f b x} by
    obtain ⟨e,he⟩ := match_sets _ _ hh
    exact ⟨e,fun x => SetLike.coe_injective (he x)⟩
  intro s
  let A : Matrix s J F := Matrix.of fun r => r.val.1
  let B : Matrix s J F := Matrix.of fun r => r.val.2
  have eq (z : K) : Fintype.card {x // s ⊆ f z x} =
      Fintype.card (LinearMap.ker (pencil A B z).mulVecLin) := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    rw [LinearMap.mem_ker,funext_iff]
    exact ⟨fun p r => p r.property,fun p r h => p ⟨r,h⟩⟩
  rw [eq,eq,same_card A B a b ha hb]
end TwoProfiles
