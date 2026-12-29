module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
open Finset
namespace SpectralRadii

/-- At each choice of k positions there are at most M allowed assignments
of their labels. The positions need not be uniquely recoverable. -/
theorem count_forced {l k M : ℕ} (W : Finset (Fin l → Fin 65))
    (p : Fin M → Finset (Fin l) → Fin l → Fin 65)
    (h : ∀ w ∈ W, ∃ i S, S.card = k ∧ ∀ j ∈ S, w j = p i S j) :
    W.card ≤ M * l.choose k * 65^(l-k) := by
  classical
  let C := (univ : Finset (Fin M)) ×ˢ (powersetCard k (univ : Finset (Fin l)))
  let V := fun x : Fin M × Finset (Fin l) =>
    W.filter fun w => ∀ j ∈ x.2, w j = p x.1 x.2 j
  have sub : W ⊆ C.biUnion V := by
    intro w hw
    obtain ⟨i,S,hc,he⟩ := h w hw
    exact mem_biUnion.mpr ⟨(i,S), mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr
      ⟨subset_univ _,hc⟩⟩,mem_filter.mpr ⟨hw,he⟩⟩
  have bound (x) (hx : x ∈ C) : (V x).card ≤ 65^(l-k) := by
    have hc := (mem_powersetCard.mp (mem_product.mp hx).2).2
    let pick := fun (w : ↥(V x)) (i : ↥(x.2ᶜ : Finset (Fin l))) => w.val i.val
    have hi : Function.Injective pick := by
      intro u v huv
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ x.2
      · exact ((mem_filter.mp u.property).2 j hj).trans ((mem_filter.mp v.property).2 j hj).symm
      · exact congrFun huv ⟨j,mem_compl.mpr hj⟩
    simpa [Fintype.card_fun,card_compl,hc] using Fintype.card_le_of_injective pick hi
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)

  have H := sum_le_sum (s := C) (f := fun x => (V x).card) (g := fun _ => 65^(l-k)) bound
  simpa [C,card_product,card_powersetCard,sum_const] using H

end SpectralRadii
