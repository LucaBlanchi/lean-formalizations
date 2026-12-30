module

public import Proofs.BiasSaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace ManovaMoments
open Matrix Finset Function
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace Bias
open Filter Topology
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {γ p s t y ρ a δ R C : ℝ} {z : ℂ} {A P : Mat ι} {b : Bits ι}

variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {f : Fin j → V} {S : Finset V}

def singletons (f : Fin j → V) := univ.filter (fun x => degree f x = 1)
def thin (f : Fin j → V) := ∀ x, degree f x ≤ 2

theorem single_iff (x : V) : x ∈ singletons f ↔ degree f x = 1 := by simp [singletons]

theorem product_zero (p : ℝ) (h : ¬ singletons f ⊆ S) :
    productWeight p (degree f) S = 0 := by
  obtain ⟨x,hx,hS⟩ := not_subset.mp h
  rw [productWeight,prod_eq_zero (mem_compl.mpr hS) (by rw [(single_iff x).mp hx,δbit_one]),mul_zero]

theorem product_top (p : ℝ) (hf : Surjective f) (ht : thin f) :
    productWeight p (degree f) (singletons f) =
      bernVar p ^ (Fintype.card V - (singletons f).card) := by
  have he (x : V) (hx : x ∈ (singletons f)ᶜ) : degree f x = 2 := by
    have := (single_iff x).not.mp (mem_compl.mp hx)
    have := degree_pos hf x
    have := ht x
    omega
  rw [productWeight,prod_eq_one (fun x hx => by rw [(single_iff x).mp hx,slopeBit_one]),one_mul,
    prod_congr rfl fun x hx => by rw [he x hx,δbit_two],prod_const,card_compl]

theorem degree_total (f : Fin j → V) (S : Finset V) :
    (∑ x, (degree f x + if x ∈ S then 1 else 0)) = j + S.card := by
  rw [sum_add_distrib,degree_sum,←sum_filter,filter_mem_eq_inter,univ_inter]
  simp

theorem thin_count (hf : Surjective f) (ht : thin f) :
    j + (singletons f).card = 2*Fintype.card V := by
  have he (x : V) : (degree f x + if x ∈ singletons f then 1 else 0) = 2 := by
    simp only [single_iff]
    have := degree_pos hf x
    have := ht x
    split <;> omega
  rw [←degree_total f,sum_congr rfl (fun x _ => he x)]
  simp [mul_comm]

theorem strict_degree (hf : Surjective f) (hs : singletons f ⊆ S)
    (ht : ¬ (thin f ∧ S=singletons f)) :
    2*Fintype.card V < j + S.card := by
  let d (x : V) := degree f x + if x ∈ S then 1 else 0
  have hl (x : V) : 2 ≤ d x := by
    have hd := degree_pos hf x
    unfold d
    split
    · omega
    next hx =>
      have : degree f x ≠ 1 := fun h => hx (hs ((single_iff x).mpr h))
      omega
  have hu : ∃ x, 2 < d x := by
    by_contra! hu
    apply ht
    constructor
    · intro x
      specialize hu x
      unfold d at hu;omega
    exact Subset.antisymm (fun x hx => (single_iff x).mpr (by
      specialize hu x
      unfold d at hu
      rw [ite_eq_left hx] at hu
      have := degree_pos hf x;omega)) hs
  obtain ⟨x,hx⟩ := hu
  have he := sum_lt_sum (s:=univ) (fun i _ => hl i) ⟨x,mem_univ _,hx⟩
  rw [sum_const,card_univ,smul_eq_mul,mul_comm] at he
  rw [←degree_total f]
  exact he


end Bias

end ManovaMoments
