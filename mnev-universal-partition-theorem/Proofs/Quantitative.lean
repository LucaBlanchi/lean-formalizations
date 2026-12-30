module

public import Proofs.Size
public import Proofs.Partition
public import Proofs.Chirotope
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public noncomputable section

namespace Mnev
variable {N K W E : Type}

/-- Labels and ordered table entries for one sign pattern. The same label
set meets the estimate for every straight-line description of the family. -/
def SizeBound [Fintype N] (f : K → MvPolynomial N ℤ) (E : Type) [Fintype E] :=
  ∀ l, Computes f l →
    let B := 127 + 100 * Fintype.card N + 79 * Nat.card K + 300 * l
    Fintype.card E ≤ B ∧ Fintype.card (E × E × E) ≤ B^3 ∧
    ∀ i : ℕ, i < Fintype.card E → i.size ≤ 9 + (Fintype.card N + Nat.card K + l + 1).size

lemma Partition.axioms {f : K → MvPolynomial N ℤ} {a b c u : E} {r : N → Fin 4 → E}
    {t : K → Fin 3 → E} {χ : (K → Ordering) → E → E → E → Ordering}
    (h : Partition f a b c u r t χ) (σ : K → Ordering) : SimpleAcyclic (χ σ) := by
  obtain ⟨_,_,basis,simple,localSix,_⟩ := h
  apply (localSix σ).chirotope ⟨a,b,c,basis σ⟩
  intro i j ij
  rcases simple σ i j ij with ha|hb|hc
  · exact ⟨a,ha⟩
  · exact ⟨b,hb⟩
  exact ⟨c,hc⟩

namespace Layout

variable [Fintype W] [Fintype K]

lemma labels (c : Circuit W N K) :
    Fintype.card (Space c) = 27 + 50 * Fintype.card W + 29 * Fintype.card K := by
  have side : Fintype.card Side = 4 := by decide
  have mark : Fintype.card (Mark W K) = Fintype.card (Tag W K × Fin 5) :=
    Fintype.card_congr ⟨fun m => (m.tag,m.slot),fun m => ⟨m.1,m.2⟩,fun _ => rfl,fun _ => rfl⟩
  simp only [Space,Lab,E,Label,Wing,Rules,Fintype.card_sum,Fintype.card_option,
    mark,Fintype.card_prod,side,Tag,Fintype.card_fin,Fintype.card_unit]
  ring

lemma efficient [Fintype N] (f : K → MvPolynomial N ℤ) :
    ∃ (W : Type) (_ : Fintype W) (c : Circuit W N K), Compiler c f ∧ SizeBound f (Space c) := by
  classical
  have h := available f
  obtain ⟨S,sl,out⟩ := Nat.find_spec h
  obtain ⟨V,v,c,C,b⟩ := Expr.bounded sl f out
  refine ⟨V,v,c,C,fun l hl => ?_⟩
  have le := Nat.find_min' h hl
  have upper : Fintype.card (Space c) ≤
      127 + 100 * Fintype.card N + 79 * Nat.card K + 300 * l := by
    rw [labels,Nat.card_eq_fintype_card]
    omega
  refine ⟨upper,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,← pow_two,← pow_succ']
    exact Nat.pow_le_pow_left upper 3
  intro i hi
  rw [Nat.size_le,pow_add,show (2 : ℕ)^9 = 512 by decide]
  have := Nat.lt_size_self (Fintype.card N + Nat.card K + l + 1)
  omega

end Layout
end Mnev
