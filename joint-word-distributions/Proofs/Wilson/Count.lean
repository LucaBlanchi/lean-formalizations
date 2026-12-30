module
public import Proofs.Wilson.Rescale

@[expose] public noncomputable section
namespace WordTests.Wilson
open Function Module Pencil
open scoped Classical commutatorElement

variable {F K : Type} [Field F] [Field K] [Algebra F K] {L : Dual F K} {a b : K}

variable [Finite F] [Finite K] [FiniteDimensional F K]

omit [FiniteDimensional F K] in
theorem outside_card (F K : Type) [Field F] [Field K] [Algebra F K] [Finite F] [Finite K] :
    Nat.card {b : K // Outside F b} = Nat.card K - Nat.card F := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  let S := Set.range (algebraMap F K)
  rw [show Outside F = (fun b : K => b ∉ S) by ext; simp [S,Outside]]
  change Nat.card ↥Sᶜ = _
  rw [← Nat.card_range_of_injective (algebraMap F K).injective]
  simp only [Nat.card_eq_fintype_card, Fintype.card_compl_set,S]

theorem count (hl : L ≠ 0) (a : K) (all : ∀ b : K, Outside F b → ∃ T, fits L a b T) :
    (Nat.card K - Nat.card F) * (Nat.card F - 1) ≤ Nat.card F ^ 4 * finrank F K := by
  let B := {b : K // Outside F b}
  let D := Σ T : Label F, {b : K // fits L a b T}
  let : Finite (Label F) := Module.finite_of_finite F
  let := Fintype.ofFinite (Label F)
  choose T hT using fun b : B => all b.1 b.2
  let enc (x : B × Fˣ) : D :=
    ⟨x.2.val • T x.1, x.1.val, rescale (hT x.1) x.2⟩
  have inj : Injective enc := by
    rintro ⟨b,u⟩ ⟨c,v⟩ e
    have bc : b = c := Subtype.ext (congrArg (fun z : D => z.2.val) e)
    subst c
    have he : u.val • T b = v.val • T b := congrArg Sigma.fst e
    have hn : T b ≠ 0 := fits_nonzero hl (hT b)
    have heq : u.val = v.val := smul_left_injective F (m := T b) hn he
    exact Prod.ext rfl (Units.ext heq)
  have card : Nat.card (Label F) = Nat.card F ^ 4 := by
    unfold Label Module.End
    rw [card_hom F, Subspace.dual_finrank_eq,finrank_prod,Module.finrank_self]
  have he := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod, Nat.card_units,show Nat.card B = _ from outside_card F K] at he
  refine he.trans ?_
  unfold D
  rw [Nat.card_sigma,← card,Nat.card_eq_fintype_card]
  exact (Finset.sum_le_sum (fun T _ => count_roots hl a T)).trans (by simp)

theorem numerical (p e : ℕ) (hp : 3 ≤ p) (he : 5 ≤ e) :
    p^4 * e < (p^e - p) * (p-1) := by
  have h : p^4 * (e+1) ≤ p^e * (p-1) := by
    induction e, he using Nat.le_induction with
    | base =>
      rw [show 5 = 4+1 by rfl, pow_succ p 4,mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)])
    | succ n hn ih =>
      rw [pow_succ p n, mul_right_comm (p^n)]
      refine le_trans ?_ (Nat.mul_le_mul_right p ih)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
  have h1 : p ≤ p^e := Nat.le_self_pow (by omega : e ≠ 0) p
  have hs : p*(p-1) < p^4 := by
    exact (Nat.mul_le_mul_left p (Nat.sub_le p 1)).trans_lt (by
      rw [← sq]; exact pow_lt_pow_right₀ (by omega) (by decide : 2 < 4))
  rw [Nat.sub_mul]
  have hh : p*(p-1) ≤ p^e*(p-1) := Nat.mul_le_mul_right _ h1
  nlinarith [Nat.sub_add_cancel hh]

end WordTests.Wilson
