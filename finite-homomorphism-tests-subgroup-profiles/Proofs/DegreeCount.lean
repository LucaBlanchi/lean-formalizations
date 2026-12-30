module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Proofs.Fibres

@[expose] public noncomputable section

namespace TwoProfiles.Siblings
open Module Classical Polynomial Finset

def weight (p n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (p : ℤ)^(n/d)

abbrev Degree (p n : ℕ) (K : Type) [Fact p.Prime] [Field K] [Algebra (ZMod p) K] :=
  {x : K // (minpoly (ZMod p) x).natDegree = n}

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [Finite K]

lemma count_divisors (h : finrank (ZMod p) K = n) (d : ℕ) (hd : 0 < d) (hdn : d ∣ n) :
    ∑ i ∈ d.divisors, Nat.card (Degree p i K) = p^d := by
  let P := (X ^ (p ^ d) - X : Polynomial (ZMod p))
  have hp := (Fact.out : p.Prime).one_lt
  have hn : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ hd.ne' hp
  have he (x : K) : (minpoly (ZMod p) x).natDegree ∈ d.divisors ↔ x ∈ P.rootSet K := by
    rw [Nat.mem_divisors,and_iff_left hd.ne',mem_rootSet,and_iff_right hn,
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ZMod p) x)).natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
      Nat.card_zmod,minpoly.dvd_iff]
  rw [← Tests.card_partition (fun x : K => (minpoly (ZMod p) x).natDegree),
    Nat.card_congr (Equiv.subtypeEquivRight he)]
  apply le_antisymm
  · rw [Nat.card_coe_set_eq]
    exact (ncard_rootSet_le P K).trans_eq (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hd.ne' hp)
  · obtain ⟨e⟩ : Nonempty (GaloisField p d →ₐ[ZMod p] K) :=
      FiniteField.nonempty_algHom_of_finrank_dvd (by rwa [GaloisField.finrank _ hd.ne',h])
    let _ := Fintype.ofFinite (GaloisField p d)
    have hc : Fintype.card (GaloisField p d) = p^d := by
      rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ hd.ne']
    have mem (x : GaloisField p d) : e x ∈ P.rootSet K := by
      rw [mem_rootSet,and_iff_right hn]
      unfold P
      rw [map_sub,map_pow,aeval_X,← map_pow,← hc,FiniteField.pow_card,sub_self]
    rw [← GaloisField.card p d hd.ne']
    exact Nat.card_le_card_of_injective (fun x => (⟨e x,mem x⟩ : P.rootSet K))
      fun _ _ he => e.injective (congrArg Subtype.val he)

lemma count_degree (hn : 0 < n) (h : finrank (ZMod p) K = n) :
    weight p n = (Nat.card (Degree p n K) : ℤ) := by
  have hd := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on
    (f := fun i => (Nat.card (Degree p i K) : ℤ)) (g := fun d => (p : ℤ)^d)
    {d | d ∣ n} (fun _ _ => Nat.dvd_trans)).mp (fun d hp e => by
      exact_mod_cast count_divisors h d hp e) n hn (dvd_refl _)
  simp only [Int.cast_id] at hd
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) * (p : ℤ)^b)] at hd
  exact hd

lemma has_degree (h : finrank (ZMod p) K = n) : Nonempty (Degree p n K) := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element (ZMod p) K
  exact ⟨a,((Field.primitive_element_iff_minpoly_natDegree_eq _ _).mp ha).trans h⟩

end TwoProfiles.Siblings
