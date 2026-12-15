module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

namespace Matrices

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Resultant of the derivative and a vertical translate, with fixed degree
bounds, including singular reductions. -/
noncomputable def exceptionalCritical (n : ℕ) (g : R[X]) : R[X] :=
  resultant ((derivative g).map C) (g.map C + C X) (n-1) n

theorem exceptionalCritical_map (φ : R →+* S) (n : ℕ) (g : R[X]) :
    (exceptionalCritical n g).map φ = exceptionalCritical n (g.map φ) := by
  let ψ := Polynomial.mapRingHom φ
  change ψ (exceptionalCritical n g) = _
  rw [exceptionalCritical, exceptionalCritical, ← resultant_map_map,
      Polynomial.map_add, Polynomial.map_C, derivative_map, Polynomial.map_map,
      Polynomial.map_map, Polynomial.map_map, Polynomial.map_map]
  have he : ψ.comp C = C.comp φ := by ext; simp [ψ]
  rw [he]
  have hX : ψ X = X := Polynomial.map_X φ
  rw [hX]

theorem exceptionalCritical_eval (n : ℕ) (g : R[X]) (a : R) :
    eval a (exceptionalCritical n g) = resultant (derivative g) (g + C a) (n-1) n := by
  let ψ : R[X] →+* R := evalRingHom a
  change ψ (exceptionalCritical n g) = _
  rw [exceptionalCritical, ← resultant_map_map, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_map, Polynomial.map_map]
  have he : ψ.comp C = RingHom.id R := by ext; simp [ψ]
  rw [he]
  have hX : ψ X = a := eval_X
  rw [hX, Polynomial.map_id, Polynomial.map_id]

lemma exceptional_multiset_resultant [Nontrivial R] (s : Multiset R) (G : R[X]) (n : ℕ)
    (hg : G.natDegree ≤ n) :
    resultant (s.map (fun x => X - C x)).prod G s.card n =
      (s.map (fun x => G.eval x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hm := resultant_mul_left (X-C a) (s.map (fun x => X-C x)).prod G n hg
    rw [natDegree_X_sub_C, natDegree_multiset_prod_X_sub_C_eq_card] at hm
    have hh := resultant_X_sub_C_pow_left a G 1 n hg
    rw [pow_one, pow_one] at hh
    rw [add_comm, hm, ih, hh]

end Matrices
