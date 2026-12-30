module

public import Proofs.CutLine

@[expose] public noncomputable section

namespace TwoProfiles.Planes
open Module Classical Siblings Tests H
open scoped commutatorElement
variable {n : ℕ} {K : Type} [Field K] [Algebra F K] {a b : K}

abbrev Pair := {d : D 2 × D 2 // d.1 ≠ 1 ∧ d.2 ≠ 1 ∧ d.1 ≠ d.2}

lemma pair_card : Fintype.card Pair = 6 := by decide

def transform (b : K) (d : Pair) : K := lin b d.val.2 / lin b d.val.1

namespace Cut

open Polynomial

lemma same_min [Finite K] (S : K →+ K) (hi : S 1 ≠ 0)
    (he : ∀ x : K, S (a*x) = b * S x) :
    minpoly F a = minpoly F b := by
  have h (P : Polynomial F) : S (aeval a P) = (aeval b P) * S 1 := by
    induction P using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_mul]
    | monomial n c =>
      have e (k : ℕ) : S (a^k) = b^k * S 1 := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ',he,ih,pow_succ',mul_assoc]
      rw [← C_mul_X_pow_eq_monomial,map_mul (aeval a),map_mul (aeval b),aeval_C,aeval_C,
        map_pow (aeval a),map_pow (aeval b),aeval_X,aeval_X,← Algebra.smul_def,
        ← Algebra.smul_def,ZMod.map_smul,e,smul_mul_assoc]
  have h0 := h (minpoly F a)
  rw [minpoly.aeval,map_zero] at h0
  have ha := Algebra.IsIntegral.isIntegral (R := F) a
  exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha)
    ((mul_eq_zero.mp h0.symm).resolve_right hi) (minpoly.monic ha)

lemma obstruction [Finite K] (hn : 2 ≤ n) (ha : (minpoly F a).natDegree = n)
    (C : Cut a) (f : C.P →* H 2 b) (hi : Function.Injective f) (h : 16 < Nat.card K) :
    ∃ d : Pair, minpoly F a = minpoly F (transform b d) := by
  obtain ⟨hr,hs⟩ := R_one f hi
  let c := R f C.y / R f 1
  have he : minpoly F a = minpoly F c := by
    apply same_min (top f) hs
    intro x
    apply mul_left_cancel₀ hr
    rw [image_all f h hi,← mul_assoc,show R f 1 * c = R f C.y from mul_div_cancel₀ _ hr]
  have hc : Full 2 c := full_degree hn (K := K) (p := 2) ⟨c,by rwa [← he]⟩
  let x := (f (C.lift 1)).d
  let y := (f (C.lift C.y)).d
  have hx : x ≠ 1 := fun e => hr (show lin b x = 0 by rw [e,lin_one])
  have hy : y ≠ 1 := by
    intro h
    apply hc.ne_zero
    change lin b y / _ = 0
    rw [h,lin_one,zero_div]
  have hxy : x ≠ y := by
    intro e
    apply hc 1
    change lin b y / lin b x = _
    rw [← e,div_self (show lin b x ≠ 0 from hr),map_one]
  exact ⟨⟨(x,y),hx,hy,hxy⟩,he⟩

end Cut
end TwoProfiles.Planes
