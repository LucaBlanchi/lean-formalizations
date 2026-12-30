module

public import Proofs.Cross.LensPair

/-! Uniform support bounds and high-precision separation on the product. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

abbrev ExampleP (p k a : ℕ) [Fact p.Prime] := PairLens p k (p^a) 1

def exSupport (A : Type) [CommRing A] (p k a : ℕ) [Fact p.Prime] :=
  supportVolume A (ExampleP p k a) (pairDim k 1)

def exMass (p k a : ℕ) [Fact p.Prime] := normVolume ℤ_[p] (ExampleP p k a) (pairDim k 1)

def basedVolume (p : ℕ) [Fact p.Prime] (z : Sc ℤ X n) :=
  sInf {t : ℝ | ∃ w, Rep (coeff (Int.castRingHom ℚ_[p]) z) w ∧ size w = t}

def PairGap (p k a : ℕ) [Fact p.Prime] :=
  (∃ z : Sc ℤ (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z) ∧
  ∀ z : Sc ℤ (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z →
    basedVolume p z < (exSupport (ZMod p) p k a : ℝ) ∧
    (exSupport (ZMod p) p k a : ℝ) < exMass p k a

lemma ex_basis (p k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    Basis Set.univ (pairClass (A:=A) p k (p^a) 1) :=
  pair_basis (Fact.out : p.Prime).one_lt (order_gt (p:=p) (dvd_pow_self _ ha.ne')) _ _

lemma ex_support_min (A : Type) [CommRing A] (p k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    ∃ z : Sc A (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z ∧
      z.support.card = exSupport A p k a := by
  let S := {t | ∃ z : Sc A (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z ∧ z.support.card = t}
  have t : S.Nonempty := ⟨_,_,ex_basis p k ha,rfl⟩
  exact Nat.sInf_mem t

lemma ex_support_le {z : Sc A (ExampleP p k a) (pairDim k 1+1)} (g : Basis Set.univ z) :
    exSupport A p k a ≤ z.support.card := Nat.sInf_le (show z.support.card ∈
      {t | ∃ z : Sc A (ExampleP p k a) (pairDim k 1+1), Basis Set.univ z ∧ z.support.card = t}
      from ⟨_,g,rfl⟩)

lemma ex_lower (p k : ℕ) [Fact p.Prime] (ha : 0 < a) :
    2^k ≤ exSupport (ZMod p) p k a := by
  obtain ⟨z,g,q⟩ := ex_support_min (ZMod p) p k ha
  have t := (pair_lowers (Fact.out : p.Prime).one_lt
    (order_gt (p:=p) (dvd_pow_self _ ha.ne')) g).1
  obtain ⟨c,e,f⟩ := sv_min (ZMod p) p k
  let l : Local (ZMod p) p := ⟨RingHom.id _,fun _ t => isUnit_iff_ne_zero.mpr t⟩
  exact (support_min l (dvd_refl _) c e).trans ((f.le.trans t).trans_eq q)

lemma ex_upper (p k : ℕ) [Fact p.Prime] :
    ∃ t : ℕ, ∀ a : ℕ, 0 < a → exSupport (ZMod p) p k a ≤ t := by
  obtain ⟨d,q⟩ := exists_nat_gt (pairings (1+1) * (1+2*Real.logb 2 p)^(1:ℕ))
  refine ⟨sv (ZMod p) p k * d * (pairDim k 1).choose 3,fun a ha => ?_⟩
  obtain ⟨z,g,e⟩ := pair_uppers (A:=ZMod p) (Fact.out : p.Prime).one_lt
    (order_gt (p:=p) (dvd_pow_self _ ha.ne')) k 1
  apply (ex_support_le g).trans (e.trans _)
  have f : sv (ZMod p) (p^a) 1 ≤ d := by exact_mod_cast ((sv_one p a 1 ha).trans q.le)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f)

lemma ex_gap (p k : ℕ) [Fact p.Prime] :
    ∃ a : ℕ, 0 < a ∧ (exSupport (ZMod p) p k a : ℝ) < exMass p k a := by
  obtain ⟨t,h⟩ := ex_upper p k
  obtain ⟨b,v⟩ := sv_unbounded p 0 t
  let a := b+1
  have ha : 0 < a := Nat.succ_pos _
  let u := ((p:ℝ)^b)⁻¹
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have gu : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have fu : 0 < u := by unfold u;positivity
  let d := exSupport (ZMod p) p k a
  refine ⟨a,ha,(lt_add_of_pos_right (d:ℝ) fu).trans_le ?_⟩
  unfold exMass normVolume
  refine le_csInf ⟨_,_,ex_basis p k ha,rfl⟩ ?_
  rintro _ ⟨z,g,rfl⟩
  have p₁ := (Fact.out : p.Prime).one_lt
  have p₂ := order_gt (p:=p) (dvd_pow_self p ha.ne')
  have e := ex_support_le (pair_basis_change PadicInt.toZMod p₁ p₂ g)
  have j := (pair_lowers p₁ p₂ (pair_basis_change (PadicInt.toZModPow a) p₁ p₂ g)).2
  have r : t < sv (ZMod (p^a)) (p^a) 1 := by exact_mod_cast v a le_rfl
  have w : d+1 ≤ (coeff (PadicInt.toZModPow a) z).support.card :=
    Nat.succ_le_of_lt ((h _ ha).trans_lt (r.trans_le j))
  apply le_trans _ (reduction_cost z b)
  calc
    _ = (1-u)*(d:ℝ) + u*(↑(d+1:ℕ):ℝ) := by push_cast;ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (sub_nonneg.mpr gu))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) fu.le)

end CyclicBar.Geo
