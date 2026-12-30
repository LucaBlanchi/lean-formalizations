module

public import Proofs.Geo.Price

/-! Dropping a simplex strictly reduces the quotient norm. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

abbrev reduceAt (p : ℕ) {b d : ℕ} (e : b ≤ d) :=
  ZMod.castHom (pow_dvd_pow p e) (ZMod (p^b))

variable {d : ℕ}

lemma price_cast (hb : 0 < b) (e : b ≤ d) (x : ZMod (p^d)) :
    price p b (reduceAt p e x) * p^(d-1) ≤ price p d x * p^(b-1) := by
  obtain ⟨y,h,f⟩ := (minimum_lift (hb.trans_le e) x).1
  have t := (minimum_lift hb (reduceAt p e x)).2
    (show (price p d x:ℝ) / (p:ℝ)^(d-1) ∈ {q : ℝ | ∃ z : ℤ_[p],
      PadicInt.toZModPow b z = reduceAt p e x ∧ ‖z‖ = q} from
      ⟨y,by rw [←PadicInt.zmod_cast_comp_toZModPow _ _ e,RingHom.comp_apply,h],f⟩)
  have hp := (Fact.out : p.Prime).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at t
  exact_mod_cast t

lemma lower_count (hb : 0 < b) (e : b ≤ d) (c : Sc (ZMod (p^d)) X n) :
    tally (price p b) (coeff (reduceAt p e) c) * p^(d-1) ≤ tally (price p d) c * p^(b-1) ∧
    (tally (price p b) (coeff (reduceAt p e) c) * p^(d-1) = tally (price p d) c * p^(b-1) →
      (coeff (reduceAt p e) c).support.card = c.support.card) := by
  have u := coeff_support (reduceAt p e) c
  have g : tally (price p b) (coeff (reduceAt p e) c) =
      ∑ i ∈ c.support, price p b (reduceAt p e (c i)) := (quotientFee p b).tallies _ _ u
  rw [g,tally,sum_mul,sum_mul]
  have h (i : Sing X n) (_ : i ∈ c.support) := price_cast hb e (c i)
  refine ⟨sum_le_sum h,fun t => ?_⟩
  apply congrArg Finset.card
  refine Subset.antisymm u fun i hi => ?_
  by_contra v
  have z : reduceAt p e (c i) = 0 := Finsupp.notMem_support_iff.mp v
  have f := (sum_eq_sum_iff_of_le h).mp t i hi
  rw [z,show price p b 0 = 0 from (quotientFee p b).zero,zero_mul] at f
  have hp := (Fact.out : p.Prime).pos
  have pos : 0 < price p d (c i) := (quotientFee p d).pos _ (Finsupp.mem_support_iff.mp hi)
  exact (by positivity : 0 < price p d (c i) * p^(b-1)).ne f

lemma rate_equiv (_hb : 0 < b) (_e : b ≤ d) (p : ℕ) [Fact p.Prime] (r : ℕ) [NeZero r] (k : ℕ) :
    quotientVolume p d r k ≤ quotientVolume p b r k ↔
      tariffVolume (price p d) r k * p^(b-1) ≤ tariffVolume (price p b) r k * p^(d-1) := by
  have hp := (Fact.out : p.Prime).pos
  rw [quotientVolume,quotientVolume,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

lemma rate_strict (hb : 0 < b) (e : b ≤ d)
    (t : p^(b-1)*sv (ZMod (p^b)) r k < sv (ZMod (p^d)) r k) :
    quotientVolume p b r k < quotientVolume p d r k := by
  by_contra! h
  have g := (rate_equiv hb e _ _ _).mp h
  obtain ⟨z,f,q⟩ := tariff_min (price p d) r k
  let c := coeff (reduceAt p e) z
  have u := tariff_le (price p b) (coeff_basis (reduceAt p e) f)
  have w := lower_count hb e z
  rw [←q] at g
  have v := Nat.le_of_mul_le_mul_right (w.1.trans g) (pow_pos (Fact.out : p.Prime).pos _)
  have m := w.2 (le_antisymm w.1 (g.trans (Nat.mul_le_mul_right _ u)))
  obtain ⟨y,i,j⟩ := sv_min (ZMod (p^b)) r k
  have bnd := (tariff_le (price p b) i).trans
    ((quotientFee p b).high y fun a => charge_le _ _ _ (Fact.out : p.Prime).pos)
  rw [j,mul_comm] at bnd
  exact t.not_ge ((sv_le f).trans (m.symm.le.trans
    (((quotientFee p b).low c).trans (v.trans bnd))))

end CyclicBar.Geo
