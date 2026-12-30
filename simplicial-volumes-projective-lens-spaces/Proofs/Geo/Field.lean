module

public import Proofs.Geo.Universal

/-! Rational p-adic bounds for all cyclic orders and all prime divisors. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

lemma test_unit (l : 1 < r) (z : (r:A) = 0) (e : Fin k → Bool)
    {c : Sc A (Odd r k) (2*k+2)} (g : Basis Set.univ c) :
    IsUnit (pair (allowed_odd k r) _ (tests e) c) := by
  let h := allowed_odd k r
  let w := stdSum r k (put (A:=A) h (le_refl (2*k+2)))
  obtain ⟨a,t⟩ := g.2.2.1 w (inside_univ _) (std_cycle h _)
  have f := rep_test (h:=h) (k:=k) (z:=a • c) (c:=w) ⟨std_cycle h _,t⟩ e
  rw [z,zero_dvd_iff,sub_eq_zero,map_smul,smul_eq_mul] at f
  have b : pair h _ (tests e) w = 1 := (std_value h _ _).trans (std_test l z e)
  exact IsUnit.of_mul_eq_one a ((mul_comm _ _).trans (f.symm.trans b))

lemma test_change {B : Type} [CommRing B] (φ : A →+* B)
    (e : Fin k → Bool) (z : Sc A (Lens h) (n+1)) :
    φ (pair h n (tests e) z) = pair h n (tests e) (coeff φ z) := by
  rw [pair_sum,pair_coeff]
  simp only [map_sum,map_mul,tests_map]

variable {p a : ℕ} [Fact p.Prime]

lemma order_gt (d : p ∣ r) : 1 < r :=
  (Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd (NeZero.pos _) d)

lemma test_p (d : p ∣ r) (e : Fin k → Bool) :
    ¬ (p:ℤ_[p]) ∣ pair (allowed_odd k r) _ (tests e) (oddClass r k) := by
  let φ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  have u := test_unit (order_gt d) ((ZMod.natCast_eq_zero_iff r p).mpr d) e (odd_basis r k)
  rintro ⟨b,hb⟩
  have f := congrArg φ hb
  rw [test_change,coeff_oddClass,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at f
  exact u.ne_zero f

lemma field_lower (hm : p^(a+1) ∣ r) (k : ℕ)
    (c : Sc ℚ_[p] (Odd r k) (2*k+2)) (h : Rep (oddClass r k) c) :
    min (2^k) ((p:ℝ)^(a+1)) ≤ size c := by
  have b : Basis Set.univ (coeff (incl p) (oddClass r k)) := by
    rw [coeff_oddClass];exact odd_basis _ _
  exact heavy_size hm (odd_basis r k) b
    (test_p (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) hm)) c (by rwa [coeff_oddClass])

lemma field_bounds (hm : p^(a+1) ∣ r) (t : ¬ p^(a+2) ∣ r)
    {z : Sc ℤ (Odd r k) (2*k+2)} (g : Basis Set.univ z) :
    (∃ c, Rep (coeff (Int.castRingHom ℚ_[p]) z) c ∧ size c ≤ (p:ℝ)^(a+1)) ∧
    ∀ c, Rep (coeff (Int.castRingHom ℚ_[p]) z) c → min (2^k) ((p:ℝ)^(a+1)) ≤ size c := by
  constructor
  · obtain ⟨c,q,u⟩ := rational_upper (p:=p) r k
    obtain ⟨x,b⟩ := hm
    have d : p.Coprime x := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun e => t (by
      rw [b,pow_succ];exact mul_dvd_mul_left _ e)
    rw [congrArg (Nat.cast : ℕ → ℚ_[p]) b,Nat.cast_mul,Nat.cast_pow,norm_mul,
      Padic.norm_natCast_eq_one_iff.mpr d,mul_one,norm_pow,Padic.norm_p,←inv_pow,inv_inv] at u
    obtain ⟨a,v,f⟩ := (odd_basis r k).units g
    have l := sign_move (D:=ℚ_[p]) v f (c:=c) (by rwa [coeff_oddClass])
    exact ⟨_,l.1,l.2.trans_le u⟩
  intro c q
  obtain ⟨a,v,f⟩ := g.units (odd_basis r k)
  have l := sign_move v f q
  rw [coeff_oddClass] at l
  exact (field_lower hm k _ l.1).trans_eq l.2

end CyclicBar.Geo
