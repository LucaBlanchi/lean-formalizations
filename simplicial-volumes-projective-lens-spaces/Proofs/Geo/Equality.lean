module

public import Proofs.Geo.Single

/-! Exact rational 2-adic volume and independence of the integral orientation. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

def RationalVolume (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] (n : ℕ) (t : ℝ) :=
  (∃ z : Sc ℤ X (n+1), Basis Set.univ z) ∧
  ∀ z : Sc ℤ X (n+1), Basis Set.univ z → LeastRep ℚ_[p] (coeff (Int.castRingHom ℚ_[p]) z) t

variable {D : Type} [NormedField D]

lemma sign_move {a : ℤ} (u : IsUnit a) {z w : Sc ℤ X (n+1)}
    (e : Fills Set.univ (w-a • z)) {c : Sc D X (n+1)}
    (h : Rep (coeff (Int.castRingHom D) z) c) :
    Rep (coeff (Int.castRingHom D) w) ((a:D) • c) ∧ size ((a:D) • c) = size c := by
  refine ⟨⟨(rep_smul (a:D) h).1,?_⟩,by rw [size_scalar,sign_size u,one_mul]⟩
  have t := coeff_fills (Int.castRingHom D) e
  rw [map_sub,coeff_smul,Int.coe_castRingHom] at t
  simpa only [sub_sub_sub_cancel_right] using (rep_smul (a:D) h).2.sub t

lemma least_orientation {t : ℝ} {z : Sc ℤ X (n+1)} (g : Basis Set.univ z)
    (l : LeastRep D (coeff (Int.castRingHom D) z) t)
    {w : Sc ℤ X (n+1)} (b : Basis Set.univ w) : LeastRep D (coeff (Int.castRingHom D) w) t := by
  constructor
  · obtain ⟨a,u,e⟩ := g.units b
    obtain ⟨c,h,v⟩ := l.1
    exact ⟨_,(sign_move u e h).1,(sign_move u e h).2.trans v⟩
  intro c h
  obtain ⟨a,u,e⟩ := b.units g
  exact (l.2 _ (sign_move u e h).1).trans_eq (sign_move u e h).2

lemma power_test {a : ℕ} (hm : r = 2^(a+1)) (l : 1 ≤ k) :
    pair (allowed_odd k r) _ (oddTest k) (oddClass r k) = 1 := by
  cases a with
  | zero =>
    have : r = 2 := by omega
    subst r
    exact (projective_odd _).2
  | succ a =>
    have d : 4 ∣ r := hm.symm ▸ (pow_dvd_pow 2 (by omega : 2 ≤ a+1+1))
    cases k with
    | zero => omega
    | succ k => exact (lens_odd d k).2

lemma rational_binary {a : ℕ} (hm : r = 2^(a+1)) (l : a+1 ≤ k) :
    RationalVolume 2 (Odd r k) (2*k+1) (2^(a+1)) := by
  have b : Basis Set.univ (coeff (incl 2) (oddClass r k)) := by
    rw [coeff_oddClass];exact odd_basis _ _
  have s (c : Sc ℚ_[2] (Odd r k) (2*k+2)) (h : Rep (oddClass r k) c) :
      2^(a+1) ≤ size c := by
    have d := heavy_size (dvd_of_eq hm.symm) (odd_basis r k) b
      (all_odd (hm.symm ▸ dvd_pow_self 2 (Nat.succ_ne_zero _)) (power_test hm (by omega : 1 ≤ k))) c (by rwa [coeff_oddClass])
    rw [Nat.cast_ofNat,min_eq_right (pow_le_pow_right₀ (by norm_num) l)] at d
    exact d
  obtain ⟨c,t,e⟩ := rational_upper (p:=2) r k
  rw [congrArg (Nat.cast : ℕ → ℚ_[2]) hm,Nat.cast_pow,norm_pow,Padic.norm_p,←inv_pow,inv_inv,Nat.cast_ofNat] at e
  refine ⟨⟨_,odd_basis r k⟩,fun _ g => least_orientation (odd_basis r k) ?_ g⟩
  rw [coeff_oddClass]
  exact ⟨⟨_,t,le_antisymm e (s c t)⟩,s⟩

lemma binary_strict {a : ℕ} (l : a ≤ k+1) :
    (2:ℝ)^a < 3*2^k ∧ 3*2^k < (2:ℝ)^(k+2) := by
  have p := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l
  have q := pow_pos (by norm_num : (0:ℝ) < 2) k
  rw [pow_succ] at p
  rw [pow_add]
  constructor <;> linarith

end CyclicBar.Geo
