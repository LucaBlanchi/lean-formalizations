module

public import Proofs.Geo.Field

/-! Detection over local rings by reduction of the top test. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

/-- A residue map detecting units. -/
structure Local (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] where
  ρ : A →+* ZMod p
  detects : ∀ a, ρ a ≠ 0 → IsUnit a

def padic (p : ℕ) [Fact p.Prime] : Local ℤ_[p] p where
  ρ := PadicInt.toZMod
  detects := by
    intro x h
    rw [Ne,←RingHom.mem_ker,PadicInt.ker_toZMod] at h
    exact of_not_not h

def finite (p : ℕ) [Fact p.Prime] {b : ℕ} (u : 0 < b) : Local (ZMod (p^b)) p where
  ρ := ZMod.castHom (dvd_pow_self p u.ne') _
  detects := by
    intro x h
    rw [←ZMod.natCast_zmod_val x,map_natCast] at h
    rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out u]
    exact mt (ZMod.natCast_eq_zero_iff _ _).mpr h

lemma Basis.mul {z : Sc A X (n+1)} (g : Basis Set.univ z) {a : A} (u : IsUnit a) :
    Basis Set.univ (a • z) := by
  obtain ⟨b,rfl⟩ := u
  refine ⟨inside_univ _,?_,?_,?_⟩
  · have t : bd z = 0 := g.2.1
    change bd _ = 0
    rw [map_smul,t,smul_zero]
  · intro w e h
    obtain ⟨t,f⟩ := g.2.2.1 w e h
    exact ⟨t * ↑(b⁻¹),by rwa [smul_smul,mul_assoc,Units.inv_mul, mul_one]⟩
  intro t h
  rw [smul_smul] at h
  exact b.isUnit.mul_left_eq_zero.mp (g.2.2.2 _ h)


lemma coeff_basis {B : Type} [CommRing B] (φ : A →+* B)
    {c : Sc A (Odd r k) (2*k+2)} (g : Basis Set.univ c) : Basis Set.univ (coeff φ c) := by
  obtain ⟨u,b,e⟩ := (odd_basis r k).units g
  have t := coeff_fills φ e
  rw [map_sub,coeff_smul,coeff_oddClass] at t
  apply ((odd_basis r k).mul (b.map φ)).replace _ t
  change bd _ = 0
  rw [←coeff_bd,show bd c = 0 from g.2.1,map_zero]

lemma Local.unit (l : Local A p) (d : p ∣ r)
    {c : Sc A (Odd r k) (2*k+2)} (g : Basis Set.univ c) (e : Fin k → Bool) :
    IsUnit (pair (allowed_odd k r) _ (tests e) c) := by
  apply l.detects
  rw [test_change]
  exact (test_unit (order_gt d) ((ZMod.natCast_eq_zero_iff _ _).mpr d) e (coeff_basis l.ρ g)).ne_zero

lemma Local.basis (l : Local A p) (d : p ∣ r) (e : Fin k → Bool)
    {c : Sc A (Odd r k) (2*k+2)} (z : Cycle c)
    (u : IsUnit (pair (allowed_odd k r) _ (tests e) c)) : Basis Set.univ c := by
  obtain ⟨t,v⟩ := (odd_basis r k).2.2.1 c (inside_univ _) z
  have q := rep_test (z:=t • oddClass r k) (c:=c) ⟨z,v⟩ e
  have f := map_dvd l.ρ q
  rw [map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr d,zero_dvd_iff,map_sub,sub_eq_zero,
    map_smul,smul_eq_mul,map_mul] at f
  refine ((odd_basis r k).mul (l.detects t ?_)).replace z v
  intro ht
  rw [ht,zero_mul] at f
  exact (u.map l.ρ).ne_zero f

end CyclicBar.Geo
