module

public import Proofs.Geo.Parity

/-! A full integral profile permits a complementary summand on which p acts invertibly. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def Full (p : ℕ) (X : SSet.{u}) (d B : ℕ) {r : ℕ} (t : Fin r → ℕ) :=
  (∀ a, 0 < t a) ∧
  ∃ (i : Parts p B t →ₗ[ℤ] Cohomology ℤ X d) (j : Cohomology ℤ X d →ₗ[ℤ] Parts p B t),
    Function.LeftInverse j i ∧
    (∀ x, j x = 0 → ∃ w, (p:ℤ) • w = x) ∧ (∀ x, j x = 0 → (p:ℤ) • x = 0 → x = 0)

def Complete (p : ℕ) (X : SSet.{u}) (m : ℕ) (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) :=
  ∀ d ≤ m+1, Full p X d (B d) (t d)

variable {B C r s : ℕ} {t : Fin r → ℕ} {z : Fin s → ℕ}

omit [Fact p.Prime] in
lemma Full.records (u : Full p X d B t) : Records p X d B t := by
  obtain ⟨_,i,j,q,_⟩ := u
  exact ⟨i,j,q⟩

omit [Fact p.Prime] in
lemma Complete.reading {b a : ℕ → ℕ} {f : ∀ i, Fin (a i) → ℕ} (v : Complete p X m b a f) :
    Reading p X m b a f := fun d e => (v d e).records

lemma digit_rem (p : ℕ) [Fact p.Prime] (x : ℤ) :
    ∃ (a : Fin p) (b : ℤ), x = a.val + (p:ℤ)*b := by
  have ht := (Fact.out : p.Prime).pos
  have hp : (0:ℤ) < p := by positivity
  exact ⟨⟨(x%p).toNat, by have := Int.emod_lt_of_pos x hp;omega⟩,x/p,by
    simp [Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne'),Int.emod_add_mul_ediv]⟩

lemma digit_quotient {t : ℕ} (x : Mod p t) :
    ∃ (a : Fin p) (b : Mod p t), x = a.val + (p:ℤ) • b := by
  obtain ⟨a,b,e⟩ := digit_rem p x.val
  refine ⟨a,b,?_⟩
  simpa [zsmul_eq_mul] using congrArg (Int.cast : ℤ → Mod p t) e

lemma digit_killed {t : ℕ} (e : 0 < t) (x : Mod p t) (g : (p:ℤ) • x = 0) :
    ∃ a : Fin p, x = (p:Mod p t)^(t-1) * a.val := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  have r : p^(n+1) ∣ p * x.val := by
    rw [←ZMod.natCast_eq_zero_iff]
    simpa [zsmul_eq_mul] using g
  have r : p * p^n ∣ p * x.val := (pow_succ' p n) ▸ r
  have q := (Fact.out : p.Prime).pos
  obtain ⟨b,w⟩ := Nat.dvd_of_mul_dvd_mul_left q r
  have v := x.val_lt
  rw [w,pow_succ] at v
  refine ⟨⟨b,Nat.lt_of_mul_lt_mul_left v⟩,?_⟩
  simpa using congrArg (Nat.cast : ℕ → Mod p (n+1)) w

end Profile

end CapVolume
