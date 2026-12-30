module

public import Proofs.Geo.Fundamental
public import Proofs.Geo.Limit

/-! One copy of every torsion factor in each parity. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {ε : ℕ}

abbrev Factors (r : ℕ → ℕ) (m ε : ℕ) :=
  Σ i : degrees m ε, (Fin (r i) ⊕ Fin (r (i.val+1)))

def exponents (r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) (m ε : ℕ) (x : Factors r m ε) :=
  Sum.elim (t x.1) (t (x.1.val+1)) x.2

def freeCount (B : ℕ → ℕ) (m ε : ℕ) := ∑ d : degrees m ε, B d

def Reading (p : ℕ) (X : SSet.{u}) (m : ℕ) (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) :=
  ∀ d ≤ m+1, Records p X d (B d) (t d)

def Represents (A : X.Subcomplex) (z : Chains ℤ_[p] X m) (c : Chains ℚ_[p] X m) :=
  c - change (embed p) z ∈ relations ℚ_[p] A m

def Costs (p : ℕ) [Fact p.Prime] (c : Chains ℚ_[p] X m) (a : c.support → ℤ) :=
  ∀ i : c.support, ‖c i‖ = (p:ℝ)^(a i)

variable {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ}
    {z : Chains ℤ_[p] X m} {c : Chains ℚ_[p] X m} {a : c.support → ℤ}

lemma degree_mem (i : degrees m ε) : i.val ≤ m ∧ i.val%2 = ε := by
  simpa [degrees] using i.property

lemma count_split (B r : ℕ → ℕ) (t : ∀ i, Fin (r i) → ℕ) (m ε l h : ℕ) :
    l * freeCount B m ε + ∑ x, min l (exponents r t m ε x - h) =
    ∑ d : degrees m ε, visibleCount l h (B d) (t d) (t (d.val+1)) := by
  rw [freeCount,mul_sum,Fintype.sum_sigma]
  simp only [visibleCount,exponents,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    sum_add_distrib,add_assoc]

lemma reading_bound (u : Oriented A z) (v : Reading p X m B r t)
    (x : Chains ℤ_[p] X m) (e : change (embed p) x - (p:ℚ_[p])^h • change (embed p) z ∈
      relations ℚ_[p] A m) (l ε : ℕ) (hl : 0 < l)
    (n : (change (PadicInt.toZModPow (p:=p) (h+l)) x).support → ℕ)
    (kill : ∀ j : (change (PadicInt.toZModPow (p:=p) (h+l)) x).support,
      change (PadicInt.toZModPow (p:=p) (h+l)) x j * (p:Mod p (h+l))^(n j) = 0) :
    l * freeCount B m ε + ∑ i, min l (exponents r t m ε i - h) ≤ ∑ j, n j := by
  let R := Mod p (h+l)
  let f := PadicInt.toZModPow (p:=p) (h+l)
  have hc : RelativeCycle A (change f x) := by
    rw [←mem_cycles]
    have g := relations_le _ _ _ (u.reduce x (h+l) h e)
    have q := (cycles R A m).smul_mem ((p:R)^h) ((mem_cycles A _).mpr (change_cycle f u.1))
    simpa [f,R,Mod] using (cycles R A m).add_mem g q
  rw [count_split]
  refine count_scaled (S:=degrees m ε) (N:=fun i => visibleCount l h (B i) (t i) (t (i+1))) _ _ hc (u.2.2.2 _ (by omega)) (u.reduce x _ h e)
    (fun _ => (degree_mem _).1) (fun _ _ => (degree_mem _).2.trans (degree_mem _).2.symm)
    (fun i => ?_) n kill
  have g := (degree_mem i).1
  exact separated_digits (v _ (by omega)) (v _ (by omega)) _ _

end Profile

end CapVolume
