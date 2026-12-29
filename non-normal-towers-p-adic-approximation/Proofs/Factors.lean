module

public import Proofs.Tower
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid Multiplicative

namespace Mapping

def rels (A : ℕ) : Set (FreeGroup Bool) :=
  {FreeGroup.of true * FreeGroup.of false * (FreeGroup.of false^A * FreeGroup.of true)⁻¹}

abbrev Bg (A : ℕ) := PresentedGroup (rels A)

def x (A : ℕ) : Bg A := PresentedGroup.of false

def t (A : ℕ) : Bg A := PresentedGroup.of true

lemma rel (A : ℕ) : t A * x A = x A^A * t A := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (rels := rels A) (x := FreeGroup.of true * FreeGroup.of false)
    (y := FreeGroup.of false^A * FreeGroup.of true) rfl
  rw [map_mul,map_mul,map_pow] at h
  exact h

lemma finite_gen (A : ℕ) : Group.FG (Bg A) := by
  rw [Group.fg_iff]
  exact ⟨_, PresentedGroup.closure_range_of (rels A),Set.finite_range _⟩

def stable (A : ℕ) : Height (Bg A) :=
  PresentedGroup.toGroup (f := fun b : Bool => ofAdd (if b then (1:ℤ) else 0)) (by
    rintro r (rfl : r = _)
    simp)

@[simp] lemma ht_x (A : ℕ) : ht (stable A) (x A) = 0 := by
  rw [ht, stable, x, PresentedGroup.toGroup.of]; rfl

@[simp] lemma ht_t (A : ℕ) : ht (stable A) (t A) = 1 := by
  rw [ht, stable, t, PresentedGroup.toGroup.of]; rfl

lemma onto (A : ℕ) : Function.Surjective (stable A) := by
  intro z
  refine ⟨(t A)^(toAdd z),toAdd.injective ?_⟩
  change ht (stable A) _ = _
  rw [ht_zpow, ht_t,mul_one]

end Mapping

open Mapping

def magnitude (p : ℕ) : Roles p → ℕ
  | none => 1
  | some b => degree p b.val

abbrev Factors (p : ℕ) (i : Roles p) := Bg (magnitude p i)

abbrev GroupAt (p : ℕ) := CoprodI (Factors p)

def heights (p : ℕ) (i : Roles p) : Height (Factors p i) := stable _

lemma finite_factors (p : ℕ) (i : Roles p) : Group.FG (Factors p i) := finite_gen _

lemma height_onto (p : ℕ) (i : Roles p) : Function.Surjective (heights p i) := onto _

lemma mag_pos (p : ℕ) (i : Roles p) : 0 < magnitude p i := by
  cases i with
  | none => exact Nat.zero_lt_one
  | some b => simp [magnitude,degree]

lemma mag_coprime (p : ℕ) (i : Roles p) : Nat.Coprime p (magnitude p i) := by
  cases i with
  | none => exact Nat.coprime_one_right _
  | some b =>
    simp only [magnitude,degree]
    have e : depth p = (depth p-1)+1 := by unfold depth; split <;> omega
    rw [e,pow_succ',mul_assoc]
    simp

def HasPOrders {B Y : Type} [Group B] (p : ℕ) (α : Motion B Y) :=
  ∀ g, ∃ n : ℕ, (α g)^(p^n) = 1

lemma open_orders {p : ℕ} [Fact p.Prime] {ι : Type} {B : ι → Type} [∀ i, Group (B i)]
    {H : Subgroup (CoprodI B)} (hh : IsOpenP p H) (i : ι) : HasPOrders p (actionAt H i) := by
  obtain ⟨N,hn,hN⟩ := hh
  have := hn.1
  intro g
  obtain ⟨j,hj⟩ := hn.quotient (QuotientGroup.mk' N (CoprodI.of g))
  have hg : (CoprodI.of g)^(p^j) ∈ N := by
    rw [← map_pow] at hj
    exact (QuotientGroup.eq_one_iff _).mp hj
  refine ⟨j, ?_⟩
  rw [actionAt, MonoidHom.comp_apply,← map_pow]
  ext u
  induction u using QuotientGroup.induction_on with
  | _ y =>
    change (↑((CoprodI.of g)^(p^j)*y) : CoprodI B ⧸ H) = ↑y
    symm
    rw [QuotientGroup.eq,← mul_assoc]
    exact hN (by simpa using hn.1.conj_mem _ hg y⁻¹)

end NonNormalTower
