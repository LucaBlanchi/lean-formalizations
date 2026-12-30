module

public import Proofs.Geo.Reduction
public import Proofs.Geo.Count

/-! From a fundamental cycle to all its finite-precision reductions. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

abbrev embed (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

def Oriented (A : X.Subcomplex) (z : Chains ℤ_[p] X m) :=
  RelativeCycle A z ∧
  (∀ c : Chains ℤ_[p] X m, RelativeCycle A c → ∃ t : ℤ_[p],
    c - t • z ∈ relations ℤ_[p] A m) ∧
  change (embed p) z ∉ relations ℚ_[p] A m ∧
  ∀ k : ℕ, 0 < k → Detects A (change (PadicInt.toZModPow k) z)

variable {z : Chains ℤ_[p] X m}

lemma Oriented.inject (u : Oriented A z)
    (x : Chains ℤ_[p] X m) (t : RelativeCycle A x)
    (h : change (embed p) x ∈ relations ℚ_[p] A m) : x ∈ relations ℤ_[p] A m := by
  obtain ⟨r,q⟩ := u.2.1 x t
  have v := change_rel (embed p) q
  rw [map_sub,change_smul] at v
  have w := (relations ℚ_[p] A m).sub_mem h v
  rw [sub_sub_cancel] at w
  have f : embed p r = 0 := by
    by_contra b
    have e := (relations ℚ_[p] A m).smul_mem (embed p r)⁻¹ w
    rw [inv_smul_smul₀ b] at e
    exact u.2.2.1 e
  have g : r = 0 := PadicInt.coe_eq_zero.mp f
  simpa [g] using q

lemma cycle_of_embed (x : Chains ℤ_[p] X m) (h : RelativeCycle A (change (embed p) x)) :
    RelativeCycle A x := by
  cases m with
  | zero => trivial
  | succ n =>
    rw [←mem_cycles,cycles,Submodule.mem_comap,←change_linear] at h
    rw [←mem_cycles,cycles,Submodule.mem_comap]
    generalize Finsupp.linearCombination ℤ_[p] (boundary (n:=n) ℤ_[p]) x = y at *
    nth_rw 1 [←Finsupp.sum_single y]
    apply Submodule.sum_mem
    intro i hi
    have u (a : Chains ℚ_[p] X n) (e : a ∈ subchains ℚ_[p] A n) (t : i ∉ A.obj _) :
        a i = 0 := by
      induction e using Submodule.span_induction with
      | mem z g =>
        obtain ⟨j,hj,rfl⟩ := g
        exact Finsupp.single_eq_of_ne (show i ≠ j by rintro rfl;contradiction)
      | zero => rfl
      | add a b _ _ ha hb => simp [ha,hb]
      | smul a b _ h => simp [h]
    have v : i ∈ A.obj _ := by
      by_contra e
      exact Finsupp.mem_support_iff.mp hi (PadicInt.coe_eq_zero.mp (u _ h e))
    have s : Finsupp.single i (1:ℤ_[p]) ∈ subchains ℤ_[p] A n :=
      Submodule.subset_span ⟨i,v,rfl⟩
    simpa using Submodule.smul_mem (subchains ℤ_[p] A n) (y i) s

lemma Oriented.reduce (u : Oriented A z) (x : Chains ℤ_[p] X m)
    (k h : ℕ) (e : change (embed p) x - (p:ℚ_[p])^h • change (embed p) z ∈ relations ℚ_[p] A m) :
    change (PadicInt.toZModPow k) x - (p:Mod p k)^h • change (PadicInt.toZModPow k) z ∈
      relations (Mod p k) A m := by
  have q : change (embed p) (x - (p:ℤ_[p])^h • z) ∈ relations ℚ_[p] A m := by
    simpa using e
  have t := u.inject _ (cycle_of_embed _ ((mem_cycles A _).mp (relations_le _ _ _ q))) q
  simpa using change_rel (PadicInt.toZModPow k) t

end Profile

end CapVolume
