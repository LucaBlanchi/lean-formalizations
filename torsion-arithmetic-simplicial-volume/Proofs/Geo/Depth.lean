module

public import Proofs.Geo.Floor

/-! Changing from integral orientation and counting the visible summands modulo p. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Degree

open Profile

variable {z : Chains ℤ X (m+1)} {B r : ℕ → ℕ} {t : ∀ i, Fin (r i) → ℕ}

def Precision (p : ℕ) (z : Chains ℤ X m) :=
  ∀ k : ℕ, 0 < k → Detects ⊥ (castTo (Mod p k) z)

lemma cast_trans {S : Type*} [CommRing S] (φ : R →+* S) (y : Chains ℤ X m) :
    change φ (castTo R y) = castTo S y := by ext;simp [castTo]

lemma orientation (g : Generator z) (v : Precision p z) :
    Oriented ⊥ (castTo ℤ_[p] z) := by
  refine ⟨change_cycle _ g.1,flat g,?_,?_⟩
  · rw [cast_trans]
    obtain ⟨w⟩ := generator_test g
    intro e
    have r := w.vanishes _ e
    rw [w.integral,w.unit,Int.cast_one] at r
    exact one_ne_zero r
  intro k hk
  rw [cast_trans]
  exact v k hk

lemma depth_support (g : Generator z) (v : Precision p z)
    (u : Reading p X (m+1) B r t) (ε : ℕ) :
    freeCount B (m+1) ε + deepCount (exponents r t (m+1) ε) 0 ≤ supportVolume (ZMod p) z := by
  obtain ⟨c,h,e⟩ := minimum (R:=Mod p 1) g.1
  have d : supportVolume (Mod p 1) z = supportVolume (ZMod p) z :=
    congrArg (fun n => supportVolume (ZMod n) z) (pow_one p)
  rw [←d,←e]
  have kill (i : c.support) : c i * (p:Mod p 1)^1 = 0 := by
    have q : (p:Profile.Mod p 1) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)
    exact (congrArg (c i * ·) ((pow_one _).trans q)).trans (mul_zero _)
  have a : ∑ i, min 1 (exponents r t (m+1) ε i - 0) = deepCount (exponents r t (m+1) ε) 0 := by
    rw [deepCount,show (univ.filter (fun j => 0 < exponents r t (m+1) ε j)).card =
      ∑ _ ∈ univ.filter (fun j => 0 < exponents r t (m+1) ε j), (1:ℕ) by simp,sum_filter]
    exact sum_congr rfl fun i _ => by split <;> omega
  rw [←a,←one_mul (freeCount _ _ _),count_split]
  have r := count_scaled (S:=degrees (m+1) ε) (N:=fun i => visibleCount 1 0 (B i) (t i) (t (i+1)))
    (castTo (Mod p 1) z) c h.1 (v 1 one_pos) (h:=0) (by rw [pow_zero,one_smul];exact h.2)
    (fun _ => (degree_mem _).1) (fun _ _ => (degree_mem _).2.trans (degree_mem _).2.symm)
    (fun i => ?_) (fun _ => 1) kill
  · simpa using r
  have g := (degree_mem i).1
  exact separated_digits (u _ (by omega)) (u _ (by omega)) _ _

end Degree

end CapVolume
