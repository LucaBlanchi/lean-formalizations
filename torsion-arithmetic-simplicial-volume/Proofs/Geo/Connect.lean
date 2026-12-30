module

public import Proofs.Geo.Lift

/-! A cochain form of the universal coefficient sequence. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def cl (a : cocycles R X d) : Cohomology R X d := (coboundaries R X d).mkQ a

lemma cl_zero (a : cocycles R X d) : cl a = 0 ↔ a.val ∈ exacts R X d :=
  Submodule.Quotient.mk_eq_zero _

lemma cl_onto (a : Cohomology R X d) : ∃ f, cl f = a :=
  (coboundaries R X d).mkQ_surjective a

lemma δ_coc (a : cocycles R X d) : δ R a.val = 0 := funext a.property

lemma δ_class {a : X _⦋d⦌ → R} (e : δ R a = 0) : a ∈ cocycles R X d :=
  fun x => congrFun e x

lemma red_bockstein (a : X _⦋d⦌ → ℤ) (b : cocycles ℤ X (d+1))
    (e : red p k a ∈ exacts (Mod p k) X d) (t : δ ℤ a = (p:ℤ)^k • b.val) : cl b = 0 := by
  obtain ⟨f,w,u,q⟩ := exact_lift _ e
  rw [q,δ_add,δ_exact w,zero_add,δ_smul] at t
  exact (cl_zero b).mpr ⟨u,δ_cancel _ _ t⟩

lemma red_integral (a : cocycles ℤ X d) (e : red p k a.val ∈ exacts (Mod p k) X d) :
    ∃ b : Cohomology ℤ X d, cl a = (p:ℤ)^k • b := by
  obtain ⟨f,w,u,q⟩ := exact_lift _ e
  have t := δ_coc a
  rw [q,δ_add,δ_exact w,zero_add,δ_smul] at t
  let b : cocycles ℤ X d := ⟨u,δ_class (δ_cancel _ 0 (t.trans (smul_zero _).symm))⟩
  refine ⟨cl b,?_⟩
  unfold cl
  rw [←map_smul,←sub_eq_zero,←map_sub];change cl _ = 0;rw [cl_zero]
  change a.val - (p:ℤ)^k • u ∈ _
  rwa [q,add_sub_cancel_right]

omit [Fact p.Prime] in lemma torsion_primitives (y : Cohomology ℤ X (d+1)) (h : (p:ℤ)^k • y = 0) :
    ∃ (b : cocycles ℤ X (d+1)) (f : X _⦋d⦌ → ℤ),
      cl b = y ∧ δ ℤ f = (p:ℤ)^k • b.val := by
  obtain ⟨b,rfl⟩ := cl_onto y
  unfold cl at h
  rw [←map_smul] at h
  have t := (cl_zero _).mp h
  obtain ⟨f,t⟩ : ∃ f, δ ℤ f = _ := t
  exact ⟨b,f,rfl,t⟩

omit [Fact p.Prime] in lemma red_cycle (f : X _⦋d⦌ → ℤ) (b : cocycles ℤ X (d+1)) (t : δ ℤ f = (p:ℤ)^k • b.val) :
    red p k f ∈ cocycles (Mod p k) X d := by
  apply δ_class
  rw [←red_δ,t]
  funext x
  have z : ((p : Mod p k)^k) = 0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  simp [red,z]

end Profile

end CapVolume
