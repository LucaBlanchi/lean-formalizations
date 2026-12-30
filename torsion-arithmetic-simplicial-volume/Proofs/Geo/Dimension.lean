module

public import Proofs.Geo.Quotients
public import Proofs.Geo.LiftClass
public import Mathlib.FieldTheory.Finiteness

/-! Exact finite-field dimensions from complete integral profiles. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

variable {B C r s : ℕ} {t : Fin r → ℕ} {z : Fin s → ℕ}

lemma residue_onto (g : Full p X d B t) (u : Full p X (d+1) C z) :
    ∃ f : ((Fin B → Fin p) × (Fin r → Fin p)) × (Fin s → Fin p) → Cohomology (Mod p 1) X d,
      Function.Surjective f := by
  obtain ⟨x,hx⟩ := g.quotient
  obtain ⟨y,hy,q⟩ := u.killed
  choose v hv using fun i => cl_onto (x i)
  choose b f hb e using fun j => torsion_primitives (y j)
    (show (p:ℤ)^1 • y j = 0 by simpa using q j)
  let c (i j) : cocycles (Mod p 1) X d :=
    ⟨_,red_cycle ((v i).val+f j) (b j) (by rw [δ_add,δ_coc,zero_add,e])⟩
  refine ⟨fun z => cl (c z.1 z.2),?_⟩
  intro a
  obtain ⟨a,rfl⟩ := cl_onto a
  obtain ⟨f',b',r,e',w⟩ := lift_residue a
  obtain ⟨j,l⟩ := hy _ (by simpa using w : (p:ℤ) • cl b' = 0)
  obtain ⟨a',v'⟩ := split_residue _ _ _ r e' _ _ (e j) (l.trans (hb j).symm)
  obtain ⟨i,z,w'⟩ := hx (cl a')
  exact ⟨(i,j),(v' (v i) z (by rw [hv,pow_one];exact w') _ rfl).symm⟩

lemma residue_card (g : Full p X d B t) (u : Full p X (d+1) C z) :
    Finite (Cohomology (Mod p 1) X d) ∧ Nat.card (Cohomology (Mod p 1) X d) = p^(B+r+s) := by
  obtain ⟨f,q⟩ := residue_onto g u
  let fh := Finite.of_surjective f q
  refine ⟨fh,le_antisymm ?_ ?_⟩
  · have h := Nat.card_le_card_of_surjective f q
    simpa [Nat.card_eq_fintype_card,pow_add,Fintype.card_fun] using h
  have v := separated_digits g.records u.records 0 1
  have e : visibleCount 1 0 B t z = B+r+s := by
    simp [visibleCount,fun i => min_eq_left (show 1 ≤ t i from g.1 i),
      fun i => min_eq_left (show 1 ≤ z i from u.1 i)]
  rw [e] at v
  obtain ⟨a,h⟩ := v
  have l : Function.Injective (fun i => cl (a i)) := by
    intro i j w
    have r : cl (a i - a j) = 0 := by change cl (a i) = cl (a j) at w;unfold cl at *;rw [map_sub,w,sub_self]
    apply h
    rw [pow_zero,one_smul]
    exact (cl_zero _).mp r
  simpa using Nat.card_le_card_of_injective _ l

lemma residue_dim (g : Full p X d B t) (u : Full p X (d+1) C z) :
    Module.finrank (ZMod p) (Cohomology (ZMod p) X d) = B+r+s := by
  have e := residue_card g u
  unfold Mod at e
  rw [pow_one] at e
  let := e.1
  let := Fintype.ofFinite (Cohomology (ZMod p) X d)
  let : Module.Finite (ZMod p) (Cohomology (ZMod p) X d) := Module.Finite.of_finite
  have f := e.2
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card] at f
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt f

end Profile

end CapVolume
