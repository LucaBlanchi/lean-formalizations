module

public import Proofs.Geo.Connect

/-! Combining independent classes on the two sides of the coefficient sequence. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Profile

variable {h l : ℕ}

def Separated (p h k : ℕ) (X : SSet.{u}) (d : ℕ) (I : Type*) :=
  ∃ (f : I → cocycles (Mod p k) X d), ∀ i j,
    (p:Mod p k)^h • ((f i).val - (f j).val) ∈ exacts (Mod p k) X d → i = j

omit [Fintype I] [Fintype J] in
lemma combine_tests (x : I → Cohomology ℤ X d) (y : J → Cohomology ℤ X (d+1))
    (sx : ∀ i j w, (p:ℤ)^h • (x i - x j) = (p:ℤ)^k • w → i = j)
    (sy : Function.Injective (fun i => (p:ℤ)^h • y i)) (q : ∀ i, (p:ℤ)^k • y i = 0) :
    Separated p h k X d (I × J) := by
  choose a ha using fun i => cl_onto (x i)
  choose b f hb g using fun i => torsion_primitives (y i) (q i)
  let t (i : I) (j : J) := (a i).val + f j
  have dt (i j) : δ ℤ (t i j) = (p:ℤ)^k • (b j).val := by
    rw [show t i j = _ from rfl,δ_add,δ_coc,zero_add,g]
  refine ⟨fun z => ⟨_,red_cycle _ _ (dt z.1 z.2)⟩,?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ e
  have u : red p k ((p:ℤ)^h • (t i j - t i' j')) ∈ exacts (Mod p k) X d := by
    convert e using 1
    funext w
    simp [red]
  have z : j = j' := by
    have r := red_bockstein _ ((p:ℤ)^h • (b j - b j')) u (by
      rw [δ_smul,δ_sub,dt,dt,←smul_sub,smul_comm]
      rfl)
    unfold cl at r
    rw [map_smul,map_sub,smul_sub,sub_eq_zero] at r
    apply sy
    simp only [←hb]
    exact r
  subst j'
  have w : (t i j - t i' j) = (a i - a i').val := by simp [t]
  rw [w] at u
  obtain ⟨v,r⟩ := red_integral ((p:ℤ)^h • (a i - a i')) u
  unfold cl at r
  rw [map_smul,map_sub] at r
  have z : i = i' := sx i i' v (by rw [←ha,←ha];exact r)
  subst i';rfl

omit [Fintype I] [Fintype J] [Fact p.Prime] in
lemma Separated.reindex (s : Separated p h k X d I) (e : J ↪ I) : Separated p h k X d J := by
  obtain ⟨f,t⟩ := s
  exact ⟨fun j => f (e j),fun _ _ g => e.injective (t _ _ g)⟩

end Profile

end CapVolume
