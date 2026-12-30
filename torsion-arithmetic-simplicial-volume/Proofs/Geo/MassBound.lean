module

public import Proofs.Geo.Pairing

/-! Cup-matrix bounds in finitely many degrees of a fixed parity. -/
@[expose] public noncomputable section
namespace CapVolume
open Finset Matrix
open scoped Simplicial Classical

universe u v
variable {X : SSet.{u}} {A : X.Subcomplex} {m n d e q k p : ℕ} [Fact p.Prime]
  {R : Type v} [CommRing R] {I : Type*} {J : Type*} {L : Type*} [Fintype I] [Fintype J] [Fintype L]

namespace Spectrum

def cupMatrix (α : homology ℚ_[p] A m) (a : I → Test p X d)
    (b : J → RelTest p A (m-d)) : Matrix I J ℚ_[p] :=
  Matrix.of fun i j => pairing (representative A α) (a i) (b j)

def net (D : Matrix I J ℚ_[p]) := (exists_mass D).exists.choose

lemma net_spec (D : Matrix I J ℚ_[p]) : Mass D (net D) :=
  (exists_mass D).exists.choose_spec

variable {B : Type*} [Fintype B] {U V : B → Type*}
  [∀ b, Fintype (U b)] [∀ b, Fintype (V b)]

lemma block_mass (α : homology ℚ_[p] A m)
    (d : B → ℕ) (u : Function.Injective d) (v : ∀ i, d i ≤ m) (w : ∀ i j, d i % 2 = d j % 2)
    (a : ∀ i, U i → Test p X (d i)) (b : ∀ i, V i → RelTest p A (m-d i)) :
    ∑ i, net (cupMatrix α (a i) (b i)) ≤ classVolume A α := by
  refine le_csInf ⟨_,representative A α,(represents A α).1,(represents A α).2,rfl⟩ ?_
  rintro _ ⟨c,hc,g,rfl⟩
  let F (i : B) (j : U i) (x : c.support) := (a i j).val.val (front (d i) x.val)
  let G (i : B) (j : V i) (x : c.support) := (b i j).val.val.val (back (m-d i) x.val)
  rw [←trunc_mass]
  refine blocks (fun i => cupMatrix α (a i) (b i)) _ d (fun _ => net_spec _) F G
    (trunc A c) (fun _ _ _ => (a _ _).property _) (fun _ _ _ => (b _ _).val.property _) ?_ ?_
  · intro i
    ext x y
    exact (pair_all c (a i x) (b i y)).trans (pair_rep α c g (v i) _ _)
  intro i j h e
  ext x y
  exact (pair_all c (a i x) (b j y)).trans (pair_vanish c hc
    (lt_of_le_of_ne h (u.ne e)) (v j) (w i j) _ _)

end Spectrum

end CapVolume
