module

public import Proofs.Cross.Good

/-! Open cones cut out contractible portions of the sphere. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

structure OpenSector (D : Set Pt) : Prop where
  isOpen : IsOpen D
  away : 0 ∉ D
  smul : ∀ t : ℝ, 0 < t → ∀ x ∈ D, t • x ∈ D
  add : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D

def sliceD (N : ℕ) (D : Set Pt) := {x : Sphere N | x.val ∈ D}

variable {D E : Set Pt}

lemma OpenSector.inter (h : OpenSector D) (g : OpenSector E) : OpenSector (D ∩ E) :=
  ⟨h.isOpen.inter g.isOpen,fun u => h.away u.1,
    fun t e x a => ⟨h.smul t e x a.1,g.smul t e x a.2⟩,
    fun _ a _ b => ⟨h.add _ a.1 _ b.1,g.add _ a.2 _ b.2⟩⟩

lemma OpenSector.segment (h : OpenSector D) {x y : Pt} (a : x ∈ D) (b : y ∈ D) (t : I) :
    (1-t.val) • x + t.val • y ∈ D := by
  rcases t.property.1.eq_or_lt with e|e
  · rw [←e];simpa using a
  rcases t.property.2.eq_or_lt with u|u
  · rw [u];simpa using b
  exact h.add _ (h.smul _ (by linarith) _ a) _ (h.smul _ e _ b)

lemma OpenSector.contract (h : OpenSector D) {z : Sphere N} (t : z ∈ sliceD N D) :
    Nonempty (Contraction (sliceD N D)) := by
  let f (p : I × Sphere N) := (1-p.1.val) • p.2.val + p.1.val • z.val
  let S := (Set.univ : Set I) ×ˢ sliceD N D
  have v (p : I × Sphere N) (e : p ∈ S) : f p ∈ D := h.segment e.2 t _
  have g : Set.MapsTo f S {x | Fits N x ∧ x ≠ 0} := by
    intro p e
    exact ⟨(p.2.property.1.smul _).add (z.property.1.smul _),fun u => h.away (u ▸ v p e)⟩
  let F (p : I × Sphere N) := if e : p ∈ S then
      (⟨unit N (f p),unit_mem (g e).1 (g e).2⟩ : Sphere N) else z
  have eq (p : I × Sphere N) (e : p ∈ S) : (F p).val = unit N (f p) := by
    unfold F;rw [dite_eq_left e]
  refine ⟨z,t,F,?_,?_,?_,?_⟩
  · rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
    apply ((unit_cont N).comp (show Continuous f by unfold f;fun_prop).continuousOn g).congr
    exact eq
  · intro s x e
    change (F _).val ∈ D
    have q : (s,x) ∈ S := ⟨trivial,e⟩
    rw [eq _ q]
    exact h.smul _ (inv_pos.mpr (Real.sqrt_pos.mpr (square_pos (g q).1 (g q).2))) _ (v _ q)
  · intro x e
    apply Subtype.ext
    rw [eq _ ⟨trivial,e⟩]
    simp [f,unit_val]
  intro x e
  apply Subtype.ext
  rw [eq _ ⟨trivial,e⟩]
  simp [f,unit_val]

end CyclicBar.Geo
