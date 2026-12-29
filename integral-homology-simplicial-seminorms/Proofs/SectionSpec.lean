module

public import Proofs.Joining

@[expose] public section

namespace ZeroSeminorm.Diagonal

open Amalgam
open scoped Classical
noncomputable section

def edge {B : Type} [Group B] (i : I) : B →* Q B where
  toFun x j _ := if j=i then x else 1
  map_one' := by funext j b; simp
  map_mul' x y := by funext j b; by_cases h : j=i <;> simp [h]

variable {E K : Type} [Group E] [Group K] {n : ℕ}

def supBound {X : Type} {m : ℕ} (f : C X m) (D : ℝ) :=
  0 ≤ D ∧ ∀ t, |f t| ≤ D

def cocycle (f : C E n) := alt f ∧ invariant f ∧ d f = 0

/-- Linear extension on alternating homogeneous cocycles, together with a
lift of primitives. The inequality for the extension is equivalent to an
equality because the restriction identity holds pointwise. -/
structure SectionLaws (j : E →* K) (T : C E (n+3) → C K (n+3))
    (S : C E (n+2) → C K (n+2)) : Prop where
  inj : Function.Injective j
  maps : ∀ f, cocycle f → cocycle (T f)
  restrict : ∀ f, cocycle f → ∀ t, T f (j ∘ t) = f t
  contract : ∀ f, cocycle f → ∀ D, supBound f D → supBound (T f) D
  marks : ∀ f, cocycle f → ∀ M, marked M f → marked (M.map j) (T f)
  linear : ∀ f g, cocycle f → cocycle g → ∀ r : ℝ, T (r • f + g) = r • T f + T g
  lift : ∀ b, alt b → invariant b → alt (S b) ∧ invariant (S b) ∧ d (S b) = T (d b)
  bounded : ∀ b, alt b → invariant b → ∀ D R, supBound b D → supBound (d b) R →
    ∃ C, supBound (S b) C

structure Prepared (e : Q (Double E) →* K)
    (T : C E (n+3) → C K (n+3)) (S : C E (n+2) → C K (n+2)) : Prop where
  inj : Function.Injective e
  laws : SectionLaws (e.comp (embedding E)) T S
  vanish : ∀ f, cocycle f → ∀ i, marked (e.comp (edge i)).range (T f)
  primitive : ∀ b, alt b → invariant b → ∀ i, vanishes (e.comp (edge i)).range (S b)

theorem edge_inj {B : Type} [Group B] (i : I) : Function.Injective (edge (B:=B) i) := by
  intro x y he
  have h := congrFun (congrFun he i) true
  simpa [edge] using h

theorem on_edge_same {B : Type} [Group B] {i : I} {x y : Q B}
    (hx : x ∈ (edge i).range) (hy : y ∈ (edge i).range) : same i x y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨by simp [phase,edge],fun j h => by simp [edge,h]⟩

theorem tree_closed {f : C E (n+3)} (hf : cocycle f) : d (treeSum f) = 0 := by
  rw [d_tree (by omega) hf.1,hf.2.2]
  funext t
  exact finsum_eq_zero_of_forall_eq_zero (fun _ => mul_zero _)

theorem prepared_center (E : Type) [Group E] (hn : 1 ≤ n) :
    Prepared (n:=n) (MonoidHom.id (Q (Double E))) extend primitive := by
  constructor
  · exact Function.injective_id
  · constructor
    · exact emb_injective
    · exact fun f hf => ⟨alt_corrected (alt_tree hf.1),inv_corrected (inv_tree hf.2.1),
        closed_corrected (tree_closed hf)⟩
    · exact fun f hf => restrict_extension hn hf.1 hf.2.1
    · exact fun f hf D h => ⟨h.1,norm_correction hn (alt_tree hf.1).core (inv_tree hf.2.1)
        (tree_closed hf) h.1 (tree_bound (by omega) hf.1 h.1 h.2)⟩
    · exact fun f hf M hm => marked_extension hn hf.1 hf.2.1 hm
    · exact fun f g hf hg => extension_linear hf.1 hg.1
    · exact fun b ha hi => ⟨primitive_alt ha,primitive_inv hi,primitive_diff hn ha⟩
    · exact fun b ha _ D R hD hR => ⟨_,add_nonneg hD.1 (div_nonneg hR.1 (by norm_num)),
        primitive_bound hn ha hD.1 hR.1 hD.2 hR.2⟩
  · intro f hf i t a ht
    apply peripheral (i:=i) hn (alt_tree hf.1).core (inv_tree hf.2.1) (tree_closed hf) a
    exact fun j k => on_edge_same (ht _ (a.succAbove_ne j)) (ht _ (a.succAbove_ne k))
  · intro b ha hi i t ht
    exact primitive_vanish hn ha hi (i:=i) (fun j k => on_edge_same (ht j) (ht k))

end
end ZeroSeminorm.Diagonal
