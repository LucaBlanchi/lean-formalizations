module

public import Proofs.Disc.Retract

/-! Support bounds for chain maps, and injectivity at the rim. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

lemma card_sum {s : Finset ι} (w : ι → Sc A X n) :
    (∑ i ∈ s, w i).support.card ≤ ∑ i ∈ s, (w i).support.card := by
  simpa only [counting_eq] using (counting A).total_sum s w

lemma card_add (c z : Sc A X n) : (c+z).support.card ≤ c.support.card + z.support.card := by
  simpa only [counting_eq] using (counting A).total_add c z

lemma card_cell (x : Sing X n) : (cell (A:=A) x).support.card ≤ 1 := by
  simpa [cell] using card_le_card (Finsupp.support_single_subset (a:=x) (b:=(1:A)))

lemma card_linear (f : Sc A X m →ₗ[A] Sc A Y n) (t : ℕ)
    (h : ∀ x, (f (cell x)).support.card ≤ t) (c : Sc A X m) :
    (f c).support.card ≤ c.support.card * t := by
  have e : c = ∑ x ∈ c.support, c x • cell x := by simp [cell];exact (Finsupp.sum_single c).symm
  calc
    _ = (∑ x ∈ c.support, f (c x • cell x)).support.card := by rw [←map_sum,←e]
    _ ≤ ∑ x ∈ c.support, (f (c x • cell x)).support.card := card_sum _
    _ ≤ ∑ _x ∈ c.support, t := by
      apply sum_le_sum
      intro x _
      rw [map_smul]
      exact (card_le_card Finsupp.support_smul).trans (h x)
    _ = _ := by simp

lemma card_push (f : C(X,Y)) (c : Sc A X n) :
    (push f c).support.card ≤ c.support.card := by
  simpa using card_linear (push f) 1 (fun x => by rw [push_cell];exact card_cell _) c

lemma card_bd (c : Sc A X (n+1)) : (bd c).support.card ≤ c.support.card * (n+1) := by
  apply card_linear
  intro x
  rw [bd_cell]
  apply (card_sum _).trans
  exact (sum_le_sum (fun _ _ => (card_le_card Finsupp.support_smul).trans (card_cell _))).trans_eq
    (by simp)

lemma push_left (A : Type) [CommRing A] (n : ℕ) {f : C(X,Y)} (h : Function.Injective f) :
    ∃ g : Sc A Y n →ₗ[A] Sc A X n, (∀ c, g (push f c) = c) ∧
      ∀ z, (g z).support.card ≤ z.support.card := by
  let v (y : Sing Y n) : Sc A X n :=
    if e : ∃ x, post f x = y then cell e.choose else 0
  let g := applyCell (A:=A) v
  have u : g.comp (push f) = LinearMap.id := by
    refine cell_ext fun x => ?_
    have e : ∃ z, post f z = post f x := ⟨x,rfl⟩
    rw [LinearMap.comp_apply,push_cell,LinearMap.id_apply]
    change applyCell (A:=A) v (cell _) = _
    rw [applyCell_cell]
    unfold v
    rw [dite_eq_left e]
    apply congrArg cell
    ext z
    exact h (ContinuousMap.congr_fun e.choose_spec z)
  refine ⟨g,fun c => LinearMap.congr_fun u c,fun z => ?_⟩
  have q (x) : (g (cell x)).support.card ≤ 1 := by
    change (applyCell (A:=A) v (cell x)).support.card ≤ 1
    rw [applyCell_cell]
    unfold v
    split
    · exact card_cell _
    simp
  simpa using card_linear g 1 q z

end CyclicBar.Geo
