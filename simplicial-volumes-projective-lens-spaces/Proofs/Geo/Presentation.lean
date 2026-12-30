module

public import Proofs.Geo.Residue

/-! Finite families of labelled simplices with local coefficients. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

variable {s : Finset ι} {v : ι → A} {w : ι → Word (ZMod r)}

def dataValue (s : Finset ι) (v : ι → A) (w : ι → Word (ZMod r)) (f : Word (ZMod r) → A) :=
  ∑ i ∈ s, v i * f (w i)

structure Presented (s : Finset ι) (v : ι → A) (w : ι → Word (ZMod r)) (k : ℕ) : Prop where
  degree : ∀ i ∈ s, (w i).length = 2*k+1
  closed : ∀ f, dataValue s v w (signed f) = 0
  detects : IsUnit (dataValue s v w (tests (fun _ : Fin k => false)))

def render (k : ℕ) (s : Finset ι) (v : ι → A) (w : ι → Word (ZMod r)) :
    Sc A (Odd r k) (2*k+2) :=
  ∑ i ∈ s, v i • put (allowed_odd k r) le_rfl (w i)

lemma Presented.value (h : Presented s v w k) (f : Word (ZMod r) → A) :
    pair (allowed_odd k r) _ f (render k s v w) = dataValue s v w f := by
  rw [render,map_sum,dataValue]
  apply sum_congr rfl
  intro i hi
  simp [map_smul,put,h.degree _ hi,read_realize]

lemma Presented.cycle (h : Presented s v w k) : Cycle (render k s v w) := by
  change bd _ = 0
  ext x
  let g : Sc A (Odd r k) (2*k+1) →ₗ[A] A := Finsupp.lapply x
  change g (bd (render _ _ _ _)) = 0
  rw [render,map_sum,map_sum]
  refine Eq.trans ?_ (h.closed (g ∘ put (allowed_odd k r) (by omega : 2*k+1 ≤ 2*k+2)))
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul,map_smul,smul_eq_mul,put_face _ _ _ _ (h.degree _ hi)]

lemma Presented.basis (h : Presented s v w k) (l : Local A p) (d : p ∣ r) :
    Basis Set.univ (render k s v w) :=
  l.basis d (fun _ => false) h.cycle (by rw [h.value];exact h.detects)

lemma Presented.every (h : Presented s v w k) (l : Local A p) (d : p ∣ r) (e : Fin k → Bool) :
    IsUnit (dataValue s v w (tests e)) := by
  rw [←h.value];exact l.unit d (h.basis l d) e

lemma Presented.of_basis (l : Local A p) (d : p ∣ r)
    {c : Sc A (Odd r k) (2*k+2)} (g : Basis Set.univ c) :
    Presented c.support c read k := by
  refine ⟨fun _ _ => read_length _,?_,?_⟩
  · intro f
    rw [dataValue,←pair_sum,←pair_bd,show bd c = 0 from g.2.1,map_zero]
  rw [dataValue,←pair_sum]
  exact l.unit d g _

lemma render_card (s : Finset ι) (v : ι → A) (w : ι → Word (ZMod r)) (k : ℕ) :
    (render k s v w).support.card ≤ s.card := by
  let f (i : ι) := v i • put (A:=A) (allowed_odd k r) le_rfl (w i)
  have e : (render k s v w).support ⊆ s.biUnion fun i => (f i).support := by
    intro x hx
    by_contra q
    apply Finsupp.mem_support_iff.mp hx
    rw [render,Finsupp.finsetSum_apply]
    exact sum_eq_zero fun i hi =>
      Finsupp.notMem_support_iff.mp fun y => q (mem_biUnion.mpr ⟨i,hi,y⟩)
  apply (card_le_card e).trans
  apply card_biUnion_le.trans
  conv_rhs => rw [show s.card = ∑ _i ∈ s, (1:ℕ) by simp]
  apply sum_le_sum
  intro i _
  unfold f put
  split
  · exact (card_le_card Finsupp.support_smul).trans (by
      apply (card_le_card Finsupp.support_single_subset).trans
      simp)
  simp

lemma render_size {D : Type} [NormedCommRing D]
    (s : Finset ι) (v : ι → D) (w : ι → Word (ZMod r)) (k : ℕ) :
    size (render k s v w) ≤ ∑ i ∈ s, ‖v i‖ := by
  apply (size_le_sum _ _).trans
  apply sum_le_sum
  intro i _
  unfold put
  split
  · exact (size_smul_cell _ _).le
  simp [size]

end CyclicBar.Geo
