module

public import Proofs.Projective

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Affine Classical

variable {p : ℕ} [hp : Fact p.Prime]

abbrev Big (p : ℕ) [Fact p.Prime] := Target p × Congruence.P p

lemma dense_test {D A : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [Group A] (U : ℕ → Subgroup D) (hc : Chain U) (f : A →* D)
    (h : ∀ i g, ∃ a : A, g⁻¹ * f a ∈ U i) : DenseRange f := by
  intro g
  apply mem_closure_iff.mpr
  intro V hv hg
  let W := (fun x => g*x) ⁻¹' V
  have hw : IsOpen W := hv.preimage (by fun_prop)
  have he : (1:D) ∈ W := by change g*1 ∈ V; rwa [mul_one]
  let C (i : ℕ) := (U i : Set D)ᶜ
  have hop (i : ℕ) : IsOpen (C i) := ((U i).isClosed_of_isOpen (hc.1 i)).isOpen_compl
  have hcov : Wᶜ ⊆ ⋃ i, C i := by
    intro x h'
    by_contra hn
    have H : x ∈ ⨅ i, U i :=
      Subgroup.mem_iInf.mpr fun i => by
        by_contra e
        exact hn (Set.mem_iUnion.mpr ⟨i,e⟩)
    rw [hc.2.2.2,Subgroup.mem_bot] at H
    exact h' (H.symm ▸ he)
  have hd : Directed (· ⊆ ·) C := by
    intro i j
    exact ⟨max i j,Set.compl_subset_compl.mpr (hc.2.2.1 (le_max_left _ _)),
      Set.compl_subset_compl.mpr (hc.2.2.1 (le_max_right _ _))⟩
  obtain ⟨i,e⟩ := hw.isClosed_compl.isCompact.elim_directed_cover C hop hcov hd
  obtain ⟨a,ha⟩ := h i g
  have : g*(g⁻¹*f a) ∈ V := Set.compl_subset_compl.mp e ha
  rw [mul_inv_cancel_left] at this
  exact ⟨_,this,a,rfl⟩

variable (θ : Source (clean p) →* Congruence.P p) (hθ : Good θ)
    (r : ℕ) (b w u v : ℤ_[p])

def firstMap := toFirst (clean p) (Covers.marking r b w u v)
def faith := (firstMap r b w u v).prod θ

lemma first_onto (n : ℕ) :
    Function.Surjective ((Target.red n).comp (firstMap r b w u v)) := by
  rw [firstMap,mapped]
  exact onto_first _ _ (prime_mark _ _ _ _ _ _)

include hθ

lemma faith_mono : Function.Injective (faith θ r b w u v) :=
  fun _ _ h => hθ.1 (congrArg Prod.snd h)

lemma levels_onto (n : ℕ) :
    Function.Surjective ((reduction p n).comp (faith θ r b w u v)) := by
  rintro ⟨g,t⟩
  obtain ⟨x,hx⟩ := first_onto r b w u v n g
  obtain ⟨i⟩ := has_row p
  obtain ⟨a,ha⟩ := hθ.2 n i ((Congruence.red p n (θ x))⁻¹*t)
  let y := leaf (word (clean p)) i a
  refine ⟨x*y,Prod.ext ?_ ?_⟩
  · change Target.red n (firstMap r b w u v (x*y)) = _
    rw [map_mul,firstMap,toFirst_leaf,mul_one]; exact hx
  · change Congruence.red p n (θ (x*y)) = t
    change Congruence.red p n (θ y) = _ at ha
    rw [map_mul,map_mul,ha,mul_inv_cancel_left]

lemma dense_faith : DenseRange (faith θ r b w u v) := by
  apply dense_test _ (fil_chain p)
  intro n g
  obtain ⟨x,hx⟩ := levels_onto θ hθ r b w u v n (reduction p n g)
  refine ⟨x,?_⟩
  rw [filtration,MonoidHom.mem_ker,map_mul,map_inv,← MonoidHom.comp_apply,hx,inv_mul_cancel]

end PadicBetti.Power
