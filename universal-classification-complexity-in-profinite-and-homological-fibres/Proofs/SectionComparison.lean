module

public import Proofs.SectionPrimitive

@[expose] public noncomputable section

namespace ProfiniteFibres.Bounded
open Classical
variable {G D : Type} [Group G] [Group D] {f g : C G}

def inducedMap (r : G →* D) (U : Subgroup G) (V : Subgroup D)
    (h : ∀ x ∈ U, r x ∈ V) : U →* V :=
  (r.comp U.subtype).codRestrict V (fun x => h _ x.property)

def SectionComparison (r : G →* G) :=
  ∀ (I : Type) (U : I → Subgroup G) (h : ∀ i x, x ∈ U i → r x ∈ U i)
    (f : C G) (b : ∀ i, C (U i)), Cochain ⊤ f → diff f = 0 →
    (∀ i, Cochain ⊤ (b i)) → (∀ i, diff (b i) = pull (U i).subtype f) →
    (∀ n, ∃ c, ∀ i, HasBound (b i) n c) →
    ∃ (g : C G) (a : ∀ i, C (U i)), Cochain ⊤ g ∧ (∀ i, Cochain ⊤ (a i)) ∧
      (∀ n, ∃ c, ∀ i, HasBound (a i) n c) ∧ diff g = f - pull r f ∧
      ∀ i, pull (U i).subtype g - diff (a i) =
        b i - pull (inducedMap r (U i) (U i) (h i)) (b i)

def Compatible (r : G →* G) :=
  SectionComparison r ∧ ∀ (U : Subgroup G) (h : ∀ x ∈ U, r x ∈ U),
    SectionComparison (inducedMap r U U h)

variable {r : G →* G} (hr : Projection r)

include hr in
lemma Projection.restrict {U : Subgroup G} (h : ∀ x ∈ U, r x ∈ U) :
    Projection (inducedMap r U U h) := by
  refine ⟨fun _ => Subtype.ext (hr.1 _),?_⟩
  intro x y hx hy
  exact Subtype.ext (hr.2 x y (congrArg Subtype.val hx) (congrArg Subtype.val hy))

lemma pull_induced (r : G →* G) (U : Subgroup G) (h : ∀ x ∈ U, r x ∈ U) (f : C G) :
    pull (inducedMap r U U h) (pull U.subtype f) = pull U.subtype (pull r f) := by
  rw [pull_comp,pull_comp]
  rfl

include hr in
lemma section_comparison : SectionComparison r := by
  intro I U h f b hf ef hb eb hu
  obtain ⟨g,hg,h0,eg,_⟩ := primitive hr hf ef
  let t (i) := inducedMap r (U i) (U i) (h i)
  let c (i) := pull (U i).subtype g - (b i - pull (t i) (b i))
  have hc (i) : Cochain ⊤ (c i) :=
    (hg.pull (U i).subtype).sub ((hb i).sub ((hb i).pull (t i)))
  have he (i) : diff (c i) = 0 := by
    unfold c t
    rw [diff_sub,diff_sub,← pull_diff,← pull_diff,eg,eb,pull_induced,pull_sub,sub_self]
  have hz (i) : pull (t i) (c i) = 0 := by
    unfold c t
    rw [pull_sub,pull_sub,twice (hr.restrict (h i)),sub_self,pull_induced,h0,pull_zero,sub_zero]
  choose a ha _ ea hh using fun i => primitive (hr.restrict (h i)) (hc i) (he i)
  refine ⟨g,a,hg,ha,?_,eg,?_⟩
  · intro n
    obtain ⟨d,hd⟩ := hu (n+1)
    obtain ⟨e,he⟩ := hg.1 (n+1)
    exact ⟨_,fun i => hh i n (e+(d+d))
      ((pull_bound (U i).subtype he).sub ((hd i).sub (pull_bound (t i) (hd i))))⟩
  intro i
  rw [ea,show pull (inducedMap r (U i) (U i) (h i)) (c i) = 0 from hz i,sub_zero]
  exact sub_sub_cancel _ _

include hr in
lemma compatible : Compatible r :=
  ⟨section_comparison hr,fun _ h => section_comparison (hr.restrict h)⟩

end ProfiniteFibres.Bounded
