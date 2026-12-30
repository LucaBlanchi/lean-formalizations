module

public import Proofs.Discriminate
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

@[expose] public noncomputable section

namespace PadicBetti.Power

open Filter

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [T2Space P] [CompactSpace P]

/-- Every neighbourhood in the closure of a positive orbit contains arbitrarily
late powers. One can thus avoid countably many closed sets, each missed by a tail. -/
lemma avoids {J : Type} [Countable J] (w : P) (U : J → Set P)
    (ho : ∀ i, IsOpen (U i)) (hh : ∀ i, ∀ᶠ n : ℕ in atTop, w^n ∈ U i) :
    ∃ c ∈ closure (Set.range (fun n : ℕ => w^n)), ∀ i, c ∈ U i := by
  let C := closure (Set.range (fun n : ℕ => w^n))
  have : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have : Nonempty C := ⟨⟨w^0,subset_closure ⟨0,rfl⟩⟩⟩
  let V (i : J) : Set C := Subtype.val ⁻¹' U i
  have hd (i : J) : Dense (V i) := by
    refine dense_iff_inter_open.mpr ?_
    rintro D hopen ⟨x,hx⟩
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hopen
    have hc : MapClusterPt x.val atTop (fun n : ℕ => w^n) :=
      ((mapClusterPt_atTop_pow_tfae x.val w).out 1 3).mpr x.property
    obtain ⟨n,hn,hu⟩ := ((mapClusterPt_iff_frequently.mp hc W (hw.mem_nhds hx)).and_eventually
      (hh i)).exists
    exact ⟨⟨w^n,subset_closure ⟨n,rfl⟩⟩,hn,hu⟩
  obtain ⟨c,hc⟩ := (dense_iInter_of_isOpen (fun i => (ho i).preimage continuous_subtype_val)
    hd).nonempty
  exact ⟨c.val,c.property,fun i => (Set.mem_iInter.mp hc) i⟩

namespace Star

variable {I A B G : Type} [Group B] [Group G] (S : Star I A B G)
  (d : ℕ → G →* FreeGroup A)
  (dh : ∀ n a, d n (S.hub a) = a)
  (dl : ∀ n i b, d n (S.leaf i b) = S.P.W i ^ n * (S.branch i b * (S.P.W i ^ n)⁻¹))
  (hg : S.generated)
  (χ : FreeGroup A →* P)

def orbit : I → P := fun i => χ (S.P.W i)

include hg dh dl in
omit [T2Space P] [CompactSpace P] in
lemma extension (g : G) : ∃ f : (I → P) → P, Continuous f ∧
    ∀ n : ℕ, f (S.orbit χ ^ n) = χ (d n g) := by
  have hm : g ∈ Subgroup.closure (Set.range S.hub ∪ ⋃ i, Set.range (S.leaf i)) := by
    rw [show Subgroup.closure _ = ⊤ from hg]; trivial
  induction hm using Subgroup.closure_induction with
  | one => exact ⟨fun _ => 1,continuous_const,by simp⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨f,hf,ef⟩ := ha
    obtain ⟨b,hb,eb⟩ := hb
    exact ⟨fun z => f z*b z,hf.mul hb,by simp [ef,eb]⟩
  | inv _ _ ha =>
    obtain ⟨f,hf,ef⟩ := ha
    exact ⟨fun z => (f z)⁻¹,hf.inv,by simp [ef]⟩
  | mem _ h =>
    rcases h with ⟨a,rfl⟩|h
    · exact ⟨fun _ => χ a,continuous_const,by simp [dh]⟩
    obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨fun z => z i * (χ (S.branch i b) * (z i)⁻¹),by fun_prop,by simp [dl,orbit]⟩

include hg dh dl in
theorem faithful_orbit [Countable G] (hc : Function.Injective χ) :
    ∃ θ : G →* P, Function.Injective θ ∧ (∀ a, θ (S.hub a) = χ a) ∧
      ∃ c ∈ closure (Set.range (fun n : ℕ => S.orbit χ ^ n)), ∀ i b, θ (S.leaf i b) = c i * (χ (S.branch i b) * (c i)⁻¹) := by
  classical
  choose F cf ef using S.extension d dh dl hg χ
  let U := fun g : {g : G // g ≠ 1} => {z | F g.val z ≠ 1}
  have hu (g : {g : G // g ≠ 1}) : ∀ᶠ n : ℕ in atTop, S.orbit χ ^ n ∈ U g := by
    filter_upwards [S.survives d dh dl hg g.property] with n hn
    intro he
    change F g.val (S.orbit χ ^ n) = 1 at he
    rw [ef] at he
    exact hn (hc (by rw [he,map_one]))
  obtain ⟨c,hc,hn⟩ := avoids (S.orbit χ) U (fun g => isOpen_ne_fun (cf _) continuous_const) hu
  have ex (g : G) (f : (I → P) → P) (hf : Continuous f)
      (e : ∀ n : ℕ, f (S.orbit χ ^ n) = χ (d n g)) : F g c = f c := by
    apply closure_minimal _ (isClosed_eq (cf g) hf) hc
    rintro _ ⟨n,rfl⟩
    exact (ef g n).trans (e n).symm
  let θ : G →* P :=
    { toFun := fun g => F g c
      map_one' := ex 1 (fun _ => 1) continuous_const (by simp)
      map_mul' := fun x y => ex _ (fun z => F x z * F y z) ((cf x).mul (cf y)) (by simp [ef]) }
  refine ⟨θ,?_,fun a => ex _ (fun _ => χ a) continuous_const (by simp [dh]),c,hc,?_⟩
  · intro x y he
    by_contra h
    have ht : θ (x*y⁻¹) ≠ 1 := hn ⟨_,mt mul_inv_eq_one.mp h⟩
    exact ht (by rw [map_mul,map_inv,he,mul_inv_cancel])
  · intro i b
    exact ex _ (fun z => z i * (χ (S.branch i b) * (z i)⁻¹)) (by fun_prop)
      (by simp [dl,orbit])

include hg dh dl in
theorem faithful [Countable G] (hc : Function.Injective χ) :
    ∃ θ : G →* P, Function.Injective θ ∧ (∀ a, θ (S.hub a) = χ a) ∧
      ∃ c : I → P, ∀ i b, θ (S.leaf i b) = c i * (χ (S.branch i b) * (c i)⁻¹) := by
  obtain ⟨θ,hθ,he,c,_,hl⟩ := S.faithful_orbit d dh dl hg χ hc
  exact ⟨θ,hθ,he,c,hl⟩

end Star
end PadicBetti.Power
