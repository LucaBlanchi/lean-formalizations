module
public import Proofs.Signs
public import Proofs.FiniteProduct
@[expose] public section
noncomputable section
namespace Cheeger.Four
open Finset Classical
open scoped commutatorElement
variable {G : Type} [Group G]
open FreeGroup (of lift lift_apply_of)

def rels : Set (FreeGroup Bool) := insert (basic (of true) (of false))
  (Set.range (rule (of true) (of false)))
abbrev E := PresentedGroup rels
def t : E := PresentedGroup.of true
def a : E := PresentedGroup.of false

theorem finite : rels.Finite := (Set.finite_range _).insert _
instance : Group.IsFinitelyPresented E := by
  have : Finite rels := finite.fintype.finite
  unfold E;infer_instance

theorem gen : Subgroup.closure ({t,a} : Set E) = ⊤ := by
  apply top_unique
  rw [← PresentedGroup.closure_range_of rels]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  cases i <;> simp [t,a]

theorem trivial (v : Bool × Bool × J) : rule t a v = 1 := by
  have q := PresentedGroup.one_of_mem (rels:=rels)
    (show rule (of true) (of false) v ∈ rels from .inr ⟨v,rfl⟩)
  rw [map_rule] at q
  exact q

theorem comm : Commute a (left t a 2) := by
  have q := PresentedGroup.one_of_mem (rels:=rels)
    (show basic (of true) (of false) ∈ rels from .inl rfl)
  rw [map_basic] at q
  exact commutatorElement_eq_one_iff_mul_comm.mp q

theorem represent {s b : G} (h : basic s b = 1 ∧ ∀ v, rule s b v = 1) :
    ∃ f : E →* G, f t = s ∧ f a = b := by
  have y : ∀ r ∈ rels, lift (letter s b) r = 1 := by
    rintro r (rfl|⟨v,rfl⟩)
    · rw [map_basic,lift_apply_of,lift_apply_of];exact h.1
    rw [map_rule,lift_apply_of,lift_apply_of];exact h.2 v
  exact ⟨PresentedGroup.toGroup y,PresentedGroup.toGroup.of y,PresentedGroup.toGroup.of y⟩

def K := (eval t a).range
theorem freeBasis : Function.Injective (eval t a) := by
  obtain ⟨f,u,v⟩ := represent model
  have r : f.comp (eval t a) = showLoops := by
    ext p : 1; simp [showLoops,eval,map_loop,u,v]
  intro x y e
  apply free
  rw [← r,MonoidHom.comp_apply,MonoidHom.comp_apply,e]

theorem all_moves (i j : Bool) (x : E) (hx : x ∈ K) :
    let g := dir (letter t a i) j
    g * x * g⁻¹ ∈ K := by
  let g := dir (letter t a i) j
  let f := (MulAut.conj g).toMonoidHom.comp (eval t a)
  have incl : ⊤ ≤ K.comap f := by
    rw [← FreeGroup.closure_range_of J]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨p,rfl⟩
    change g*eval t a (of p)*g⁻¹ ∈ K
    rw [eval,lift_apply_of]
    exact ⟨transport i j p,(mul_inv_eq_one.mp (trivial (i,j,p))).symm⟩
  obtain ⟨v,rfl⟩ := hx
  exact incl (Subgroup.mem_top v)

instance normal : K.Normal := by
  have n (i : Bool) : letter t a i ∈ Subgroup.normalizer (K : Set E) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨all_moves i true x,fun h => ?_⟩
    simpa [dir,mul_assoc] using all_moves i false _ h
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← gen]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ (rfl|h)
  · exact n true
  rw [Set.mem_singleton_iff] at h;rw [h];exact n false

theorem normalFinite : K.IsFinitelyNormallyGenerated := by
  refine ⟨Set.range (loop t a),Set.finite_range _,le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨p,rfl⟩
    exact ⟨of p,by rw [eval,lift_apply_of]⟩
  rw [K,MonoidHom.range_eq_map,← FreeGroup.closure_range_of J,MonoidHom.map_closure]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  rw [eval,lift_apply_of]
  exact Subgroup.subset_normalClosure ⟨p,rfl⟩

end Cheeger.Four
