module

public import Proofs.Single.LocalGroup

public import Proofs.Bridge

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
namespace Local
open Matrix Power Power.Congruence
variable {p s : ℕ} [hp : Fact p.Prime]

lemma sub_le (p : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : sub p s ≤ closed p := by
  apply closure_minimal _ (base p).range.isClosed_topologicalClosure
  rintro _ ⟨x,rfl⟩
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact (closed p).one_mem
  | of b =>
    rw [rises,free,FreeGroup.lift_apply_of]
    change unitri b ((p:ℤ_[p])^s) ∈ closed p
    simpa only [← pow_add,Nat.sub_add_cancel hs] using unipotents b ((p:ℤ_[p])^(s-2))
  | inv_of b hb => rw [map_inv]; exact (closed p).inv_mem hb
  | mul x y hx hy => rw [map_mul]; exact (closed p).mul_mem hx hy

lemma match_at (n : ℕ) (g : M p s) : ∃ w, proj p n (rises p s w) = proj p n g.val := by
  have hx : g.val ∈ closure (Set.range (rises p s)) := g.property
  obtain ⟨_,he,z,rfl⟩ := mem_closure_iff.mp hx _ (locally p n g.val) rfl
  exact ⟨z,he⟩

lemma specialize (p s : ℕ) [Fact p.Prime] :
    ∃ π : M p s →* Layer p s, Function.Surjective (π.comp (dense p s)) ∧
      IsClosed (π.ker : Set (M p s)) ∧ ∀ g, proj p (3*s) g.val = 1 → π g = 1 := by
  let t := ((proj p (3*s)).comp (sub p s).subtype).rangeRestrict
  have ht : Function.Surjective (t.comp (dense p s)) := by
    intro x
    obtain ⟨g,rfl⟩ := ((proj p (3*s)).comp (sub p s).subtype).rangeRestrict_surjective x
    obtain ⟨a,ha⟩ := match_at (3*s) g
    exact ⟨a,Subtype.ext ha⟩
  have hk : (t.comp (dense p s)).ker ≤ (pi0 p s).ker :=
    fun _ h => kernel (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
  obtain ⟨v,hv,_⟩ := Covers.quotient_map _ _ ht (full_pi0 p s) hk
  let π := v.comp t
  have hl (g : M p s) (h : proj p (3*s) g.val = 1) : π g = 1 := by
    rw [show π g = v (t g) from rfl,show t g = 1 from Subtype.ext h,map_one]
  refine ⟨π,hv.comp ht,Subgroup.isClosed_of_isOpen _ ?_,hl⟩
  apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
  have he := (locally p (3*s) 1).preimage
    (continuous_subtype_val (p:=fun x => x ∈ sub p s))
  exact Filter.mem_of_superset (he.mem_nhds rfl) (fun g hg => hl g (Eq.trans hg (map_one _)))

end Local
end PadicBetti.Single
