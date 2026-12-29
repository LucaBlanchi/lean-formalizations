module

public import Proofs.Indices
public import Proofs.Normal
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EhrhartCaps
open Set Filter
open scoped Topology
variable {ι J : Type} {j q : ℕ} {C : Cut ι}

theorem dim_map (f : (J → ℝ) →ᵃ[ℝ] (ι → ℝ)) (hf : Function.Injective f)
    (T : Set (J → ℝ)) : dim (f '' T) = dim T := by
  unfold dim
  rw [← AffineSubspace.map_span,AffineSubspace.map_direction]
  exact (Submodule.equivMapOfInjective f.linear (f.linear_injective_iff.mpr hf) _).finrank_eq.symm

def Cut.Tip (j q : ℕ) (C : Cut ι) : Prop :=
  ∃ (T : Set (ι → ℝ)) (h : ℝ), h < 0 ∧ T.Nonempty ∧ dim T = j ∧ Polytope T q ∧
    (∀ n, Meets T n → q ∣ n) ∧ C.cap = convexHull ℝ (T ∪ C.base) ∧
    (∀ x ∈ C.cap, h ≤ C.height x) ∧ (∀ x ∈ C.cap, x ∈ T ↔ C.height x = h)

theorem Cut.Tip.place {C : Cut J} (h : Cut.Tip j q C)
    {e : (ι → ℝ) ≃ₗ[ℝ] (J → ℝ)} {p : ι → ℝ} (he : Unimod e) (hp : Grid p) :
    Cut.Tip j q (C.place e p) := by
  obtain ⟨T,a,ha,ht,hd,hq,hg,hc,hl,hm⟩ := h
  let f : (J → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
    (e.symm.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ p)).toAffineMap
  have hf (x : J → ℝ) : f x = p + e.symm x := rfl
  have hi : Function.Injective f := fun _ _ h => e.symm.injective (add_left_cancel h)
  refine ⟨f '' T,a,ha,ht.image _,(dim_map f hi T).trans hd,place_poly _ _ he hp hq,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨x,hx,hx'⟩ := hn
    rw [← AffineSubspace.map_span] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [hf,smul_add] at hx'
    have h := hx'.sub (hp.mul n)
    rw [add_sub_cancel_left,←map_smul] at h
    exact hg n ⟨y,hy,(he.symm _).mp h⟩
  · rw [cap_place,base_place,hc]
    change f '' _ = convexHull ℝ (_ ∪ f '' _)
    rw [←image_union]
    apply hull_image
    intro x y u v he
    simp only [hf,map_add,map_smul,smul_add]
    rw [add_add_add_comm,←add_smul,he,one_smul]
  · intro x hx
    exact hl (e (x-p)) hx
  · intro x hx
    rw [cap_place] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change f y ∈ f '' T ↔ C.height (e (p+e.symm y-p)) = a
    rw [hi.mem_set_image,add_sub_cancel_left,LinearEquiv.apply_symm_apply,hm y hy]

end EhrhartCaps
