module

public import Proofs.Homotopy
public import Proofs.Cochain

@[expose] public section

namespace ZeroSeminorm
namespace Bar

noncomputable section

open Chain
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n m : ℕ}

def proj (G : Type*) [Group G] (n : ℕ) : Raw.R G n →L[ℝ] C G n :=
  extend gen 1 (fun _ => (norm_basis _).le)

@[simp] theorem proj_basis (x : Fin (n+1) → G) : proj G n (basis x) = gen x := extend_basis _ _ _ _

theorem proj_push (a : G) (x : Raw.R G n) : proj G n (Raw.push (a * ·) n x) = proj G n x := by
  have he : (proj G n).comp (Raw.push (a * ·) n) = proj G n := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,Raw.push_basis,proj_basis]
    exact gen_inv _ _
  exact DFunLike.congr_fun he x

theorem bd_proj (x : Raw.R G (n+1)) :
    bd G n (proj G (n+1) x) = proj G n (Raw.bd G n x) := by
  have h : (bd G n).comp (proj G (n+1)) = (proj G n).comp (Raw.bd G n) := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,proj_basis,bd_gen,Raw.bd_basis,map_sum,map_smul]
  exact DFunLike.congr_fun h x

def descend (F : Raw.R G n →L[ℝ] Raw.R G m) : C G n →L[ℝ] C G m :=
  fromTuple (fun x => proj G m (F (basis x))) ‖(proj G m).comp F‖
    (fun x => (((proj G m).comp F).le_opNorm (basis x)).trans (by rw [norm_basis,mul_one]))

theorem descend_proj (F : Raw.R G n →L[ℝ] Raw.R G m)
    (h : ∀ a : G, ∀ x, F (Raw.push (a * ·) n x) = Raw.push (a * ·) m (F x))
    (x : Raw.R G n) : descend F (proj G n x) = proj G m (F x) := by
  have he : (descend F).comp (proj G n) = (proj G m).comp F := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,proj_basis,descend]
    apply fromTuple_gen
    intro a z
    have hh := h a (basis z)
    rw [Raw.push_basis] at hh
    change proj G m (F (basis ((a * ·) ∘ z))) = _
    rw [hh,proj_push]
  exact DFunLike.congr_fun he x

def induced (φ : H →* G) (n : ℕ) : C H n →L[ℝ] C G n :=
  fromTuple (fun x => gen (φ ∘ x)) 1 (fun _ => (norm_gen _).le)

theorem induced_gen (φ : H →* G) (x : Fin (n+1) → H) :
    induced φ n (gen x) = gen (φ ∘ x) := by
  unfold induced
  apply fromTuple_gen
  intro a y
  have he : φ ∘ (fun i => a * y i) = fun i => φ a * (φ ∘ y) i :=
    funext (fun i => map_mul _ _ _)
  rw [he,gen_inv]

theorem induced_bd (φ : H →* G) (x : C H (n+1)) :
    induced φ n (bd H n x) = bd G n (induced φ (n+1) x) := by
  have he : (induced φ n).comp (bd H n) = (bd G n).comp (induced φ (n+1)) := by
    apply gen_ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,induced_gen,bd_gen,map_sum,map_smul]
    rfl
  exact DFunLike.congr_fun he x

/-- This covers signed alternation. Only equivariance, the chain identity and
the action on vertices are needed. -/
structure Averager (G : Type*) [Group G] extends Raw.VertexMap G where
  equivariant : ∀ a : G, ∀ n x, act n (Raw.push (a * ·) n x) = Raw.push (a * ·) n (act n x)

namespace Averager

variable (A : Averager G)

def alt (n : ℕ) : C G n →L[ℝ] C G n := descend (A.act n)
def prism (n : ℕ) : C G n →L[ℝ] C G (n+1) := descend (A.homotopy n)

theorem alt_proj (x : Raw.R G n) : A.alt n (proj G n x) = proj G n (A.act n x) :=
  descend_proj _ (fun a => A.equivariant a n) x

theorem prism_proj (x : Raw.R G n) :
    A.prism n (proj G n x) = proj G (n+1) (A.homotopy n x) :=
  descend_proj _ (fun a => A.equiv _ (A.equivariant a) n) x

theorem identity (x : C G (n+1)) :
    bd G (n+1) (A.prism (n+1) x) = x - A.alt (n+1) x - A.prism n (bd G n x) := by
  have he : (bd G (n+1)).comp (A.prism (n+1)) =
      ContinuousLinearMap.id ℝ _ - A.alt (n+1) - (A.prism n).comp (bd G n) := by
    apply gen_ext
    intro y
    rw [← proj_basis]
    simp only [ContinuousLinearMap.comp_apply,prism_proj,bd_proj,Raw.VertexMap.identity,
      sub_apply,ContinuousLinearMap.id_apply,alt_proj]
    simp only [Raw.VertexMap.diff,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  exact DFunLike.congr_fun he x

theorem alt_bd (x : C G (n+1)) :
    A.alt n (bd G n x) = bd G n (A.alt (n+1) x) := by
  have he : (A.alt n).comp (bd G n) = (bd G n).comp (A.alt (n+1)) := by
    apply gen_ext
    intro y
    rw [← proj_basis]
    simp only [ContinuousLinearMap.comp_apply,alt_proj,bd_proj,A.comm]
  exact DFunLike.congr_fun he x

theorem bd_correction (x : C G (n+1)) :
    A.alt n (bd G n x) = bd G n x - bd G n (A.prism n (bd G n x)) := by
  have h := bd_bd (A.prism (n+1) x)
  rw [A.identity,map_sub,map_sub,← A.alt_bd] at h
  rw [← sub_eq_zero.mp h,sub_sub_cancel]

end Averager
end
end Bar
end ZeroSeminorm
