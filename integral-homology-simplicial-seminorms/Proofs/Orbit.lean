module

public import Proofs.Homotopy
public import Proofs.Bar

@[expose] public section

namespace ZeroSeminorm
namespace Orbit

noncomputable section

open Chain
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {n : ℕ}
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chains on all vertex tuples modulo the deck group action. -/
abbrev O (G : Type*) [Group G] (X : Type*) [MulAction G X] (n : ℕ) :=
  Chain (MulAction.orbitRel.Quotient G (Fin (n+1) → X))

def gen (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (x : Fin (n+1) → X) : O G X n :=
  basis (Quotient.mk (MulAction.orbitRel G _) x)

def proj (G : Type*) [Group G] (X : Type*) [MulAction G X] (n : ℕ) :
    Raw.R X n →L[ℝ] O G X n :=
  extend (fun x => gen G x) 1 (fun _ => (norm_basis _).le)

@[simp] theorem proj_basis (x : Fin (n+1) → X) :
    proj G X n (basis x) = gen G x := extend_basis _ _ _ _

theorem proj_ext {f g : O G X n →L[ℝ] E}
    (h : ∀ x, f (proj G X n x) = g (proj G X n x)) : f = g := by
  apply Chain.ext
  intro a
  refine Quotient.inductionOn a (fun x => ?_)
  simpa only [proj_basis,gen] using h (basis x)

theorem proj_push (a : G) (x : Raw.R X n) :
    proj G X n (Raw.push (a • ·) n x) = proj G X n x := by
  have he : (proj G X n).comp (Raw.push (a • ·) n) = proj G X n := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,Raw.push_basis,proj_basis,gen]
    exact congrArg basis (Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨a,rfl⟩)))
  exact DFunLike.congr_fun he x

def descend (G : Type*) [Group G] {X : Type*} [MulAction G X]
    (F : Raw.R X n →L[ℝ] E)
    (h : ∀ a : G, ∀ x, F (Raw.push (a • ·) n x) = F x) : O G X n →L[ℝ] E :=
  let f : MulAction.orbitRel.Quotient G (Fin (n+1) → X) → E :=
    Quotient.lift (fun x => F (basis x)) (by
      intro x y he
      obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp he)
      have hh := h a (basis y)
      rw [Raw.push_basis] at hh
      exact hh)
  extend f ‖F‖ (fun a => Quotient.inductionOn a fun x =>
    (F.le_opNorm (basis x)).trans (by rw [norm_basis,mul_one]))

theorem descend_proj (F : Raw.R X n →L[ℝ] E)
    (h : ∀ a : G, ∀ x, F (Raw.push (a • ·) n x) = F x) (x : Raw.R X n) :
    descend G F h (proj G X n x) = F x := by
  have he : (descend G F h).comp (proj G X n) = F := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,proj_basis,gen,descend,extend_basis]
    rfl
  exact DFunLike.congr_fun he x

def bd (G : Type*) [Group G] (X : Type*) [MulAction G X] (n : ℕ) :
    O G X (n+1) →L[ℝ] O G X n :=
  descend G ((proj G X n).comp (Raw.bd X n)) (fun a x => by
    simp only [ContinuousLinearMap.comp_apply,Raw.bd_push,proj_push])

theorem bd_proj (x : Raw.R X (n+1)) :
    bd G X n (proj G X (n+1) x) = proj G X n (Raw.bd X n x) := by
  rw [bd,descend_proj,ContinuousLinearMap.comp_apply]

/-- Include an orbit and project back by any equivariant map to the group. -/
def incl (a : X) (n : ℕ) : Bar.C G n →L[ℝ] O G X n :=
  Bar.fromTuple (fun y : Fin (n+1) → G => gen G (fun i => y i • a)) 1
    (fun _ => (norm_basis _).le)

theorem incl_gen (a : X) (x : Fin (n+1) → G) :
    incl a n (Bar.gen x) = gen G (fun i => x i • a) := by
  refine Bar.fromTuple_gen (f := fun y : Fin (n+1) → G => gen G (fun i => y i • a))
    (M := 1) (hf := fun _ => (norm_basis _).le) ?_ x
  intro g y
  simp only [mul_smul,gen]
  exact congrArg basis (Quotient.sound
    (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩)))

theorem bd_incl (a : X) (x : Bar.C G (n+1)) :
    bd G X n (incl a (n+1) x) = incl a n (Bar.bd G n x) := by
  have he : (bd G X n).comp (incl a (n+1)) = (incl a n).comp (Bar.bd G n) := by
    apply Bar.gen_ext
    intro y
    rw [ContinuousLinearMap.comp_apply,incl_gen,← proj_basis,bd_proj,Raw.bd_basis,
      ContinuousLinearMap.comp_apply,Bar.bd_gen]
    simp only [map_sum,map_smul,proj_basis,incl_gen]
    rfl
  exact DFunLike.congr_fun he x

def rawToG (p : X → G) (n : ℕ) : Raw.R X n →L[ℝ] Bar.C G n :=
  extend (fun x => Bar.gen (p ∘ x)) 1 (fun _ => (norm_basis _).le)

omit [MulAction G X] in
theorem rawToG_basis (p : X → G) (x : Fin (n+1) → X) :
    rawToG p n (basis x) = Bar.gen (p ∘ x) := extend_basis _ _ _ _

variable (p : X → G) (hp : ∀ a : G, ∀ x, p (a • x) = a * p x)
include hp

theorem rawToG_inv (g : G) (n : ℕ) (x : Raw.R X n) :
    rawToG p n (Raw.push (g • ·) n x) = rawToG p n x := by
  have he : (rawToG p n).comp (Raw.push (g • ·) n) = rawToG p n := by
    apply Chain.ext
    intro y
    rw [ContinuousLinearMap.comp_apply,Raw.push_basis,rawToG_basis,rawToG_basis]
    rw [show p ∘ ((g • ·) ∘ y) = (fun i => g * (p ∘ y) i) from funext (fun i => hp g (y i))]
    exact Bar.gen_inv _ _
  exact DFunLike.congr_fun he x

omit hp in
def toG (p : X → G) (hp : ∀ a : G, ∀ x, p (a • x) = a * p x)
    (n : ℕ) : O G X n →L[ℝ] Bar.C G n :=
  descend G (rawToG p n) (fun g x => rawToG_inv p hp g n x)

theorem toG_proj (x : Raw.R X n) : toG p hp n (proj G X n x) = rawToG p n x :=
  descend_proj _ _ _

theorem bd_toG (x : O G X (n+1)) :
    Bar.bd G n (toG p hp (n+1) x) = toG p hp n (bd G X n x) := by
  have he : (Bar.bd G n).comp (toG p hp (n+1)) = (toG p hp n).comp (bd G X n) := by
    apply proj_ext
    intro y
    rw [ContinuousLinearMap.comp_apply,toG_proj,ContinuousLinearMap.comp_apply,bd_proj,toG_proj]
    have hh : (Bar.bd G n).comp (rawToG p (n+1)) = (rawToG p n).comp (Raw.bd X n) := by
      apply Chain.ext
      intro z
      simp only [ContinuousLinearMap.comp_apply,rawToG_basis,Bar.bd_gen,Raw.bd_basis,map_sum,map_smul]
      rfl
    exact DFunLike.congr_fun hh y
  exact DFunLike.congr_fun he x

omit hp in
def shadow (p : X → G) (a : X) : Raw.VertexMap X where
  act := fun n => Raw.push (fun x => p x • a) n
  comm := fun _ x => Raw.bd_push _ x
  vertex := fun _ => ⟨_,Raw.push_basis _ _⟩

omit hp in
theorem incl_rawToG (p : X → G) (a : X) (x : Raw.R X n) :
    incl a n (rawToG p n x) = proj G X n ((shadow p a).act n x) := by
  have he : (incl a n).comp (rawToG p n) = (proj G X n).comp ((shadow p a).act n) := by
    apply Chain.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply,rawToG_basis,incl_gen,shadow,Raw.push_basis,proj_basis]
    rfl
  exact DFunLike.congr_fun he x

theorem shadow_equiv (a : X) (g : G) (n : ℕ) (x : Raw.R X n) :
    (shadow p a).act n (Raw.push (g • ·) n x) = Raw.push (g • ·) n ((shadow p a).act n x) := by
  have he : ((shadow p a).act n).comp (Raw.push (g • ·) n) =
      (Raw.push (g • ·) n).comp ((shadow p a).act n) := by
    apply Chain.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,shadow,Raw.push_basis]
    congr 1
    funext j
    simp only [Function.comp_apply,hp,mul_smul]
  exact DFunLike.congr_fun he x

omit hp in
def prism (p : X → G) (hp : ∀ a : G, ∀ x, p (a • x) = a * p x) (a : X) (n : ℕ) :
    O G X n →L[ℝ] O G X (n+1) :=
  descend G ((proj G X (n+1)).comp ((shadow p a).homotopy n)) (fun g x => by
    rw [ContinuousLinearMap.comp_apply,(shadow p a).equiv _ (shadow_equiv p hp a g),
      proj_push,ContinuousLinearMap.comp_apply])

theorem prism_proj (a : X) (x : Raw.R X n) :
    prism p hp a n (proj G X n x) = proj G X (n+1) ((shadow p a).homotopy n x) :=
  descend_proj _ _ _

theorem bd_prism (a : X) (x : O G X (n+1)) :
    bd G X (n+1) (prism p hp a (n+1) x) =
      x - incl a (n+1) (toG p hp (n+1) x) - prism p hp a n (bd G X n x) := by
  have he : (bd G X (n+1)).comp (prism p hp a (n+1)) =
      ContinuousLinearMap.id ℝ _ - (incl a (n+1)).comp (toG p hp (n+1)) -
        (prism p hp a n).comp (bd G X n) := by
    apply proj_ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,prism_proj,bd_proj,Raw.VertexMap.identity,
      sub_apply,ContinuousLinearMap.id_apply,toG_proj,incl_rawToG]
    simp only [Raw.VertexMap.diff,sub_apply,ContinuousLinearMap.id_apply,map_sub]
  exact DFunLike.congr_fun he x

omit hp in
theorem bd_bd (x : O G X (n+2)) : bd G X n (bd G X (n+1) x) = 0 := by
  have he : (bd G X n).comp (bd G X (n+1)) = 0 := by
    apply proj_ext
    intro y
    simp only [ContinuousLinearMap.comp_apply,bd_proj,Raw.bd_bd,map_zero,zero_apply]
  exact DFunLike.congr_fun he x

end
end Orbit
end ZeroSeminorm
