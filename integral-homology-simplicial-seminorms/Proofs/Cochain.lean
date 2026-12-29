module

public import Proofs.Bar

@[expose] public section

namespace ZeroSeminorm
namespace Bar

noncomputable section

universe u v w
variable {G : Type u} [Group G] {H : Type v} [Group H] {K : Type w} [Group K] {n : ℕ}

abbrev B (G : Type*) [Group G] (n : ℕ) := fullB (bd G n) (Z G (n+1)) (exact_le G n)

theorem memB (x : Z G (n+1)) : x ∈ B G n ↔ ∃ f : Co G n, f.comp (bd G n) = x.val := by
  constructor
  · rintro ⟨y,⟨f,hf⟩,rfl⟩
    exact ⟨f,ContinuousLinearMap.ext hf⟩
  · rintro ⟨f,hf⟩
    have hh : ∀ t, f (bd G n t) = x.val t := DFunLike.congr_fun hf
    exact ⟨⟨x.val,⟨f.toLinearMap,hh⟩⟩,⟨f,hh⟩,rfl⟩

theorem norm_of_gens (f : Co G n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : Fin (n+1) → G, ‖f (gen x)‖ ≤ K) : ‖f‖ ≤ K :=
  f.opNorm_le_bound hK (Chain.bound (f := f.toLinearMap)
    (fun a => by rw [ContinuousLinearMap.coe_coe,← gen_unit]; exact h _))

structure CochainMap (G : Type*) [Group G] (H : Type*) [Group H] where
  act : ∀ n : ℕ, Co G n →L[ℝ] Co H n
  norm : ∀ n f, ‖act n f‖ ≤ ‖f‖
  comm : ∀ n f, act (n+1) (f.comp (bd G n)) = (act n f).comp (bd H n)

namespace CochainMap

def coc (φ : CochainMap G H) (n : ℕ) : Z G n →L[ℝ] Z H n :=
  ((φ.act n).comp (Z G n).subtypeL).codRestrict (Z H n) (by
    intro x w
    have hz : x.val.comp (bd G n) = 0 := ContinuousLinearMap.ext x.property
    have he := φ.comm n x.val
    rw [hz,map_zero] at he
    exact DFunLike.congr_fun he.symm w)

def lift (φ : CochainMap G H) (n : ℕ) : HBound G n →L[ℝ] HBound H n :=
  (B G n).liftQL ((B H n).mkQL.comp (φ.coc (n+1))) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (memB _).mpr
    obtain ⟨f,hf⟩ := (memB _).mp hx
    refine ⟨φ.act n f,?_⟩
    change (φ.act n f).comp (bd H n) = φ.act (n+1) x.val
    rw [← hf,φ.comm])

theorem lift_apply (φ : CochainMap G H) (x : Z G (n+1)) :
    φ.lift n ((B G n).mkQ x) = (B H n).mkQ (φ.coc (n+1) x) := rfl

theorem contraction (φ : CochainMap G H) (x : HBound G n) :
    ‖φ.lift n x‖ ≤ ‖x‖ := by
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := QuotientAddGroup.exists_norm_mk_lt (S := (B G n).toAddSubgroup) x
    (sub_pos.mpr h)
  change ‖z‖ < ‖x‖ + (‖φ.lift n x‖ - ‖x‖) at hz'
  rw [add_sub_cancel] at hz'
  change (B G n).mkQ z = x at hz
  rw [← hz,lift_apply] at hz'
  have hn := (Submodule.Quotient.norm_mk_le (B H n) (φ.coc (n+1) z)).trans (φ.norm _ z.val)
  exact (not_lt.mpr hn) hz'

def after (ψ : CochainMap H K) (φ : CochainMap G H) : CochainMap G K where
  act := fun n => (ψ.act n).comp (φ.act n)
  norm := fun n f => (ψ.norm n _).trans (φ.norm n f)
  comm := by
    intro n f
    simp only [ContinuousLinearMap.comp_apply,φ.comm,ψ.comm]

theorem retract (φ : CochainMap G H) (ψ : CochainMap H G)
    (h : ∀ f : Co G (n+1), ψ.act (n+1) (φ.act (n+1) f) = f) :
    Function.LeftInverse (ψ.lift n) (φ.lift n) := by
  intro x
  obtain ⟨z,rfl⟩ := (B G n).mkQ_surjective x
  rw [lift_apply,lift_apply]
  exact congrArg (B G n).mkQ (Subtype.ext (h z.val))

end CochainMap

def pullCo (φ : H →* G) (n : ℕ) : Co G n →ₗ[ℝ] Co H n where
  toFun := fun f => fromTuple (fun x : Fin (n+1) → H => f (gen (φ ∘ x))) ‖f‖
    (fun x => gen_bound f _)
  map_add' := by
    intro f g
    apply Chain.ext
    intro x
    simp only [fromTuple,Chain.extend_basis,add_apply]
  map_smul' := by
    intro c f
    apply Chain.ext
    intro x
    simp only [fromTuple,Chain.extend_basis,smul_apply,RingHom.id_apply]

theorem pullCo_gen (φ : H →* G) (f : Co G n) (x : Fin (n+1) → H) :
    pullCo φ n f (gen x) = f (gen (φ ∘ x)) := by
  refine fromTuple_gen (f := fun y : Fin (n+1) → H => f (gen (φ ∘ y))) (M := ‖f‖) (hf := fun _ => gen_bound f _) ?_ x
  intro a y
  have he : φ ∘ (fun i => a * y i) = fun i => φ a * (φ ∘ y) i :=
    funext (fun i => map_mul _ _ _)
  rw [he,gen_inv]

theorem pullCo_norm (φ : H →* G) (f : Co G n) : ‖pullCo φ n f‖ ≤ ‖f‖ :=
  norm_of_gens _ (norm_nonneg _) (fun x => by rw [pullCo_gen]; exact gen_bound _ _)

def pull (φ : H →* G) : CochainMap G H where
  act := fun n => (pullCo φ n).mkContinuous 1 (fun f => by rw [one_mul]; exact pullCo_norm _ _)
  norm := fun _ f => pullCo_norm φ f
  comm := by
    intro n f
    change pullCo φ (n+1) (f.comp (bd G n)) = (pullCo φ n f).comp (bd H n)
    apply gen_ext
    intro x
    simp only [pullCo_gen,ContinuousLinearMap.comp_apply,bd_gen,map_sum,map_smul]
    rfl

theorem pull_gen (φ : H →* G) (f : Co G n) (x : Fin (n+1) → H) :
    (pull φ).act n f (gen x) = f (gen (φ ∘ x)) := pullCo_gen φ f x

theorem pull_retract (φ : H →* G) (ψ : G →* H) (h : Function.LeftInverse φ ψ) (n : ℕ) :
    Function.LeftInverse ((pull ψ).lift n) ((pull φ).lift n) := by
  apply CochainMap.retract
  intro f
  apply gen_ext
  intro x
  rw [pull_gen,pull_gen]
  exact congrArg (fun y => f (gen y)) (funext fun i => h (x i))

end
end Bar
end ZeroSeminorm
