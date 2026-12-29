module

public import Proofs.Differences
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Classical Finset
variable {K H Q A I : Type} [Field K] [Group H] [Fintype H] [Group Q]
variable (π : H →* Q) (hπ : Function.Surjective π)

lemma right_sum (x : H) (f : H → K) :
    Expr.push K π hπ f (π x) = (Fintype.card π.ker : K)⁻¹ *
      ∑ k : π.ker, f (x * k.val) := by
  rw [Expr.push_spec]
  congr 1
  rw [← Equiv.sum_comp ((MulAut.conjNormal x : MulAut π.ker).toEquiv)
    (fun k : π.ker => f (k.val*x))]
  simp [MulAut.conjNormal_apply,mul_assoc]

lemma pencil_span [NeZero (Fintype.card π.ker : K)] (ρ : Fin 4 → H)
    (hr : π.ker ≤ (FreeGroup.lift ρ).range) (f : H → K) (h : Expr.push K π hπ f = 0) :
    f ∈ LinearMap.range (pencil K ρ) := by
  let W := LinearMap.range (pencil K ρ)
  have he (k : π.ker) : f - translate k.val f ∈ W := by
    obtain ⟨b,hb⟩ := hr k.property
    rw [← hb]
    exact pairs ρ b f
  have E : f = (Fintype.card π.ker : K)⁻¹ • ∑ k : π.ker, (f - translate k.val f) := by
    funext x
    have H := right_sum π hπ x f
    rw [h,Pi.zero_apply] at H
    simp only [Pi.smul_apply,Finset.sum_apply,Pi.sub_apply,translate,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul,Pi.mul_apply,Pi.natCast_apply,smul_eq_mul,mul_sub,← H,sub_zero,
      ← mul_assoc,inv_mul_cancel₀ (NeZero.ne (Fintype.card π.ker : K)),one_mul]
  rw [E]
  exact W.smul_mem _ (W.sum_mem fun i _ => he i)

def lower : Lift K H →* Lift K Q where
  toFun x := ⟨π x.base,Expr.push K π hπ x.fibre⟩
  map_mul' x y := by
    apply Lift.ext
    · exact map_mul _ _ _
    change Expr.push K π hπ (x.fibre + Expr.trans K id x.base y.fibre) =
      Expr.push K π hπ x.fibre + Expr.trans K (⇑π) x.base (Expr.push K π hπ y.fibre)
    rw [map_add,Expr.push_shift]; rfl
  map_one' := by
    apply Lift.ext
    · exact map_one _
    · exact map_zero (Expr.push K π hπ)

def projectAll (K I : Type) [Field K] :
    (I → H → K) →ₗ[K] (I → Q → K) where
  toFun f i := Expr.push K π hπ (f i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma jac_push (ρ : A → H) (w : I → FreeGroup A) (f : A → H → K) :
    projectAll π hπ K I (jac K ρ w f) =
      jac K (π ∘ ρ) w (projectAll π hπ K A f) := by
  have h : (lower (K:=K) π hπ).comp (evaluate ρ f) =
      evaluate (π ∘ ρ) (projectAll π hπ K A f) := by
    ext a : 1
    rw [MonoidHom.comp_apply,evaluate_of,evaluate_of]; rfl
  funext i
  exact congrArg Lift.fibre (DFunLike.congr_fun h (w i))

lemma project_onto [NeZero (Fintype.card π.ker : K)] (I : Type) :
    Function.Surjective (projectAll π hπ K I) := by
  intro f
  exact ⟨fun i => Expr.pull K π (f i),funext fun i => Expr.push_pull π hπ _⟩

end PadicBetti.Power
