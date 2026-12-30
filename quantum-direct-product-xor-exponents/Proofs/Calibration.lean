module

public import Proofs.JetCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Any delay strictly above the signed adversary value can be made the same
on every input. Small, orthogonal, label-dependent tags supply the extra cost. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Clock
open Finset Layers
open scoped Classical
variable {X A W : Type} [Fintype W] [Fintype X] {enc : X → Cube A} {F : Vec X} {d : ℝ}

structure Timed (enc : X → Cube A) (F : Vec X) (delay : Vec X) extends Clock enc where
  S : X → Stage Mem
  realization : ∀ x a u,step x a u = (S x).act (a,u)
  jets : ∀ x,Jet (S x) (F x) (delay x)

theorem Tangent.timed (T : Tangent enc F d) (hi : Function.Injective enc)
    (hf : ∀ x,F x*F x=1) : Nonempty (Timed enc F (fun _ => d)) := by
  obtain ⟨j,v,r,hv,he,hm,hr⟩ := T.complete hi hf
  let a := fun p : Bool × X => if p.1 then joinPort 1 (phaseMem j (enc p.2) (v p.2))
    else joinPort 0 (phaseMem j (enc p.2) (r p.2))
  let b := fun p : Bool × X => if p.1 then joinPort (F p.2) (v p.2)
    else joinPort (-F p.2*d) (v p.2+r p.2)
  have eg : gram a = gram b := by
    funext ⟨i,x⟩ ⟨k,y⟩
    have e₁ := he x y
    have e₂ := hm x y
    have e₃ := hm y x
    have e₄ := hr x y
    unfold defect at e₁ e₂ e₃ e₄
    rw [dot_comm (v y) (r x),dot_comm (v y) (v x),
      dot_comm (phaseMem j (enc y) (v y))] at e₃
    cases i <;> cases k <;>
      simp only [gram,a,b,ite_true,Bool.false_eq_true,ite_false,join_dot,addition,add_right] <;>
      linarith
  obtain ⟨G,hG⟩ := align a b eg
  let S := fun x => atGate j G (enc x)
  have base (x) : (S x).act (1,v x) = (F x,v x) :=
    congrArg separatePort (hG (true,x))
  have hm' (x) : (S x).mobile (v x) := by
    have e : (S x).delta (r x) = v x := by
      have e : (S x).act (0,r x) = (-F x*d,v x+r x) := congrArg separatePort (hG (false,x))
      exact sub_eq_iff_eq_add.mpr (congrArg Prod.snd e)
    rw [←e];exact Stage.mobile_delta _ _
  exact ⟨⟨fromGate enc j G,S,fun _ _ _ => rfl,
    fun x => Classical.choice ((S x).jets (base x) (hm' x) (hv x) (hf x))⟩⟩

theorem augment (T : Catalyst enc F d) (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1)
    [Nonempty X] {e : ℝ} (he : d < e) : Nonempty (Tangent enc F e) := by
  obtain ⟨j,hj⟩ := separators hi
  let c := Real.sqrt ((e-d)/Fintype.card X)
  have hc : 0 < c := by unfold c;positivity
  have hc' : (Fintype.card X:ℝ)*(c*c) = e-d := by
    unfold c
    rw [Real.mul_self_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  let tag (x : X) (i : X × X) := if i.1=x then c else 0
  let v (x : X) := Sum.elim (T.v x) (tag x)
  have tagDot (x : X) (u : Vec (X × X)) (f : X × X → ℝ) :
      ∑ i,f i * tag x i * u i = ∑ y,f (x,y) * c * u (x,y) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [tag,ite_mul,mul_ite]
  have budget (x : X) : dot (v x) (v x) = e := by
    rw [show v x = Sum.elim (T.v x) (tag x) from rfl,dot_join,T.cost]
    simp [dot,Fintype.sum_prod_type,tag,hc']
  let a := Sum.elim T.j j
  have eq (x y) : F x * F y + dot (v x) (v y) =
      1 + dot (phaseMem a (enc x) (v x)) (phaseMem a (enc y) (v y)) := by
    have h : defect enc j tag tag x y = 0 := by
      by_cases h : x=y
      · subst y;rw [defect,phaseMem_dot,sub_self]
      rw [defect_expand,tagDot]
      simp [tag,h]
    have h₁ : defect enc a v v x y = 1-F x*F y := by
      unfold a v
      rw [defect_sum,h,add_zero,defect]
      linarith [T.equation x y]
    unfold defect at h₁
    linarith
  let t (y : X) (i : X × X) : ℝ :=
    if i.2=y then (if i.1=y then -(e+e^2) else e*F i.1*F y - dot (v i.1) (v y))/(2*c)
    else 0
  let r (y : X) := Sum.elim (0 : Vec T.Mem) (t y)
  refine ⟨{ Mem := T.Mem ⊕ X × X, j := a, v := v, cost := budget, equation := eq,
            r := r, mixed := ?_,diagonal := ?_ }⟩
  · intro x y
    unfold a v r
    rw [defect_sum]
    have hz : defect enc T.j T.v (fun _ => 0) x y = 0 := by simp [defect]
    rw [hz,zero_add]
    change defect enc j tag t x y = e*F x*F y - dot (v x) (v y)
    by_cases h : x=y
    · subst y;rw [defect,phaseMem_dot,sub_self,budget,mul_assoc,hf,mul_one,sub_self]
    rw [defect_expand,tagDot]
    simp [t,h,hj x y h]
    field_simp
    ring
  intro x
  unfold v r
  rw [dot_join,dot_zero,zero_add]
  have ht := tagDot x (t x) (fun _ => 1)
  simp only [one_mul] at ht
  rw [dot,ht]
  simp [t]
  field_simp

theorem calibrated [Nonempty X] [Fintype A] (hi : Function.Injective enc) (hf : ∀ x,F x*F x=1)
    (hd : signedAdv enc F < d) : Nonempty (Timed enc F (fun _ => d)) := by
  obtain ⟨c⟩ := phase_witness hi hf
  obtain ⟨t⟩ := augment c hi hf hd
  exact t.timed hi hf

end DirectProduct.Clock
