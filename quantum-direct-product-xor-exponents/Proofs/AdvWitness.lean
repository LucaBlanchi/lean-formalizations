module

public import Proofs.AdvCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The signed adversary value admits an exact phase-conversion witness. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical
variable {X A : Type} [Fintype X] {enc : X → Cube A} {F : Vec X}

theorem adv_nonneg [Nonempty X] (hi : Function.Injective enc) (hf : ∀ i,F i*F i=1) :
    0 ≤ signedAdv enc F := by
  refine le_csSup (adv_bounded hi hf) ?_
  refine ⟨0,⟨by intro u v;simp,by intro v;simp,?_⟩,1,dot_pos _ one_ne_zero,by simp⟩
  intro i v
  simp;exact dot_nonneg _

def resourceGoal (F : Vec X) (d : ℝ) : Charges X := (1-ray F,fun _ => d)

theorem adv_separator (hi : Function.Injective enc) (hf : ∀ i,F i*F i=1)
    (L : Charges X →ₗ[ℝ] ℝ)
    (hL : ∀ i v,v ≠ 0 → 0 < L (atom enc F i v)) :
    0 ≤ L (resourceGoal F (signedAdv enc F)) := by
  let P := -(L.comp (LinearMap.inl ℝ (Kernel X) (Vec X)))
  let p := fun i => L (0,basisVec i)
  have he (K : Kernel X) (v : Vec X) : L (K,v) = dot p v - P K := by
    have e : (K,v) = ((0:Kernel X),v) + (K,0) := by simp
    rw [e,map_add]
    change L (0,v)+L (K,0) = _ - -L (K,0)
    rw [sub_neg_eq_add,add_left_inj]
    have h : v = ∑ i,v i • basisVec i := by
      ext i
      simp [Finset.sum_apply,basisVec]
    let B := L.comp (LinearMap.inr ℝ (Kernel X) (Vec X))
    change B v = _
    conv => lhs;rw [h,map_sum]
    exact sum_congr rfl fun i _ => (map_smul B (v i) (basisVec i)).trans (mul_comm _ _)
  have hp (i : X) : 0 < p i := by
    have h : basisVec i ≠ 0 := by intro e;simpa [basisVec] using congrFun e i
    have hx : atom enc F none (basisVec i) = (0,basisVec i) := by
      ext <;> simp [atom,cutWeight,phase,basisVec]
    simpa only [hx] using hL none (basisVec i) h
  let v : Vec X := fun i => Real.sqrt (p i)
  let d : Vec X := fun i => (v i)⁻¹
  have hv (i : X) : 0 < v i := Real.sqrt_pos.mpr (hp i)
  have hvv (i : X) : v i * v i = p i := Real.mul_self_sqrt (hp i).le
  have hD (u : Vec X) :
      dot p (fun x => diag d u x * diag d u x) = dot u u := by
    refine sum_congr rfl fun i _ => ?_
    change p i * ((v i)⁻¹*u i * ((v i)⁻¹*u i)) = _
    rw [← hvv]
    field_simp [(hv i).ne']
  have ha : admissible enc F (advOp F d P) := by
    refine ⟨advOp_self _ _ _,advOp_anti hf _ _,fun i u => ?_⟩
    rw [advOp_dot,advOp_dot,← map_sub]
    let w := diag d u
    have e : symPair F (diag d u) (diag d u) -
        symPair F (diag d (toggle enc i u)) (diag d (toggle enc i u)) =
        (2:ℝ) • (atom enc F (some i) w).1 := by
      ext a b
      simp [symPair,toggle,diag,w,atom,ray,cutWeight]
      ring
    rw [e,map_smul,smul_eq_mul]
    have hl : 0 ≤ L (atom enc F (some i) w) := by
      by_cases hw : w=0
      · have hz : atom enc F (some i) 0 = 0 := by ext <;> simp [atom,ray]
        rw [hw,hz,map_zero]
      exact (hL _ w hw).le
    have heq := he (atom enc F (some i) w).1 (atom enc F (some i) w).2
    rw [Prod.mk.eta] at heq
    rw [heq] at hl
    have hh : dot p (atom enc F (some i) w).2 = dot u u := hD u
    rw [hh] at hl
    linarith
  by_cases hn : v = 0
  · have hx : IsEmpty X := ⟨fun i => (hv i).ne' (congrFun hn i)⟩
    have hz : resourceGoal F (signedAdv enc F) = 0 := by ext i <;> exact isEmptyElim i
    rw [hz,map_zero]
  have hx := dot_pos v hn
  have hu : dot (advOp F d P v) v / dot v v ≤ signedAdv enc F :=
    le_csSup (adv_bounded hi hf) ⟨_,ha,v,hx,div_mul_cancel₀ _ hx.ne'⟩
  rw [div_le_iff₀ hx,advOp_dot] at hu
  have hd : diag d v = 1 := funext fun i => inv_mul_cancel₀ (hv i).ne'
  have e : symPair F 1 1 = 1-ray F := by ext i j;simp [symPair,ray];ring
  rw [hd,e] at hu
  have hn : dot p (fun _ => signedAdv enc F) = signedAdv enc F * dot v v := by
    unfold dot
    simp [hvv,mul_sum,mul_comm]
  rw [resourceGoal,he,hn]
  exact sub_nonneg.mpr hu

theorem adv_resources [Nonempty X] [Fintype A] (hi : Function.Injective enc)
    (hf : ∀ i,F i*F i=1) :
    ∃ w,charge enc F w = resourceGoal F (signedAdv enc F) := by
  by_contra ht
  have hc : 0 ≤ mass (resourceGoal F (signedAdv enc F)) :=
    sum_nonneg fun _ _ => adv_nonneg hi hf
  obtain ⟨L,hL,h⟩ := split_cost enc F _ hc ht
  exact hL.not_ge (adv_separator hi hf L h)

end DirectProduct.Layers
