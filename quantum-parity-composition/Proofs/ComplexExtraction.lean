module

public import Proofs.ComplexEmbedding

/-! The extraction identity for full complex matrix coefficients. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Coordinate Pair
open scoped Classical
variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B] {t d : ℕ}

omit [Fintype A] in
theorem CCircuit.scale {U : CCircuitFn A W} (h : CCircuit A W t U) (x : Cube A)
    (u : W → ℂ) (c : ℂ) : U x (c • u) = c • U x u := by
  induction h with
  | start => rfl
  | free _ G ih => simp only [ih,map_smul]
  | query _ p ih =>
    funext j
    simp [ih,mul_left_comm]

theorem CCircuit.split_left {U : CCircuitFn A W} (h : CCircuit A W t U) (x : Cube A)
    (u : W → ℂ) : splitState (U x (joinState (left u))) = left (U x u) := by
  obtain ⟨G,hG⟩ := h.realify.gate x
  rw [hG,left,map_smul,← hG,join_split]
  rfl

variable {ψ : Vec (Cube B)} {U : CCircuitFn (A ⊕ B) W}

theorem cextract (hU : CCircuit (A ⊕ B) W t U) (h : dual ψ d) :
    ∃ (H : Type) (_ : Fintype H) (J K : (W → ℂ) →ₗ[ℂ] (H → ℂ)) (V : CCircuitFn A H),
      (∀ u v,herm (J u) (J v) = herm u v) ∧
      (∀ u v,herm (K u) (K v) = herm u v) ∧ CCircuit A H (t-d) V ∧
      ∀ x v w,herm (K w) (V x (J v)) = ∑ y,(ψ y:ℂ)*herm w (U (combine x y) v) := by
  obtain ⟨J,K,V,hJ,hK,hV,e⟩ := extract_all hU.realify h
  obtain ⟨Z,hZ,z⟩ := simulate hV
  let R := (put A).comp J
  let S := (put A).comp K
  refine ⟨_,inferInstance,lift R,lift S,Z,isometry ?_,isometry ?_,hZ,fun x v w => ?_⟩
  · intro u v;unfold R;rw [LinearMap.comp_apply,LinearMap.comp_apply,put_inner,hJ]
  · intro u v;unfold S;rw [LinearMap.comp_apply,LinearMap.comp_apply,put_inner,hK]
  have r (w : W → ℂ) :
      realPart (lift S w) (Z x (lift R v)) = ∑ y,ψ y*realPart w (U (combine x y) v) := by
    change realPart (mix (put A (K (left w))) (put A (K (right w))))
      (Z x (extendState (put A (J (left v))) + Complex.I • extendState (put A (J (right v))))) = _
    rw [hZ.linear,z,z]
    rw [← mix,product,put_inner,put_inner,e,e,← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [right,right,hU.split_left,hU.split_left,hU.scale,left_inner,left_inner,realPart_I]
    ring
  apply Complex.ext
  · simp only [herm,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact r w
  simp only [herm,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,← map_smul]
  exact r _

theorem czero (hU : CCircuit (A ⊕ B) W t U) (h : dual ψ d) (ht : t < d)
    (x : Cube A) (v w : W → ℂ) : ∑ y,(ψ y:ℂ)*herm w (U (combine x y) v) = 0 := by
  have r (w : W → ℂ) := extract_zero hU.realify h ht x (splitState v) (splitState w)
  simp only [join_split,splitState_inner] at r
  apply Complex.ext
  · simp only [herm,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact r w
  simp only [herm,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact r _

end ParityComposition
