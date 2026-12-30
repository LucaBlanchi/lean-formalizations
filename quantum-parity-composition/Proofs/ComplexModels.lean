module

public import Proofs.Coordinate

/-! Equivalence for real-valued matrix elements, clean phases and decisions. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset Coordinate
open scoped Classical
variable {W A : Type} [Fintype W] [Fintype A] {t : ℕ}

theorem extend_herm (u v : Vec W) : herm (extendState u) (extendState v) = (inner u v:ℂ) := by
  apply Complex.ext
  · exact extend_realPart _ _
  simp [herm,realPart,extendState]

theorem complex_unit_ball (p : Vec (Cube A)) (t : ℕ) : celement p t ↔ element p t := by
  constructor
  · rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
    refine ⟨_,inferInstance,_,splitState a,splitState b,hU.realify,
      (splitState_inner _ _).trans ha,(splitState_inner _ _).trans hb,fun x => ?_⟩
    rw [join_split,splitState_inner]
    exact congrArg Complex.re (e x)
  rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
  obtain ⟨V,hV,h⟩ := simulate hU
  refine ⟨_,inferInstance,V,extendState (put A a),extendState (put A b),hV,?_,?_,fun x => ?_⟩
  · rw [extend_realPart,put_inner,ha]
  · rw [extend_realPart,put_inner,hb]
  rw [h,extend_herm,put_inner,e]

theorem complex_clean (f : Cube A → Bool) (t : ℕ) : cphase f t ↔ phase f t := by
  constructor
  · rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
    refine ⟨_,inferInstance,_,splitState a,splitState b,hU.realify,
      (splitState_inner _ _).trans ha,(splitState_inner _ _).trans hb,fun x => ?_⟩
    rw [join_split,e]
    exact split_mul (fun _ => sign (f x)) b
  rintro ⟨W,_,U,a,b,hU,ha,hb,e⟩
  obtain ⟨V,hV,h⟩ := simulate hU
  refine ⟨_,inferInstance,V,extendState (put A a),extendState (put A b),hV,?_,?_,fun x => ?_⟩
  · rw [extend_realPart,put_inner,ha]
  · rw [extend_realPart,put_inner,hb]
  rw [h,e,map_smul]
  funext i;simp [extendState]

theorem Gate.involutive_complex {M : Gate W} (h : ∀ u,M.act (M.act u) = u) (z : W → ℂ) :
    M.complexify.act (M.complexify.act z) = z := by
  funext i
  apply Complex.ext <;>simp [Gate.complexify,complexLift,h]

theorem complex_decide (f : Cube A → Bool) (ε : ℝ) (t : ℕ) :
    cdecision f ε t ↔ decision f ε t := by
  constructor
  · rintro ⟨W,_,U,a,M,hU,ha,hM,e⟩
    refine ⟨_,inferInstance,_,splitState a,M.realify,hU.realify,
      (splitState_inner _ _).trans ha,fun v => ?_,fun x => ?_⟩
    · change splitState (M.act (M.act (joinState v))) = v
      rw [hM,split_join]
    rw [join_split]
    exact (e x).trans_eq (congrArg (sign (f x)*·) (splitState_inner _ _).symm)
  rintro ⟨W,_,U,a,M,hU,ha,hM,e⟩
  obtain ⟨V,hV,h⟩ := simulate hU
  refine ⟨_,inferInstance,V,extendState (put A a),(gates (fun _ : Option A => M)).complexify,
    hV,?_,Gate.involutive_complex ?_,fun x => ?_⟩
  · rw [extend_realPart,put_inner,ha]
  · intro u;funext i;exact congrFun (hM (lane u i.1)) i.2
  rw [h,Gate.complex_act,free_act,extend_realPart,put_inner]
  exact e x

end ParityComposition
