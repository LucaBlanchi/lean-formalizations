module

public import Proofs.Split
import Mathlib.Tactic.Linarith

/-! Extraction with fixed input and output isometries. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical

variable {W A B : Type} [Fintype W] [Fintype A] [Fintype B] {t d : ℕ}
    {U : CircuitFn (A ⊕ B) W} {ψ : Vec (Cube B)}

def startWeight (ψ : Vec (Cube B)) (y : Cube B) := Real.sqrt |ψ y|
def endWeight (ψ : Vec (Cube B)) (y : Cube B) :=
  if 0 ≤ ψ y then startWeight ψ y else -startWeight ψ y

omit [Fintype B] in
theorem start_sq (ψ : Vec (Cube B)) (y : Cube B) :
    startWeight ψ y * startWeight ψ y = |ψ y| := Real.mul_self_sqrt (abs_nonneg _)

omit [Fintype B] in
theorem end_sq (ψ : Vec (Cube B)) (y : Cube B) :
    endWeight ψ y * endWeight ψ y = |ψ y| := by
  unfold endWeight;split <;>simp [start_sq]

omit [Fintype B] in
theorem end_start (ψ : Vec (Cube B)) (y : Cube B) :
    endWeight ψ y * startWeight ψ y = ψ y := by
  unfold endWeight
  split
  · rename_i h;rw [start_sq,abs_of_nonneg h]
  rename_i h;rw [neg_mul,start_sq,abs_of_neg (not_le.mp h),neg_neg]

def embedding (h : Vec (Cube B)) : Vec W →ₗ[ℝ] Vec (Cube B × W) where
  toFun := insert h
  map_add' := by intro u v;ext;simp [insert,mul_add]
  map_smul' := by intro c v;ext;simp [insert,mul_left_comm]

theorem embedding_preserve {h : Vec (Cube B)} (hs : ∑ y, h y*h y=1) (u v : Vec W) :
    inner (embedding h u) (embedding h v) = inner u v := by
  rw [fiber_inner]
  have e (y : Cube B) (w : Vec W) : fiber (embedding h w) y = h y • w := rfl
  simp only [e,scale_left,scale_right,← mul_assoc,← sum_mul,hs,one_mul]

theorem vanishing (h : dual ψ d) (w : Vec W)
    (u : Vec (Cube B × W)) (hu : u ∈ (flag (startWeight ψ) W).level d) :
    inner (embedding (endWeight ψ) w) u = 0 := by
  unfold inner
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun i _ => ?_
  obtain ⟨v,hv,he⟩ := hu i
  have ht := h.2 v hv
  calc
    _ = ∑ y, w i*(ψ y*v y) := by
      refine sum_congr rfl fun y _ => ?_
      have e : startWeight ψ y*v y = u (y,i) := congrFun he y
      change endWeight ψ y*w i*u (y,i) = _
      rw [← e,mul_mul_mul_comm,end_start];ring
    _ = 0 := by rw [← mul_sum,show ∑ y, ψ y*v y=0 from ht,mul_zero]

omit [Fintype A] in
theorem overlap (ψ : Vec (Cube B)) (U : CircuitFn (A ⊕ B) W) (x : Cube A) (v w : Vec W) :
    inner (embedding (endWeight ψ) w) (coherent (startWeight ψ) U x v) =
      ∑ y, ψ y*inner w (U (combine x y) v) := by
  rw [fiber_inner]
  refine sum_congr rfl fun y _ => ?_
  change inner (endWeight ψ y • w) (startWeight ψ y • U (combine x y) v) = _
  rw [scale_left,scale_right,← mul_assoc,end_start]

theorem extract_all (hU : Circuit (A ⊕ B) W t U) (h : dual ψ d) :
    ∃ (J K : Vec W →ₗ[ℝ] Vec (Cube B × W)) (V : CircuitFn A (Cube B × W)),
      (∀ u v, inner (J u) (J v) = inner u v) ∧
      (∀ u v, inner (K u) (K v) = inner u v) ∧ Circuit A (Cube B × W) (t-d) V ∧
      ∀ x v w, inner (K w) (V x (J v)) = ∑ y, ψ y*inner w (U (combine x y) v) := by
  obtain ⟨F⟩ := schedule (startWeight ψ) hU
  obtain ⟨V,hV,he⟩ := F.extract (d:=d)
  refine ⟨embedding (startWeight ψ),embedding (endWeight ψ),V,
    embedding_preserve (by simp only [start_sq,h.1]),embedding_preserve (by simp only [end_sq,h.1]),hV,?_⟩
  intro x v w
  exact (he _ (vanishing h w) x v).trans (overlap _ _ _ _ _)

theorem extract_zero (hU : Circuit (A ⊕ B) W t U) (h : dual ψ d) (ht : t < d)
    (x : Cube A) (v w : Vec W) : ∑ y, ψ y*inner w (U (combine x y) v) = 0 := by
  obtain ⟨F⟩ := schedule (startWeight ψ) hU
  rw [← overlap,← F.full t le_rfl]
  exact vanishing h w _ ((flag _ _).mono ht (F.small _ _ _))

end ParityComposition
