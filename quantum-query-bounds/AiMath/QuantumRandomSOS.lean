module

public import AiMath.QuantumLevelSOS
public import AiMath.QuantumQueryTheorem2Bounds
public import OdlyzkoPoonen.Probability.FiniteEvents
public import OdlyzkoPoonen.Probability.UniformTransport

@[expose] public section

namespace AiMath.Quantum
open scoped BigOperators
open Matrix OdlyzkoPoonen Filter Topology

/-- The selected Boolean level set carries at least a quarter of every
squared norm in the missing subspace. -/
def levelFrameGood {ι : Type} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (f : ι → Bool) (b : Bool) : Prop :=
  ∀ y : ι → ℝ, R *ᵥ y = y →
    y ⬝ᵥ y ≤ 4 * (y ⬝ᵥ (diagonal (fun i => if f i = b then (1:ℝ) else 0) *ᵥ y))

/-- Both output indicators lie in the actual finite sum-of-squares cone. -/
def exactSOSPair {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ) (f : ι → Bool) : Prop :=
  isSOS (LinearMap.range P.mulVecLin) (fun i => if f i then 1 else 0) ∧
  isSOS (LinearMap.range P.mulVecLin) (fun i => if f i then 0 else 1)

theorem exactSOSPair_of_frame {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (ht : R.transpose = R) (hr : R*R = R)
    (hd : ∀ i, R i i ≤ 1/16) (f : ι → Bool)
    (hf : ∀ b, levelFrameGood R f b) : exactSOSPair (1-R) f := by
  have h (b : Bool) := level_sos_of_frame_bound R ht hr hd
    (Finset.univ.filter (fun i : ι => f i = b)) (by simpa [levelFrameGood] using hf b)
  constructor
  · simpa using h true
  · simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.eq_false_iff,
      ite_not] using h false

/-- Complementing the truth table interchanges the frame events. -/
theorem levelFrameGood_not {ι : Type} [Fintype ι] [DecidableEq ι] (R : Matrix ι ι ℝ)
    (f : ι → Bool) (b : Bool) :
    levelFrameGood R (fun i => !(f i)) b = levelFrameGood R f (!b) := by
  have h : (fun i => if (!(f i)) = b then (1:ℝ) else 0) =
      (fun i => if f i = !b then (1:ℝ) else 0) := by
    funext i
    cases f i <;> cases b <;> rfl
  unfold levelFrameGood
  rw [h]

/-- The random truth-table law treats the two level sets identically. -/
theorem probability_badFrame_false {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) :
    uniformProbability (fun f : ι → Bool => ¬levelFrameGood R f false) =
      uniformProbability (fun f : ι → Bool => ¬levelFrameGood R f true) := by
  classical
  let e : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun f i => !(f i),fun f i => !(f i),by intro f; simp,by intro f; simp⟩
  have he := uniformProbability_equiv e (fun f : ι → Bool => ¬levelFrameGood R f true)
  have hf : (fun f : ι → Bool => ¬levelFrameGood R (e f) true) =
      (fun f => ¬levelFrameGood R f false) := by
    funext f
    simp only [e,Equiv.coe_fn_mk,levelFrameGood_not,Bool.not_true]
  rw [hf] at he
  exact he

/-- Finite probability reduction. This is a union bound, and does not assume
or claim a concentration bound for either frame event. -/
theorem probability_not_exactSOSPair_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (ht : R.transpose = R) (hr : R*R = R)
    (hd : ∀ i, R i i ≤ 1/16) :
    uniformProbability (fun f : ι → Bool => ¬exactSOSPair (1-R) f) ≤
      2 * uniformProbability (fun f : ι → Bool => ¬levelFrameGood R f true) := by
  have hh : ∀ f : ι → Bool, ¬exactSOSPair (1-R) f →
      ¬levelFrameGood R f true ∨ ¬levelFrameGood R f false := by
    intro f h
    by_contra hn
    push Not at hn
    exact h (exactSOSPair_of_frame R ht hr hd f (fun b => by cases b <;> tauto))
  apply (uniformProbability_mono hh).trans
  have hu := uniformProbability_or_le_add
    (fun f : ι → Bool => ¬levelFrameGood R f true)
    (fun f : ι → Bool => ¬levelFrameGood R f false)
  rw [probability_badFrame_false] at hu
  linarith

#print axioms probability_not_exactSOSPair_le
end AiMath.Quantum
