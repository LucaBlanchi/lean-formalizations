module

public import Proofs.FockCross

@[expose] public section

namespace ProductVolume.Singular

noncomputable section

universe u

def compShuffle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}
    (e : n = p+q) (a : C (singular X) (p+1)) (b : C (singular Y) (q+1)) :
    C (singular (X × Y)) (n+1) :=
  e.symm ▸ shuffle a b

/-- Iteration of the signed shuffle. The last argument is the product of the
seminorms of the initial degree-two cycles. -/
inductive ChainSeries :
    (k : ℕ) → (X : Type u) → [TopologicalSpace X] → C (singular X) (2*k+1) → ℝ → Prop
  | start {X : Type u} [TopologicalSpace X] (a : C (singular X) 3)
      (ha : bd (singular X) 2 a = 0) : ChainSeries 1 X a (volume (singular X) 3 a)
  | step {k : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
      (a : C (singular X) 3) (ha : bd (singular X) 2 a = 0)
      (b : C (singular Y) (2*k+1)) {v : ℝ} (h : ChainSeries k Y b v) :
      ChainSeries (k+1) (X × Y) (compShuffle (by omega) a b) (volume (singular X) 3 a * v)

theorem comp_agree {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}
    (e : n = p+q) (h : 0 < p+q)
    (a : C (singular X) (p+1)) (b : C (singular Y) (q+1))
    (ha : bd (singular X) p a = 0) (hb : bd (singular Y) q b = 0) :
    ∃ hp : bd (singular (X × Y)) n (compShuffle e a b) = 0,
      cl (compShuffle e a b) hp = compTimes e h (cl a ha) (cl b hb) := by
  subst n
  exact ⟨shuffle_cycle h _ _ ha hb,(times_cl h a b ha hb).symm⟩

theorem ChainSeries.descend {X : Type u} [TopologicalSpace X] {k : ℕ}
    {a : C (singular X) (2*k+1)} {v : ℝ} (h : ChainSeries k X a v) :
    ∃ hc : bd (singular X) (2*k) a = 0, Series k X (cl a hc) v := by
  induction h with
  | start a ha => exact ⟨ha,Series.start _⟩
  | @step k X Y _ _ a ha b v h ih =>
    obtain ⟨hb,B⟩ := ih
    obtain ⟨hp,E⟩ := comp_agree (n:=2*(k+1)) (by omega) (by omega) a b ha hb
    refine ⟨hp,?_⟩
    rw [E]
    exact Series.step _ _ B

theorem many_lower {X : Type u} [TopologicalSpace X] {k : ℕ}
    {a : C (singular X) (2*k+1)} {v : ℝ} (h : ChainSeries k X a v) :
    bd (singular X) (2*k) a = 0 ∧ v ≤ √(squareConstant k) * volume (singular X) (2*k+1) a := by
  obtain ⟨hc,B⟩ := h.descend
  exact ⟨hc,B.lower⟩

end
end ProductVolume.Singular
