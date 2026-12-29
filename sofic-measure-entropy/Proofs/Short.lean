module

public import Proofs.Duality

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {X Y B W : Type} [Fintype W] [Fintype X]
variable {S : System X Y B W} {C Δ d : ℕ}

namespace Bounds

/-- After fixing a short lift, the same representative works at every b. -/
theorem test (h : Bounds S C Δ d) {b : Bits B} (hb : b ∈ S.L)
    {u : Form Y} {x : Bits X} {I J : Finset Y}
    (hu : reads I u) (hx : reads J (fun y => S.T b y x))
    (hsize : I.card + J.card < d) :
    S.kills b u (pairing (S.H x)) ↔ ∀ y ∈ S.Z, u y = S.T b y x := by
  rw [System.kills_iff]
  refine ⟨?_,fun e => ⟨x,rfl,e⟩⟩
  rintro ⟨x',he,hy⟩
  let f : Form Y := u - (LinearMap.applyₗ x).comp (S.T b)
  have hr : reads (I ∪ J) f := by
    intro w w' hw
    change u w - S.T b w x = u w' - S.T b w' x
    rw [hu w w' (fun i hi => hw i (mem_union_left _ hi)),
      show S.T b w x = S.T b w' x from hx w w' (fun j hj => hw j (mem_union_right _ hj))]
  have hzero (y : Bits Y) (hz : y ∈ S.U) : f y = 0 := by
    change u y - S.T b y x = 0
    rw [hy y (h.second hz),← map_sub]
    exact h.descend₂ b hb y hz _ (by rw [map_sub,he,sub_self])
  intro y hz
  exact sub_eq_zero.mp (h.distance₂ _ ((card_union_le _ _).trans_lt hsize) f hr hzero y hz)

/-- For each Fourier probe there is a translation of the coefficient space
which is compatible both with the probe and with its solution average. -/
theorem shift (h : Bounds S C Δ d) (I : Finset Y) (J : Finset W) (K : Finset B)
    (hy : I.card + Δ * (C * J.card) < d)
    (hb : K.card + Δ * (C * J.card) < d)
    (u : Form Y) (v : Form W) (hu : reads I u) (hv : reads J v) :
    ∃ a : S.V, (∀ i ∈ K, a.val i = S.star i) ∧ ∀ b : S.V,
      (S.kills b.val u v ↔ S.kills (S.star + (b-a).val) u v) := by
  obtain ⟨v,rfl⟩ := represent v
  by_cases hm : v ∈ LinearMap.range S.H
  · obtain ⟨x,rfl,hx⟩ := h.fill v hm
    obtain ⟨P,Q,hp,hq,ey,eb⟩ := h.sparse x
    have hc := Nat.mul_le_mul_left Δ (hx.trans (Nat.mul_le_mul_left C (weights J _ hv)))
    have he := (card_union_le K Q).trans_lt ((Nat.add_le_add_left (hq.trans hc) _).trans_lt hb)
    obtain ⟨a,ha⟩ := erase h.distance₃ he h.cocycle
    refine ⟨a,fun i hi => ha i (mem_union_left _ hi),fun b => ?_⟩
    have hl := S.L.add_mem h.cocycle (h.third (b-a).property)
    have hsize := (Nat.add_le_add_left (hp.trans hc) I.card).trans_lt hy
    rw [h.test (h.third b.property) hu (ey _) hsize,h.test hl hu (ey _) hsize]
    have e (y : Bits Y) : S.T b.val y x = S.T (S.star+(b-a).val) y x := by
      apply eb y
      intro i hi
      change b.val i = S.star i + (b.val i - a.val i)
      rw [ha i (mem_union_right _ hi),add_sub_cancel]
    simp only [e]
  · obtain ⟨a,ha⟩ := erase h.distance₃ ((Nat.le_add_right _ _).trans_lt hb) h.cocycle
    refine ⟨a,ha,fun b => ?_⟩
    rw [System.kills_iff,System.kills_iff]
    exact iff_of_false (fun ⟨x,hx,_⟩ => hm ⟨x,hx⟩) (fun ⟨x,hx,_⟩ => hm ⟨x,hx⟩)

end Bounds

end SoficEntropy
