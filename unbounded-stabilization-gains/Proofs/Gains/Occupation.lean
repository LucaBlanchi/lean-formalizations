module

public import Proofs.Gains.Barrier
public import Mathlib.Order.Interval.Finset.Nat

/-! The occupied clock positions of a mask are the union of disjoint
intervals. Discard a short neighborhood of each addition clock to
ensure that any crossing uses an active edge. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f t T : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v : Coord}
    {z y x w X Y : Mask}

def window (a : Trace B) (e : ℕ) := Ico (src a e) (dst a e)
def occupied (a : Trace B) (X : Mask) := X.biUnion (window a)
def hazards (a : Trace B) (T : ℕ) :=
  (range B).biUnion fun i => Ico (a.t (i+1)-T) (a.t (i+1))
def safe (a : Trace B) (T : ℕ) := range (a.t B) \ hazards a T

@[simp] lemma mem_occupied : t ∈ occupied a X ↔ ∃ e ∈ X, Cross a e t := by
  simp [occupied,Cross,window]

lemma window_card (h : e < B) (a : Trace B) : (window a e).card = a.q e := by
  have := (a.gate _ h).lo
  rw [window,Nat.card_Ico,src,dst]
  omega

lemma occupied_bound (p : Path a z) (l : X ⊆ z) : occupied a X ⊆ range (a.t B) := by
  intro t h
  obtain ⟨e,he,_,t⟩ := mem_occupied.mp h
  exact mem_range.mpr (t.trans_le (a.mono (p.lt (l he)) le_rfl))

lemma windows_disjoint (p : Path a z) (u : e ∈ z) (v : f ∈ z) (d : e ≠ f) :
    Disjoint (window a e) (window a f) := by
  refine disjoint_left.mpr fun t x y => ?_
  obtain ⟨l,r⟩ := mem_Ico.mp x
  obtain ⟨l',r'⟩ := mem_Ico.mp y
  rcases lt_or_gt_of_ne d with h|h
  · exact r.not_ge ((p.ordered u v h).trans l')
  exact r'.not_ge ((p.ordered v u h).trans l)

lemma occupied_card (p : Path a z) (l : X ⊆ z) : (occupied a X).card = dist a X := by
  unfold occupied dist
  rw [card_biUnion (fun _ hx _ hy d => windows_disjoint p (l hx) (l hy) d)]
  exact sum_congr rfl fun _ hx => window_card (p.lt (l hx)) _

lemma occupied_disjoint (p : Path a z) (l : X ⊆ z) (m : Y ⊆ z) (d : Disjoint X Y) :
    Disjoint (occupied a X) (occupied a Y) := by
  refine disjoint_left.mpr fun t x y => ?_
  obtain ⟨e,u,f⟩ := mem_occupied.mp x
  obtain ⟨w,v,g⟩ := mem_occupied.mp y
  have ne : e ≠ w := fun h => disjoint_left.mp d u (h.symm ▸ v)
  exact disjoint_left.mp (windows_disjoint p (l u) (m v) ne) (mem_Ico.mpr f) (mem_Ico.mpr g)

lemma hazard_card (a : Trace B) (T : ℕ) : (hazards a T).card ≤ B*T := by
  conv_rhs => rw [←card_range B]
  apply card_biUnion_le_card_mul
  intro i _
  rw [Nat.card_Ico];omega

lemma cross_active (p : Path a z) (l : e ∈ z) (h : t ∈ safe a (2*radius b.s))
    (f : Cross a e t) : c.Live e := by
  by_contra! ne
  have u := c.dead_short p l ne
  apply (mem_sdiff.mp h).2
  obtain ⟨x,y⟩ := f
  unfold src at x
  exact mem_biUnion.mpr ⟨e,mem_range.mpr (p.lt l),mem_Ico.mpr ⟨by omega,y⟩⟩

lemma through_cut (h : t ∈ safe a (2*radius b.s)) (gap : a.t i ≤ t) (after : t < a.t (i+1))
    (r : i < B) (l : t ∉ occupied a X) : Through c i X := by
  intro z p
  refine p.1.pass gap after r.le ?_
  intro e he g
  exact l (mem_occupied.mpr ⟨e,(p.2 e).mpr ⟨he,cross_active p.1 he h g⟩,g⟩)

end ChainLengths.Gains
