module

public import Proofs.Gains.Mass

/-! No common bottleneck in the trace separates singletons within an
isolated factor, whether or not their pair is supported. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w X Y : Mask} {A : Label}

def Through (c : Coding b a j) (i : ℕ) (X : Mask) :=
  ∀ z, Marks c z X → Via a B i z

lemma Through.pass (h : Through c i X) (p : Exact c A X) : Pass c i A := by
  intro z hz
  obtain ⟨l,e⟩ := mem_fiber.mp hz
  exact h z ((p.2 _ l).mp e)

lemma no_split (p : Exact c {u} X) (l : Through c i X) (k : Through c i ∅) :
    (∀ e ∈ X, e < i) ∨ ∀ e ∈ X, i ≤ e := by
  obtain ⟨z,hz,h⟩ := c.onto p.1
  have t := (p.2 _ hz).mp h
  have w : Path a ∅ := empty _ le_rfl
  have q := (Marks.zero w).mpr c.empty
  have vz := l z t
  have vy := k ∅ q
  have x := t.join q vz vy
  have y := q.join t vy vz
  have eq := c.swap hz w vz vy
  rw [h,c.empty] at eq
  have lab : c.lab (splice i z ∅) = ∅ ∨ c.lab (splice i ∅ z) = ∅ := by
    by_cases e : c.lab (splice i z ∅) = ∅
    · exact .inl e
    right
    apply bit_ext
    intro v
    have a₀ : c.lab (splice i z ∅) = {u} := by
      exact (Exchange.either (A:=∅) (u:=u) eq).resolve_right e
    have := eq v
    rw [a₀] at this
    exact add_left_cancel this.symm
  rcases lab with a₀|a₀
  · right
    intro e he
    by_contra! h'
    have g := (x.2 e).mp ((splice_left h').mpr he)
    exact c.no_live x.1 a₀ g.1 g.2
  left
  intro e he
  by_contra! h'
  have g := (y.2 e).mp ((splice_right h').mpr he)
  exact c.no_live y.1 a₀ g.1 g.2

lemma left_right (l : ∀ e ∈ X, e < i) (k : ∀ e ∈ Y, i ≤ e) :
    splice i X Y = X ∪ Y ∧ splice i Y X = ∅ := by
  constructor
  · ext e
    rw [mem_splice,mem_union]
    exact ⟨fun h => h.imp And.left And.left,fun h => h.imp (fun t => ⟨t,l _ t⟩) (fun t => ⟨t,k _ t⟩)⟩
  apply eq_empty_of_forall_notMem
  intro e h
  exact (mem_splice.mp h).elim (fun p => p.2.not_ge (k _ p.1)) (fun p => p.2.not_gt (l _ p.1))

lemma forced_link (h : Exact c {u} X) (g : Exact c {v} Y)
    (l : ∀ e ∈ X, e < i) (k : ∀ e ∈ Y, i ≤ e)
    (f : Through c i X) (p : Through c i Y) (d : u ≠ v) : Compatible u v := by
  obtain ⟨z,hz,wz⟩ := c.onto h.1
  obtain ⟨y,hy,wy⟩ := c.onto g.1
  have mz := (h.2 _ hz).mp wz
  have my := (g.2 _ hy).mp wy
  have vz := f z mz
  have vy := p y my
  have eq := c.swap hz hy vz vy
  have a₀ := my.join mz vy vz
  rw [(left_right l k).2] at a₀
  rw [wz,wy,(Marks.zero a₀.1).mp a₀] at eq
  have e : c.lab (splice i z y) = {u,v} := by
    apply bit_ext
    intro s
    have := eq s
    rw [bit_empty,add_zero] at this
    exact this.symm.trans (bit_pair _ d).symm
  have inSet := c.ok (vz.swap vy)
  rw [e] at inSet
  exact b.valid _ inSet _ (by simp) _ (by simp) d

lemma barrier (r : Reps c) (h : u.1 ∈ r.isolated) (same : u.1 = v.1)
    (d : u ≠ v) (p : Through c i (r.single u)) (q : Through c i (r.single v))
    (n : Through c i (r.single u ∪ r.single v)) (m : Through c i ∅)
    (l : r.id u < i) (k : i ≤ r.id v) : False := by
  have hv : v.1 ∈ r.isolated := same ▸ h
  have a₀ := r.singleton h
  have a₁ := r.singleton hv
  have left := (no_split a₀ p m).resolve_right (fun g => l.not_ge (g _ (r.self h)))
  have right := (no_split a₁ q m).resolve_left (fun g => k.not_gt (g _ (r.self hv)))
  have adj := forced_link a₀ a₁ left right p q d
  have a₂ := r.pair h hv d adj
  obtain ⟨e,f⟩ := left_right left right
  exact bonus_ne (r.iso_axis h) (r.iso_axis hv) same d (adj.resolve_left (not_not.mpr same))
    (product_law a₀ a₁ (E:={u,v}) (F:=∅) (by rwa [e]) (by rw [f];exact exact_empty c)
      (p.pass a₀) (q.pass a₁) (n.pass a₂) (m.pass (exact_empty c)))

end ChainLengths.Gains
