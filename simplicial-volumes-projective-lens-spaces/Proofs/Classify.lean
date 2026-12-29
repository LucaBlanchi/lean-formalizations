module

public import Proofs.Two

@[expose] public section
namespace CyclicBar
variable {m : ℕ} [NeZero m] {a b c u v w r s t : ZMod m}

theorem matches_same (hm : 8 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hc : bit c = 1) (hu : bit u = 1)
    (hw : bit w = 1) (hr : bit r = 0) (ht : bit t = 0) :
    Matches a b c u v w r s t := by
  have hb : bit b = bit v := by have := h.cube; grind
  have he : 2 ∣ m := by omega
  rcases choice_bit (bit s) with hs|hs
  · exact (case000 he h ha hb hc hu hw hr hs ht).elim
  rcases choice_bit (bit v) with hv|hv
  · exact case101 he h ha (hb.trans hv) hc hu hv hw hr hs ht
  exact (case111 hm h ha (hb.trans hv) hc hu hv hw hr hs ht).elim

theorem matches_first (hm : 8 ∣ m) (h : Valid a b c u v w r s t)
    (ha : bit a = 1) (hu : bit u = 1) (hr : bit r = 0) :
    Matches a b c u v w r s t := by
  have e := h.ends.2
  have q := h.right
  rcases choice_bit (bit c) with hc|hc
  · have hw : bit w = 1 := by rcases choice_bit (bit w) with h'|h' <;> grind
    exact (one_both hm h.swap.tail hu hw hr (by grind) ha hc).elim
  rcases choice_bit (bit w) with hw|hw
  · exact (one_both hm h.tail ha hc hr (by grind) hu hw).elim
  exact matches_same hm h ha hc hu hw hr (by grind)

theorem classify (hm : 8 ∣ m) (h : Valid a b c u v w r s t) :
    Matches a b c u v w r s t ∨ Matches a b c r s t u v w ∨ Matches u v w r s t a b c := by
  have e := h.ends.1
  have q := h.left
  rcases choice_bit (bit a) with ha|ha
  · have hu : bit u = 1 := by rcases choice_bit (bit u) with h'|h' <;> grind
    exact .inr (.inr (matches_first hm h.swap.tail hu (by grind) ha))
  rcases choice_bit (bit u) with hu|hu
  · exact .inr (.inl (matches_first hm h.tail ha (by grind) hu))
  exact .inl (matches_first hm h ha hu (by grind))

end CyclicBar
