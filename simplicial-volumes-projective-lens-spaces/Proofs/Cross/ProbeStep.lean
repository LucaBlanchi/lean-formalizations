module

public import Proofs.Cross.Probe

/-! Injectivity on top homology by cutting a cycle across the open cover. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

namespace Probe
variable {S T : Set Y} {P : Probe A X Y m}

lemma step (P : Probe A X Y m) (u : IsOpen S) (v : IsOpen T)
    (q : High A (S ∩ T) (n+2)) (h : High A (overD X T) (m+n+2))
    (g : P.Detects S (n+1)) (j : P.Detects (S ∩ T) n) :
    P.Detects (S ∪ T) (n+1) := by
  intro z w e t
  have p := open_cover u v
  obtain ⟨x,y,hx,hy,f,l⟩ :=
    (open_cover (u.preimage (show Continuous (@Prod.snd X Y) from continuous_snd)) (v.preimage continuous_snd)).split w e
  have r : Fills (S ∪ T) (P.cut (n+1) x - P.cut (n+1) y) := by
    have d := t.sub (P.fills (S:=S ∪ T) l)
    rwa [map_sub,sub_sub_cancel,map_sub] at d
  have b := p.cut_fill (P.inside hx) (P.inside hy)
    (by rw [P.bd_cut,P.bd_cut,f]) r
  have k : Fills (S ∩ T) (P.cut n (bd x)) := by rw [P.comm];exact b.smul _
  obtain ⟨c,m₁,s⟩ := j _ (overlap hx hy f) (cycle_bd _) k
  have d : Cycle (x-c) := by change bd _ = 0;rw [map_sub,s,sub_self]
  have i : Inside (overD X S) (x-c) := hx.sub (inside_mono m₁ Set.inter_subset_left)
  have a := h (y-c) (hy.sub (inside_mono m₁ Set.inter_subset_right))
    (show bd _ = 0 by rw [map_sub,s,f,sub_self])
  have y' := (P.fills a).mono (Set.subset_union_right (s:=S))
  have x' : Fills (S ∪ T) (P.cut (n+1) (x-c)) := by
    have o := r.add y'
    rw [map_sub,sub_add_sub_cancel] at o
    rwa [map_sub]
  have u' := g _ i d (p.restrict_single q (P.inside i) (P.cycle d) x')
  have z' := l.add ((u'.mono Set.subset_union_left).sub (a.mono Set.subset_union_right))
  rwa [sub_sub_sub_cancel_right,sub_add_cancel] at z'

lemma injective (P : Probe A X Y m) (l : 0 < m)
    (high : ∀ j, m+1 < j → High A (Set.univ : Set X) j)
    (h : Depth (n+1) S) : P.Detects S n := by
  suffices ∀ {i} {V : Set Y}, Depth i V → ∀ j, i = j+1 → P.Detects V j from this h _ rfl
  intro i V e
  induction e with
  | empty =>
    intro j _ z t _ _
    rw [no_chain t]
    exact fills_zero _
  | @step i V W u v d g f =>
    rintro j e
    obtain rfl : i = j := by omega
    cases i with
    | zero =>
      have empty {Q : Set Y} (h : Depth 0 Q) : Q = ∅ := by cases h;rfl
      have q : V ∩ W = ∅ := empty d
      exact P.separate l u.isOpen v.isOpen (Set.disjoint_iff_inter_eq_empty.mpr q)
        (g _ rfl) (P.on_patch l v)
    | succ i =>
      exact P.step u.isOpen v.isOpen (d.high _ (by omega))
        (v.overHigh (high _ (by omega))) (g _ rfl) (f _ rfl)

end Probe

end CyclicBar.Geo
