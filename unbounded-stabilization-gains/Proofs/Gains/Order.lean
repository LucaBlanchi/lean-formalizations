module

public import Proofs.Gains.Swap

/-! Edges from other clean blocks cannot separate two incompatible
singletons. The incompatibility graph is connected. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord} {z y : Mask}

namespace Reps
variable (r : Reps c)

lemma id_ne (h : u.1 ∈ r.good) (l : v.1 ∈ r.good) (d : u.1 ≠ v.1) :
    r.id u ≠ r.id v := fun e => d (congrArg Prod.fst (r.inj (r.axis h rfl) (r.axis l rfl) e))

lemma side_mask (h : u.1 ∈ r.good) (k : t.1 ∈ r.good) (d : u.1 ≠ t.1)
    (p : Local c z) (m : c.lab z = {u,t}) (he : e ∈ r.mask u.1 z) :
    r.id u < r.id t ↔ e < r.id t := by
  obtain ⟨y,q,n⟩ := c.pick_small (b.single _ (r.axis k rfl)) (by simp)
  have hz := r.has k p (by simp [m])
  have hy := r.has k q (by simp [n])
  have eq := c.through p.1 q.1 hz hy
  obtain ⟨x,_⟩ := eq.locals ((p.1.through hz).swap (q.1.through hy))
    ((q.1.through hy).swap (p.1.through hz))
    (by rw [m,n]; exact (card_union_le _ _).trans (by have := two_small u t;simp only [card_singleton];omega))
  rw [m,n] at eq
  have blank := r.blank h q (by
    intro v hv
    rw [n,mem_singleton]
    intro f;exact d (hv.symm.trans (congrArg Prod.fst f)))
  let Z := splice (r.id t+1) z y
  have pos (f : ℕ) (hf : f ∈ r.mask u.1 z) : f ∈ r.mask u.1 Z ↔ f < r.id t := by
    obtain ⟨l,g⟩ := mem_inter.mp hf
    have ne : f ≠ r.id t := fun v =>
      disjoint_left.mp (r.group_disjoint h k d) (v ▸ g) (r.in_group _)
    have miss : f ∉ y := fun v => notMem_empty f
      (blank ▸ (mem_inter.mpr ⟨v,g⟩ : f ∈ r.mask u.1 y))
    simp [mask,Z,l,g,miss,show f < r.id t+1 ↔ f < r.id t by omega]
  have rep : r.id u ∈ r.mask u.1 z :=
    mem_inter.mpr ⟨r.has h p (by simp [m]),r.in_group _⟩
  rw [←pos _ he,←pos _ rep]
  rcases eq.either with f|f
  · rw [r.same h x p (by simp [m,f])]
    exact iff_of_true rep he
  rw [r.same h x q (by simp [n,f]),blank]
  simp

lemma no_between (h : u.1 ∈ r.good) (k : t.1 ∈ r.good) (d : u.1 ≠ t.1)
    (same : v.1 = u.1) (inc : ¬Compatible u v) (ne : u ≠ v)
    (lt : r.id u < r.id t) (gt : r.id t < r.id v) : False := by
  have hv : v.1 ∈ r.good := same.symm ▸ h
  have dv : v.1 ≠ t.1 := by omega
  have tq := r.axis k rfl
  obtain ⟨z,p,m⟩ := c.pick_small (b.pair _ (r.axis h rfl) _ tq (Or.inl d)) ((two_small _ _).trans (by decide))
  obtain ⟨y,q,n⟩ := c.pick_small (b.pair _ (r.axis hv rfl) _ tq (Or.inl dv)) ((two_small _ _).trans (by decide))
  have hz := r.has k p (by simp [m])
  have hy := r.has k q (by simp [n])
  have eq := c.through p.1 q.1 hz hy
  obtain ⟨x,w⟩ := eq.locals ((p.1.through hz).swap (q.1.through hy))
    ((q.1.through hy).swap (p.1.through hz)) (by
      rw [m,n]
      exact (card_union_le _ _).trans ((Nat.add_le_add (two_small _ _) (two_small _ _)).trans (by decide)))
  let Z := splice (r.id t+1) z y
  have hit : r.id u ∈ Z := (splice_left (by omega : r.id u < r.id t+1)).mpr (r.has h p (by simp [m]))
  have hit' : r.id v ∈ Z := (splice_right gt).mpr (r.has hv q (by simp [n]))
  have sub : ∀ l ∈ c.lab Z, l = u ∨ l = v ∨ l = t := by
    intro l hl
    have := eq.sub hl
    simp [m,n] at this
    tauto
  have mem₁ : r.id u ∈ r.mask u.1 Z := mem_inter.mpr ⟨hit,r.in_group _⟩
  have mem₂ : r.id v ∈ r.mask u.1 Z :=
    mem_inter.mpr ⟨hit',by rw [←same];exact r.in_group _⟩
  have tu : u ∈ c.lab Z := by
    by_contra! no
    by_cases vv : v ∈ c.lab Z
    · have eq' : r.mask u.1 Z = r.mask u.1 y := by
        apply r.same h x q
        intro l hl
        have nt : l ≠ t := fun e => d (hl.symm.trans (congrArg Prod.fst e))
        rw [n,mem_insert,mem_singleton]
        constructor
        · intro e
          exact Or.inl (((sub l e).resolve_left (by rintro rfl;contradiction)).resolve_right nt)
        rintro (rfl|rfl) <;> first | assumption | contradiction
      rw [eq',←same] at mem₁
      exact gt.not_ge ((r.side_mask hv k dv q n mem₁).mpr lt).le
    have blank := r.blank h x (by
      intro l hl mem
      rcases sub _ mem with f|f|f
      · exact no (f ▸ mem)
      · exact vv (f ▸ mem)
      exact d (hl.symm.trans (congrArg Prod.fst f)))
    rw [blank] at mem₁
    exact notMem_empty _ mem₁
  have vv : v ∉ c.lab Z := fun e => inc (b.valid _ (c.ok x.1) _ tu _ e ne)
  have eq' : r.mask u.1 Z = r.mask u.1 z := by
    apply r.same h x p
    intro l hl
    have nt : l ≠ t := fun e => d (hl.symm.trans (congrArg Prod.fst e))
    rw [m,mem_insert,mem_singleton]
    constructor
    · intro e
      exact Or.inl ((sub l e).resolve_right (not_or.mpr ⟨by rintro rfl;contradiction,nt⟩))
    rintro (rfl|rfl) <;> first | assumption | contradiction
  rw [eq'] at mem₂
  exact gt.not_ge ((r.side_mask h k d p m mem₂).mp lt).le

end Reps
end ChainLengths.Gains
