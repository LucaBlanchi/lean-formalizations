module

public import Proofs.Gains.Slice

/-! A singleton label on an isolated block uses only the four
representative edges of the block, up to inactive edges. -/
@[expose] public noncomputable section
namespace ChainLengths.Gains
open Finset
open scoped Classical

variable {B j i k l e f : ℕ} {a : Trace B} {b : Board} {c : Coding b a j} {u v t : Coord}
    {z y x w : Mask}

namespace Reps
variable (r : Reps c)

lemma slice_sum (h : u.1 ∈ r.good) (k₀ : v.1 ∈ r.good) (l₀ : t.1 ∈ r.good)
    (k₁ : r.anchor v.1 < r.anchor u.1) (l₁ : r.anchor u.1 < r.anchor t.1)
    (vk : r.id v = r.anchor v.1) (tl : r.id t = r.anchor t.1)
    (clear : r.gap v.1 = r.gap t.1)
    (p : Local c z) (q : Local c y) (m : c.lab z = {u,v,t}) (n : c.lab y = {v,t}) (s : Coord) :
    ∑ e ∈ r.mask u.1 z, c.col e s = bit {u} s := by
  have d : u.1 ≠ v.1 := fun e => k₁.ne (congrArg _ e.symm)
  have g : u.1 ≠ t.1 := fun e => l₁.ne (congrArg _ e)
  obtain ⟨w,o,f,sw⟩ := r.window h k₀ l₀ (r.ordered k₀ h k₁) (r.ordered h l₀ l₁) d g p q m n
  rw [vk,tl] at sw
  have sub : r.mask u.1 z ⊆ range B := inter_subset_left.trans p.1.sub
  have eq := sum_congr (s₁:=range B) rfl
    (fun e _ => r.slice h k₀ l₀ k₁ l₁ clear p q m n d g o.1 sw e s)
  rw [sum_add_distrib,sum_marks o.1.sub,sum_marks q.1.sub,sum_marks sub,
    c.columns o.1,c.columns q.1,f,n] at eq
  have sep : bit {u,v,t} s = bit {u} s + bit {v,t} s := by
    by_cases ne : s = u
    · subst s
      simp [bit,show u ≠ v from fun x => d (congrArg Prod.fst x),
        show u ≠ t from fun x => g (congrArg Prod.fst x)]
    simp [bit,ne]
  exact add_left_cancel (a:=bit {v,t} s) (eq.symm.trans (sep.trans (add_comm _ _)))

lemma pure (h : u.1 ∈ r.isolated) (p : Local c x) (m : c.lab x = {u}) (s : Coord) :
    ∑ e ∈ r.mask u.1 x, c.col e s = bit {u} s := by
  obtain ⟨l,k,hk,l',hl,k₁,l₁,d,f⟩ := mem_filter.mp h
  let v : Coord := (k,0)
  let t : Coord := (l',0)
  have a₀ := r.axis l (show u.1 = u.1 from rfl)
  have a₁ := r.axis hk (show v.1 = k from rfl)
  have a₂ := r.axis hl (show t.1 = l' from rfl)
  have ne : u.1 ≠ v.1 := fun e => k₁.ne (congrArg _ e.symm)
  have ne' : u.1 ≠ t.1 := fun e => l₁.ne (congrArg _ e)
  have nt : v.1 ≠ t.1 := fun e => (k₁.trans l₁).ne (congrArg _ e)
  obtain ⟨z,pz,mz⟩ := c.pick_small (b.triple _ a₀ _ a₁ _ a₂ ne nt ne') ((three_small _ _ _).trans (by decide))
  obtain ⟨y,py,my⟩ := c.pick_small (b.pair _ a₁ _ a₂ (Or.inl nt)) ((two_small _ _).trans (by decide))
  have eq := r.same l p pz (by
    intro w hw
    have e : w ≠ v := fun k => ne (hw.symm.trans (congrArg Prod.fst k))
    have f : w ≠ t := fun k => ne' (hw.symm.trans (congrArg Prod.fst k))
    simp [m,mz,e,f])
  rw [eq]
  exact r.slice_sum l hk hl k₁ l₁ rfl rfl (d.trans f.symm) pz py mz my s

lemma pure_edges (h : u.1 ∈ r.isolated) (p : Local c x) (m : c.lab x = {u}) :
    ∀ e ∈ x, c.Live e → e ∈ r.mask u.1 x :=
  c.exhausted p.1 inter_subset_left (by rw [m];exact r.pure h p m)

end Reps
end ChainLengths.Gains
