module
public import Proofs.Shift.Mix

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

namespace Span
abbrev Task := Span × Finset Test × Plane

lemma extend (T : Task) (r : ℕ) (u : Bits) :
    ∃ (s : ℕ) (v : Bits), r < s ∧ (∀ j ≤ r, u j = v j) ∧
      ∀ w : Bits, (∀ j ≤ s, v j = w j) → T.1.Valid T.2.1 T.2.2 w := by
  classical
  rcases T with ⟨C,E,z⟩
  obtain ⟨x,hx,he⟩ := C.assign E (r+4)
  let g (e : Test) := gcd (C.arg x e.1 e.2)
  let v (i : ℕ) := if i ≤ r then u i else
    decide (∃ e ∈ E, g e = i ∧ C.norm e.1 e.2 = z)
  refine ⟨r+1+E.sup g,v,by omega,fun j hj => by simp [v,hj],fun w hw => ⟨x,?_⟩⟩
  intro e h
  have gt : r+4 < g e := hx _ h
  refine ⟨(by change 4 < g e; omega),?_⟩
  change w (g e) = true ↔ C.norm e.1 e.2 = z
  rw [← hw _ (le_trans (le_sup (f:=g) h) (Nat.le_add_left _ _))]
  simp only [v,ite_eq_right (by omega : ¬g e ≤ r),decide_eq_true_eq]
  exact ⟨by rintro ⟨a,ha,eq,hz⟩; exact (he _ h _ ha eq.symm).trans hz,
    fun hz => ⟨_,h,rfl,hz⟩⟩

end Span
def Rich (u : Bits) := ∀ C : Span, ∀ E z, C.Valid E z u

theorem painting : ∃ u : Bits, Rich u := by
  have : Nonempty Span := ⟨ident⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Span.Task
  choose s v hv using Span.extend
  let seq : ℕ → ℕ × Bits := Nat.rec (0,fun _ => false)
    (fun i a => (s (f i) a.1 a.2, v (f i) a.1 a.2))
  have hs : StrictMono (fun i => (seq i).1) := strictMono_nat_of_lt_succ
    fun i => (hv (f i) (seq i).1 (seq i).2).1
  have same (i j k : ℕ) (h : i ≤ j) (hk : k ≤ (seq i).1) :
      (seq i).2 k = (seq j).2 k := by
    induction j, h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans ((hv (f j) (seq j).1 (seq j).2).2.1 _ (hk.trans (hs.monotone h)))
  refine ⟨fun k => (seq k).2 k,fun C E z => ?_⟩
  obtain ⟨i,hi⟩ := hf (C,E,z)
  have he := (hv (f i) (seq i).1 (seq i).2).2.2 (fun k => (seq k).2 k)
  suffices hh : (f i).1.Valid (f i).2.1 (f i).2.2 (fun k => (seq k).2 k) by
    rwa [hi] at hh
  apply he
  intro k hk
  change (seq (i+1)).2 k = (seq k).2 k
  rcases le_total (i+1) k with h|h
  · exact same _ _ _ h hk
  exact (same _ _ _ h (hs.id_le k)).symm

lemma Rich.split {u : Bits} (h : Rich u) (C : Span) (E F : Finset Plane) (z : Plane) :
    ∃ x : Plane, (∀ v ∈ E, 4 < gcd (C.k • x + v) ∧
      (u (gcd (C.k • x + v)) = true ↔ C.A v = z)) ∧
      (∀ w ∈ F, 4 < gcd (C.A x + w) ∧
      (u (gcd (C.A x + w)) = true ↔ C.k • w = z)) := by
  obtain ⟨x,hx⟩ := h C ((E.image (fun v => (false,v))) ∪ F.image (fun v => (true,v))) z
  refine ⟨x,fun v hv => ?_,fun w hw => ?_⟩
  · exact hx (false,v) (mem_union_left _ (mem_image_of_mem _ hv))
  exact hx (true,w) (mem_union_right _ (mem_image_of_mem _ hw))

end FiniteResidual.Shift
