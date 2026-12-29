module

public import Proofs.LayerAdversary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The harmonic generators span the full label space. -/
@[expose] public section
noncomputable section
namespace DirectProduct.Layers
open Finset
open scoped Classical

variable {n h j b : ℕ} {z : ℝ} {S T : Finset (Fin n)} {g f : Vec (Label n h)} {B : End (Label n h)} {i : Fin n}


theorem unique_label (hh : 2*h<n) : Function.Injective (code (n:=n) (h:=h)) := by
  intro x y he
  have hc : #(x.2.val ∪ y.2.val) < n := by
    exact (card_union_le _ _).trans_lt (by rw [x.2.property,y.2.property];omega)
  obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show #(x.2.val ∪ y.2.val) < #(univ : Finset (Fin n)) by simpa)
  have he' : x.1 = y.1 := by
    simp only [mem_union,not_or] at hi
    simpa [code,hi.1,hi.2] using congrFun he i
  apply Prod.ext he'
  apply Subtype.ext;ext k
  have h := congrFun he k
  by_cases a : k ∈ x.2.val <;> by_cases c : k ∈ y.2.val <;>
    cases hy : y.1 <;> simp [code,he',hy,a,c] at h ⊢

def selector (x : Label n h) (S : Finset (Fin n)) : Vec (Label n h) :=
  fun y => if ∀ i ∈ S, code y i = code x i then 1 else 0

theorem select_mem (hn : b+2*h=n) (hb : 0 < b) (hB : Acts b z B)
    (x : Label n h) (S : Finset (Fin n)) : selector x S ∈ W b z := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show selector x ∅ = 1 by ext;simp [selector]]
    exact (Face.start.inside _ _).1
  | @insert i S _ ih =>
    have he : selector x (insert i S) = (2:ℝ)⁻¹ •
        (selector x S + (phase (code x) (some i)) • oracle i (selector x S)) := by
      ext y
      rw [←switch]
      cases a : code x i <;> cases c : code y i <;>
        simp [selector,phase,toggle,a,c] <;> split_ifs <;> norm_num
    rw [he]
    exact (W b z).smul_mem _ ((W b z).add_mem ih
      ((W b z).smul_mem _ (close_oracle hn hb i hB _ ih)))

theorem full (hn : b+2*h=n) (hb : 0 < b) (hB : Acts b z B) (v : Vec (Label n h)) :
    v ∈ W b z := by
  have he (x y : Label n h) : selector x univ y = if y=x then 1 else 0 := by
    have e : (∀ i ∈ (univ : Finset (Fin n)),code y i = code x i) ↔ y=x :=
      ⟨fun h => unique_label (by omega) (funext fun i => h i (mem_univ i)),fun h => by simp [h]⟩
    rw [selector,if_congr e rfl rfl]
  have hv : ∑ x,v x • selector x univ = v := by ext y;simp [Finset.sum_apply,he]
  rw [←hv]
  exact (W b z).sum_mem fun x _ => (W b z).smul_mem _ (select_mem hn hb hB x _)

end DirectProduct.Layers
