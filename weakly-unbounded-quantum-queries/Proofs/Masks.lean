module

public import Proofs.Schur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Free entries remain independent even after conditioning on all required labels. -/
@[expose] public section
noncomputable section
namespace WeakQueries
open Finset
open scoped Classical

variable {V A I : Type} [Fintype I] [Fintype V] {q m : ℕ}

def masks (I V : Type) [Fintype I] [Fintype V] := (dots V).array I

omit [Fintype I] in
theorem thin_step {s t : Mask I V} {v : V} (hs : thin q s)
    (ht : ∀ i j, j ≠ v → t i j = 0) : thin (q+1) (t+s) := by
  intro i
  refine le_trans (card_le_card ?_) ((card_insert_le v _).trans (Nat.succ_le_succ (hs i)))
  intro j hj
  by_cases h : j=v
  · exact mem_insert.mpr (.inl h)
  exact mem_insert.mpr (.inr (by simpa only [mem_filter,Pi.add_apply,ht _ _ h,zero_add] using hj))

theorem toggle_dot (z : I → V) (b : Mask I V) :
    (masks I V).dot (toggle z) b = ∑ i, b i (z i) := by
  change (∑ i, (dots V).dot (Pi.single (z i) 1) (b i)) = _
  exact sum_congr rfl fun i _ => by rw [dots,bitForm.single];simp [bitForm]

namespace Form

variable [AddCommGroup V] (L : Form V) (e : Tables m × V ↪ A)

def freeInput (a : Blocks m → V) (b : Mask (Blocks m) V) : Cube A :=
  Function.extend e (fun p => if p.1.1 then b p.1.2 p.2 else L.dot (a p.1.2) p.2) (fun _ => 0)

omit [Fintype V] in
theorem required_input (a : Blocks m → V) (b : Mask (Blocks m) V) :
    L.labels (required e) (L.freeInput e a b) a := by
  intro i x
  unfold freeInput required
  rw [e.injective.extend_apply]
  rfl

omit [Fintype V] in
theorem optional_input (a : Blocks m → V) (b : Mask (Blocks m) V) (i : Blocks m) (x : V) :
    L.freeInput e a b (optional e i x) = b i x := by
  unfold freeInput optional
  rw [e.injective.extend_apply]
  rfl

theorem free_restricted (a : Blocks m → V) (b : Mask (Blocks m) V) :
    L.freeFn e (L.freeInput e a b) =
    L.cross a + (masks (Blocks m) V).dot (toggle (prefixes a)) b := by
  rw [L.freeAnswer e a _ (L.required_input e a b),freeScore,toggle_dot]
  simp only [optional_input]

theorem address_mask (p : Option A) :
    ∃ (v : V) (s : Mask (Blocks m) V), (∀ i j, j ≠ v → s i j = 0) ∧
      ∀ a b, address (L.freeInput e a b) p =
        sign ((masks (Blocks m) V).dot s b)*address (L.freeInput e a 0) p := by
  cases p with
  | none => exact ⟨0,0,by simp,by simp [address]⟩
  | some i =>
    by_cases h : ∃ t, e t = i
    · obtain ⟨⟨⟨u,j⟩,x⟩,rfl⟩ := h
      cases u
      · refine ⟨0,0,by simp,fun a b => ?_⟩
        simp [address,freeInput,e.injective.extend_apply]
      refine ⟨x,Pi.single j (Pi.single x 1),?_,fun a b => ?_⟩
      · intro l k hk
        by_cases h : l=j
        · simp [h,Pi.single_eq_of_ne hk]
        simp [Pi.single_eq_of_ne h]
      simp only [address,masks,Form.single,dots,bitForm.single]
      simp [freeInput,e.injective.extend_apply,bitForm]
    exact ⟨0,0,by simp,by simp [address,freeInput,Function.extend,h]⟩

theorem path_mask (p : Path A q) :
    ∃ s : Mask (Blocks m) V, thin q s ∧
      ∀ a b, phase p (L.freeInput e a b) =
        sign ((masks (Blocks m) V).dot s b)*phase p (L.freeInput e a 0) := by
  induction q with
  | zero => exact ⟨0,by simp [thin],by simp [phase]⟩
  | succ q ih =>
    obtain ⟨s,hs,he⟩ := ih (fun i => p i.succ)
    obtain ⟨v,t,ht,hv⟩ := L.address_mask e (p 0)
    refine ⟨t+s,thin_step hs ht,fun a b => ?_⟩
    rw [phase_split,hv,he,Form.add,sign_add,phase_split (L.freeInput e a 0) p,mul_mul_mul_comm]

end Form
end WeakQueries
