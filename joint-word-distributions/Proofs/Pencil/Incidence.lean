module
public import Proofs.Pencil.Defect
@[expose] public section
noncomputable section
namespace WordTests.Pencil
open Classical Module
variable {K : Type} [Field K] {r : ℕ}

def evalLine (t : K) (z : Pair K r) := z.1 + t • z.2
def lineHit (t : K) (z : Pair K r) := ¬ Small (evalLine t z)
def missed (z : Pair K r) := ¬ Regular z ∧ ¬ ∃ t, lineHit t z
def twice (s t : K) (z : Pair K r) := s ≠ t ∧ lineHit s z ∧ lineHit t z

def shearPair (t : K) : Equiv.Perm (Pair K r) where
  toFun z := (evalLine t z,z.2)
  invFun z := (z.1-t • z.2,z.2)
  left_inv z := by simp [evalLine]
  right_inv z := by simp [evalLine]

def bothPairs (s t : K) (h : s ≠ t) : Equiv.Perm (Pair K r) where
  toFun z := (evalLine s z,evalLine t z)
  invFun z := let v := (s-t)⁻¹ • (z.1-z.2)
              (z.1-s • v,v)
  left_inv z := by
    have he : evalLine s z - evalLine t z = (s-t) • z.2 := by simp [evalLine,sub_smul]
    simp only [he,inv_smul_smul₀ (sub_ne_zero.mpr h)]
    simp [evalLine]
  right_inv z := by
    let v := (s-t)⁻¹ • (z.1-z.2)
    have he : s • v - t • v = z.1-z.2 := by
      rw [← sub_smul]; exact smul_inv_smul₀ (sub_ne_zero.mpr h) _
    change (z.1 - s • v + s • v,z.1 - s • v + t • v) = z
    rw [sub_add_cancel,show z.1 - s • v + t • v = z.1 - (s • v - t • v) by abel,he,sub_sub_cancel]

theorem lineHit_count [Finite K] (t : K) :
    num (lineHit t (r := r)) = defective K (Space K r) * Nat.card (Form K (Space K r)) := by
  let := Fintype.ofFinite (Form K (Space K r))
  rw [show lineHit (r := r) t = (fun z => ¬ Small ((shearPair t z).1)) from rfl,
    num_comp (shearPair t) (fun z => ¬ Small z.1)]
  simpa [defective,← sum_flag,flag,Nat.card_eq_fintype_card] using
    num_both (fun D : Form K (Space K r) => ¬ Small D) (fun _ : Form K (Space K r) => True)

theorem twice_count [Finite K] (s t : K) :
    num (twice s t (r := r)) ≤ defective K (Space K r)^2 := by
  by_cases h : s = t
  · subst t
    let := Fintype.ofFinite (Pair K r)
    simp [← sum_flag,twice,flag]
  have he : twice s t (r := r) = fun z => ¬ Small (bothPairs s t h z).1 ∧ ¬ Small (bothPairs s t h z).2 := by
    funext z; simp [twice,h,lineHit,bothPairs]
  rw [he,num_comp (bothPairs (r := r) s t h) (fun z => ¬ Small z.1 ∧ ¬ Small z.2),num_both (fun D : Form K (Space K r) => ¬ Small D) (fun D : Form K (Space K r) => ¬ Small D),sq]
  exact le_rfl

theorem point_count [Fintype K] (z : Pair K r) :
    (∑ t, flag (lineHit t z)) + flag (missed z) ≤
      flag (¬ Regular z) + ∑ s, ∑ t, flag (twice s t z) := by
  by_cases h : ∃ t, lineHit t z
  · obtain ⟨s,hs⟩ := h
    have hr : ¬ Regular z := fun e => hs (e.small s)
    have hm : ¬ missed z := fun e => e.2 ⟨s,hs⟩
    have he (t : K) : flag (lineHit t z) = (if t=s then 1 else 0) + flag (twice s t z) := by
      by_cases u : t = s
      · subst t; simp [flag,twice,hs]
      simp [flag,twice,u,Ne.symm u,hs]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [show flag (missed z) = 0 by simp [flag,hm],add_zero,show flag (¬Regular z) = 1 by simp [flag,hr]]
    exact Nat.add_le_add_left (Finset.single_le_sum (f := fun a => ∑ t, flag (twice a t z))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)) _
  have hn : ∀ t, ¬lineHit t z := not_exists.mp h
  simp [flag,missed,hn,twice]
  split_ifs <;> omega

end WordTests.Pencil
