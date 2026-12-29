module
public import Proofs.Calculus

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K A : Type} [Field K] [DecidableEq A]

def Safe (K : Type) [Field K] (b : ℕ) :=
  ∀ n : ℕ, 0 < n → n ≤ b → (n : K) ≠ 0

theorem Safe.mono {a b : ℕ} (h : Safe K b) (hle : a ≤ b) : Safe K a :=
  fun n hn hu => h n hn (hu.trans hle)

theorem exchange (f : Finset A → K) (S : Finset A) {a : A} (ha : a ∉ S) :
    (∑ i ∈ insert a S, f ((insert a S).erase i)) =
    f S + ∑ i ∈ S, f (insert a (S.erase i)) := by
  rw [sum_insert ha,erase_insert ha]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [erase_insert_of_ne (show a ≠ i by rintro rfl; contradiction)]

/-- Injectivity of the up operator, including fields of sufficiently large characteristic. -/
theorem incidence (k : ℕ) (E : Finset A) (f : Finset A → K) (safe : Safe K (k+1))
    (hE : 2*k + 1 ≤ E.card)
    (h : ∀ J : Finset A, J ⊆ E → J.card = k+1 → (∑ j ∈ J, f (J.erase j)) = 0)
    (I : Finset A) (hi : I ⊆ E) (hk : I.card = k) : f I = 0 := by
  induction k generalizing E f I with
  | zero =>
    obtain ⟨a,ha⟩ := card_pos.mp hE
    simpa [card_eq_zero.mp hk] using h {a} (by simpa) (by simp)
  | succ k ih =>
    obtain ⟨a,ha,hai⟩ := exists_mem_notMem_of_card_lt_card
      (show I.card < E.card by omega)
    have same (b : A) (hb : b ∈ I) : f (insert a (I.erase b)) = f I := by
      have ab : a ≠ b := by rintro rfl; contradiction
      let F := (E.erase a).erase b
      let g (J : Finset A) := f (insert a J) - f (insert b J)
      have dim : 2*k+1 ≤ F.card := by
        unfold F
        rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hi hb⟩),card_erase_of_mem ha]
        omega
      have eq (J : Finset A) (hj : J ⊆ F) (size : J.card = k+1) :
          (∑ i ∈ J, g (J.erase i)) = 0 := by
        have sub : J ⊆ E := hj.trans ((erase_subset _ _).trans (erase_subset _ _))
        have aa := h (insert a J) (insert_subset ha sub)
          (by rw [card_insert_of_notMem (fun m => (mem_erase.mp (mem_erase.mp (hj m)).2).1 rfl),size])
        have bb := h (insert b J) (insert_subset (hi hb) sub)
          (by rw [card_insert_of_notMem (fun m => (mem_erase.mp (hj m)).1 rfl),size])
        rw [exchange f J (fun m => (mem_erase.mp (mem_erase.mp (hj m)).2).1 rfl)] at aa
        rw [exchange f J (fun m => (mem_erase.mp (hj m)).1 rfl)] at bb
        unfold g
        rw [sum_sub_distrib,sub_eq_zero]
        exact add_left_cancel (aa.trans bb.symm)
      have sub : I.erase b ⊆ F := by
        intro j hj
        obtain ⟨nj,mj⟩ := mem_erase.mp hj
        exact mem_erase.mpr ⟨nj,mem_erase.mpr ⟨by rintro rfl; contradiction,hi mj⟩⟩
      have gg := ih F g (safe.mono (by omega)) dim eq (I.erase b) sub
        (by rw [card_erase_of_mem hb,hk]; omega)
      simpa only [g,insert_erase hb,sub_eq_zero] using gg
    have e := h (insert a I) (insert_subset ha hi) (by rw [card_insert_of_notMem hai,hk])
    rw [exchange f I hai,sum_congr rfl same,sum_const,nsmul_eq_mul,hk] at e
    apply (mul_eq_zero.mp (show ((k+1+1 : ℕ) : K) * f I = 0 from by
      rw [Nat.cast_add_one,add_mul,one_mul,add_comm]; exact e)).resolve_left
    exact safe _ (by omega) le_rfl

end RadicalPC
