module

public import Proofs.Family

/-! The binary method supplies admissibility, including for star chains. -/
@[expose] public section
namespace AdditionDefects

variable {s : Bool} {n : ℕ}

theorem binary_method (s : Bool) (hn : 0 < n) :
    length s n + 1 ≤ Nat.log 2 n + (Nat.digits 2 n).sum := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · subst n
      have hr : Reaches s 1 0 := ⟨fun _ => 1,⟨rfl,by simp⟩,rfl⟩
      simp [Nat.eq_zero_of_le_zero hr.le]
    let m := n / 2
    have hm : 0 < m := by unfold m; omega
    have lo := ih m (by unfold m; omega) hm
    have hr : Reaches s (2*m) (length s m + 1) := by
      simpa using (minimal s hm).doubles 1
    have he : n = 2*m ∨ n = 2*m+1 := by unfold m; omega
    rcases he with he | he
    · have hlog : Nat.log 2 (2*m) = Nat.log 2 m + 1 :=
        Nat.log_two_bit (b:=false) hm.ne'
      rw [he,hlog,Nat.digits_base_mul (by decide) hm,List.sum_cons]
      have := hr.le
      omega
    · have hlog : Nat.log 2 (2*m+1) = Nat.log 2 m + 1 :=
        Nat.log_two_bit (b:=true) hm.ne'
      obtain ⟨a,ha,hae⟩ := hr
      obtain ⟨b,hb,_,hbe⟩ := ha.append (le_refl _) (Nat.zero_le _) (fun _ => rfl)
      have hr' : Reaches s n (length s m+1+1) := ⟨b,hb,by rw [hbe,ha.1,hae,← he]⟩
      have hd := Nat.digits_add 2 (by decide) 1 m (by decide) (Or.inl one_ne_zero)
      rw [add_comm 1] at hd
      have d := hr'.le
      rw [he] at d ⊢
      rw [hlog,hd,List.sum_cons]
      omega

theorem admissible_result (s : Bool) : Admissible (length s) := by
  intro n hn
  have hr := minimal s hn
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,ha,he⟩ := hr
    refine ⟨a,⟨ha.1,?_⟩,he⟩
    intro i hi
    obtain ⟨j,hj,k,hk,_,e⟩ := ha.2 i hi
    exact ⟨j,hj,k,hk,by simp,e⟩
  · simpa using (hr.doubles 1).le
  · have := binary_method s hn
    omega

end AdditionDefects
