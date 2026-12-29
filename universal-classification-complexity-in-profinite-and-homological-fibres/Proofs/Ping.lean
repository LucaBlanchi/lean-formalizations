module

public import Proofs.Letters

@[expose] public noncomputable section

namespace ProfiniteFibres.Line

variable {n : ℕ}

def Exterior (n : ℕ) (z : ℚ) :=
  0 ≤ z ∧ z < M n ∧ ∀ s : Slot n, 1 ≤ |z - mark s|

def Region (l : Letter n) (x : ℚ) :=
  match l.1 with
  | none => if l.2 then M n ≤ x else x < 0
  | some i => |x - mark (i,l.2)| ≤ 1

def Compatible (l : Letter n) (z x : ℚ) :=
  match l.1 with
  | none => if l.2 then 0 ≤ x else x < M n
  | some i => x = z ∨ 1 < |x - mark (i,!l.2)|

lemma compat_start {z : ℚ} (hz : Exterior n z) (l : Letter n) : Compatible l z z := by
  rcases l with ⟨_|i,u⟩
  · cases u <;> first | exact hz.1 | exact hz.2.1
  · exact Or.inl rfl

lemma apart {s t : Slot n} (h : s ≠ t) {x : ℚ} (hx : |x - mark s| ≤ 1) :
    1 < |x - mark t| := by
  rcases separated h with h | h <;> rw [lt_abs] <;> rw [abs_le] at hx <;>
    first | left; linarith | right; linarith

lemma compatible {l k : Letter n} {x : ℚ} (h : l.1 = k.1 → l.2 = k.2)
    (hx : Region k x) (z : ℚ) : Compatible l z x := by
  rcases k with ⟨_|j,v⟩ <;> rcases l with ⟨_|i,u⟩
  · have e : u = v := h rfl
    subst v
    have := M_pos n
    cases u <;> simp [Region,Compatible] at hx ⊢ <;> linarith
  · right
    have hb := mark_bounds (i,!u)
    cases v <;> simp [Region,lt_abs] at hx ⊢ <;> first | left; linarith | right; linarith
  · have hb := mark_bounds (j,v)
    simp [Region,abs_le] at hx
    cases u <;> simp [Compatible] <;> linarith
  · right
    apply apart (s:=(j,v)) _ hx
    rintro e
    have h' := h (by simp [← (show j=i from congrArg Prod.fst e)])
    cases u <;> cases v <;> simp_all

lemma advance {l : Letter n} {z x : ℚ} (hz : Exterior n z) (hc : Compatible l z x) :
    ∃ y : ℚ, perm n (letter l) (some x) = some y ∧ Region l y ∧ y ≠ z := by
  rcases l with ⟨_|i,u⟩
  · obtain ⟨hz,hz',_⟩ := hz
    cases u
    · exact ⟨_,tr_inv x,show x - M n < 0 from sub_neg.mpr hc,by
        change x < M n at hc; linarith⟩
    · exact ⟨_,tr_apply x,show M n ≤ x + M n from le_add_of_nonneg_left hc,by
        change 0 ≤ x at hc; linarith⟩
  let s : Slot n := (i,u)
  change x = z ∨ 1 < |x - mark (opp s)| at hc
  have hh : 1 ≤ |x - mark (opp s)| := hc.elim (fun h => h.symm ▸ hz.2.2 _) le_of_lt
  have he : x ≠ mark (opp s) := by intro e; rw [e,sub_self,abs_zero] at hh; norm_num at hh
  refine ⟨_,side_apply s x he,?_,?_⟩
  · change |mark s - _ - mark s| ≤ 1
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_inv]
    exact inv_le_one_of_one_le₀ hh
  · intro e
    have hv : |z - mark s| = |x - mark (opp s)|⁻¹ := by
      conv => lhs; rw [← e,sub_right_comm,sub_self,zero_sub,abs_neg,abs_inv]
    have hl := hz.2.2 s
    rw [hv] at hl
    apply (not_lt.mpr hl)
    apply inv_lt_one_of_one_lt₀
    rcases hc with rfl|hc
    · exact apart (s:=s) (by cases u <;> simp [s,opp])
        (hv.le.trans (inv_le_one_of_one_le₀ hh))
    · exact hc

end ProfiniteFibres.Line
