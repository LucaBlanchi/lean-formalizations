module

public import Proofs.Labels

@[expose] public noncomputable section

namespace PadicBetti

open Classical

variable {p : ℕ} [hp : Fact p.Prime] {A : ℕ → ℕ} {S : Set ℕ}

def Outcome (p : ℕ) [Fact p.Prime] (S : Set ℕ) (z : ℤ) (x : ℕ → ℤ_[p]) : Prop :=
  (∀ q, GoodChar p q → q ∈ S → ∃ n : ℤ, x q = (n : ℤ_[p])) ∧
  ((0 ∈ S ∨ S.Finite) → ∀ q, GoodChar p q → q ∈ S → x q = (z : ℤ_[p])) ∧
  AlgebraicIndependent ℚ (fun q : Outside p S => (x q.val : ℚ_[p]))

theorem choose_offset (hA : Sparse A) {c : ℤ} (hc : c ≠ 0) (z : ℤ) :
    ∃ B : ℤ_[p], Outcome p S z
      (fun q => B + digits p hA.1 c (fun i => q ∈ labels p S i)) := by
  let X := fun q : ℕ => digits p hA.1 c (fun i => primary i = q)
  let Y := fun q : ℕ => digits p hA.1 c (fun i => q ∈ labels p S i)
  have hX : AlgebraicIndependent ℚ (fun q : Outside p S => (X q.val : ℚ_[p])) :=
    Lacunary.independence hA hc primary_visits
  have hY (q : Outside p S) (h : q.val ≠ 0) : Y q.val = X q.val := by
    have e : (fun i => q.val ∈ labels p S i) = (fun i => primary i = q.val) :=
      funext fun i => propext (outsider_labels (q.property.1.resolve_left h) q.property.2 i)
    unfold X Y
    rw [e]
  by_cases h0 : 0 ∈ S
  · have hs (q : ℕ) (h : q ∈ S) : Y q = 0 := digits_zero _ _ (labels_empty h h0)
    refine ⟨z,fun q _ h => ⟨z,add_eq_left.mpr (hs q h)⟩,
      fun _ q _ h => add_eq_left.mpr (hs q h),?_⟩
    have e : (fun q : Outside p S => (((z : ℤ_[p]) + Y q.val : ℤ_[p]) : ℚ_[p])) =
        (fun q : Outside p S => (z : ℚ_[p]) + (X q.val : ℚ_[p])) := by
      funext q
      rw [hY q (fun h => q.property.2 (h ▸ h0))]
      rfl
    exact e.symm ▸ independent_translate hX z
  · let o : Outside p S := ⟨0,Or.inl rfl,h0⟩
    have eq (q : Outside p S) : Y q.val = if q = o then 0 else X q.val := by
      split
      · next h => subst q; exact digits_zero _ _ labels_zero
      · next h => exact hY q (fun e => h (Subtype.ext e))
    refine ⟨(z : ℤ_[p]) - X 0,?_,?_,?_⟩
    · intro q hq h
      have hh := hq.resolve_left (fun e => h0 (e ▸ h))
      obtain ⟨a, ha⟩ := finite_difference (p := p) hA.1 c q
        (fun i hi => insider_labels hh h h0 i (.inr hi))
      refine ⟨z+a, ?_⟩
      change (z : ℤ_[p]) - X 0 + Y q = _
      rw [Int.cast_add,← ha]
      unfold X Y
      abel
    · intro hf q hq h
      have hh := hq.resolve_left (fun e => h0 (e ▸ h))
      have e : Y q = X 0 := by
        have hf' : (fun i => q ∈ labels p S i) = (fun i => primary i = 0) :=
          funext fun i => propext (insider_labels hh h h0 i (.inl (hf.resolve_left h0)))
        unfold Y X
        rw [hf']
      exact (congrArg (fun y => (z : ℤ_[p]) - X 0 + y) e).trans (sub_add_cancel ..)
    · have e : (fun q : Outside p S => (((z : ℤ_[p]) - X 0 + Y q.val : ℤ_[p]) : ℚ_[p])) =
          (fun q : Outside p S => (z : ℚ_[p]) - (X o.val : ℚ_[p]) +
            if q = o then 0 else (X q.val : ℚ_[p])) := by
        funext q
        rw [eq]
        split <;> rfl
      exact e.symm ▸ independent_shift hX z o

theorem prescribe (S : Set ℕ) (z : ℤ) (s b D : ℕ) (hD : 0 < D) (c : ℤ) (hc : c ≠ 0) :
    ∃ (m : ℕ → ℕ) (w u v B : ℤ_[p]) (hm : Fast m),
      Program s (labels p S) m w u v ∧
      Outcome p S z (fun q => B + digits p (fast_sparse hm b D hD).1 c
        (fun i => Accepts w u v q (m i))) := by
  obtain ⟨m,w,u,v,hP⟩ := realize_schedule s (labels p S) labels_good
  have hm := hP.1
  obtain ⟨B,hB⟩ := choose_offset (S := S) (p := p) (fast_sparse hm b D hD) hc z
  refine ⟨m,w,u,v,B,hm,hP,?_⟩
  have e (q : ℕ) (hq : GoodChar p q) :
      (fun i => Accepts w u v q (m i)) = (fun i => q ∈ labels p S i) := by
    funext i
    apply propext
    have hi : 0 < m i := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hP.2.1)
      ((fast_mono hm).monotone (Nat.zero_le i))
    rw [hP.2.2.2.2.2 q _ hq hi]
    exact ⟨fun ⟨j,hj,h⟩ => (fast_mono hm).injective hj ▸ h,fun h => ⟨i,rfl,h⟩⟩
  refine ⟨fun q hq h => ?_,fun hf q hq h => ?_,?_⟩
  · dsimp only; rw [e q hq]; exact hB.1 q hq h
  · dsimp only; rw [e q hq]; exact hB.2.1 hf q hq h
  · convert hB.2.2 using 1
    funext q
    dsimp only; rw [e q.val q.property.1]

end PadicBetti
