module

public import Proofs.Faces

@[expose] public section
open Matrix
namespace JSJLocal.Minors
variable {F I : Type*} [Fintype F] [DecidableEq F] {n P J : ℕ}

theorem positive_total (l : J < P) (j0 : J ≠ 0)
    (B : Matrix I F ℤ) (h : Boundary P J B) (i : I) : 0 < ∑ f, B i f := by
  obtain ⟨a,b,hb,e⟩ := h
  have one (u : F) : ∑ f, dot (some u) f = 1 := by simp [dot]
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_pos'
  · intro j _
    rw [Finset.sum_sub_distrib,one]
    cases b i j with
    | none => simp [dot]
    | some => rw [one]; simp
  · let j : Fin P := ⟨J,l⟩
    refine ⟨j,Finset.mem_univ _,?_⟩
    have ne : b i j = none := by
      have q := hb i j j0
      cases g : b i j with
      | none => rfl
      | some x => simp [g,j] at q
    rw [Finset.sum_sub_distrib,one,ne]
    simp [dot]

variable [Fintype I]

def feasible (B : Matrix I F ℤ) (J n : ℕ) :=
  ∃ (s : Fin n → I) (c : F → Option (Fin n)), Good J c ∧ (minor B s c).det ≠ 0

omit [DecidableEq F] in
theorem feasible_size {B : Matrix I F ℤ} (h : feasible B J n) : n ≤ Fintype.card I := by
  obtain ⟨s,c,_,ne⟩ := h
  have h' : Function.Injective s := by
    intro i j e
    by_contra v
    apply ne
    exact det_zero_of_row_eq v (by ext k; simp [minor,e])
  simpa using Fintype.card_le_of_injective s h'

theorem maximal [Nonempty I] (l : J < P) (B : Matrix I F ℤ) (h : Boundary P J B) :
    ∃ (n : ℕ) (s : Fin n → I) (c : F → Option (Fin n)),
      Good J c ∧ (minor B s c).det ≠ 0 ∧ n ≤ Fintype.card I ∧ ¬ feasible B J (n+1) := by
  classical
  have ex : ∃ n, feasible B J n := by
    by_cases v : J = 0
    · exact ⟨0,Fin.elim0,fun _ => none,.inl v,by simp⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨1,fun _ => i,fun _ => some 0,.inr (by simp),?_⟩
    rw [det_fin_one]
    simpa [minor,mul_apply,paint,dot] using (positive_total l v B h i).ne'
  let u := (Finset.range (Fintype.card I+1)).filter (feasible B J)
  have incl (k : ℕ) (e : feasible B J k) : k ∈ u :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (feasible_size e)),e⟩
  have nu : u.Nonempty := by obtain ⟨k,g⟩ := ex; exact ⟨k,incl k g⟩
  obtain ⟨n,hg,mx⟩ := u.exists_max_image id nu
  have e := (Finset.mem_filter.mp hg).2
  have le := feasible_size e
  obtain ⟨s,c,g,nz⟩ := e
  exact ⟨n,s,c,g,nz,le,fun e => Nat.not_succ_le_self n (mx (n+1) (incl _ e))⟩

end JSJLocal.Minors
