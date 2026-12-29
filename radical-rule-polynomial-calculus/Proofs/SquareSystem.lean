module
public import Proofs.Threshold
@[expose] public section
noncomputable section
namespace RadicalPC.Substitution
open Finset MvPolynomial
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
variable {D w : ℕ}
local notation "Vec₁" => Vec (J × T) K
local notation "Seq₁" => ℕ → Vec (J × T) K

def squareSystem (K : Type) [Field K] (m : ℕ) : Set (MvPolynomial (Fin m) K) :=
  {P | (∃ i, P = X i ^ 2) ∨ P = (∑ i, X i) - 1}

theorem square_lower {m : ℕ} (hm : 2*D ≤ m+1) (hd : 1 ≤ D) (hs : Safe K D) :
    ¬Derives (squareSystem K m) false D 1 := by
  intro h
  by_cases sm : D = 1
  · have hm' : 0 < m := by omega
    let i : Fin m := ⟨0,hm'⟩
    have e := sound h (fun j => if i = j then 1 else 0) (by
      intro P hp dp
      rcases hp with ⟨j,rfl⟩|rfl
      · rw [deg_square,totalDegree_X] at dp; omega
      simp [map_sum])
    simp at e
  have room : Room K (Fin (2*D)) Unit D := by
    constructor
    · simp
    · simpa
    · simp [Long]; omega
    · simpa
  have h1 := forward (J := Fin (2*D)) (T := Unit) (fun _ : Fin m => (0:K)) D
    (by simp) 1 (F := squareSystem K m) (by simpa using h)
  rw [map_one] at h1
  have he : withBool (Fin (2*D)) Unit (fun _ : Fin m => (0:K)) (squareSystem K m) =
      family K (Fin m) (Fin (2*D)) Unit := by
    ext P
    constructor
    · rintro (⟨Q,hQ,rfl⟩|⟨i,rfl⟩)
      · rcases hQ with ⟨i,rfl⟩|rfl
        · exact .inr (.inl ⟨i,by simp [map_pow,subst_X]⟩)
        exact .inr (.inr (by simp [map_sum,subst_X]))
      exact .inl ⟨i,rfl⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩|rfl)
    · exact .inr ⟨i,rfl⟩
    · exact .inl ⟨_,.inl ⟨i,rfl⟩,by simp [map_pow,subst_X]⟩
    exact .inl ⟨_,.inr rfl,by simp [map_sum,subst_X]⟩
  rw [he] at h1
  exact lower room (by simp;omega) (by simpa) h1

theorem square_exact [CharZero K] (m : ℕ) (hm : 2 ≤ m) :
    Derives (squareSystem K m) false D 1 ↔ (m+1)/2+1 ≤ D := by
  constructor
  · intro h
    by_contra! hD
    exact square_lower (D := (m+1)/2) (by omega) (by omega)
      (fun _ hn _ => Nat.cast_ne_zero.mpr hn.ne') (monotone h (by omega))
  intro h
  have lin (i : Fin m) : (X i : MvPolynomial (Fin m) K).totalDegree ≤ 1 := (totalDegree_X i).le
  have sqr (i : Fin m) : Derives (squareSystem K m) false D (X i^2) := by
    refine .input (.inl ⟨i,rfl⟩) ?_
    rw [deg_square,totalDegree_X];omega
  refine pair_refutation X lin sqr _ univ 1 card_univ (by simp;omega) ?_
  refine .input (.inr (by simp [diff])) ?_
  exact (diff_degree X lin _ _).trans (by simp;omega)

end RadicalPC.Substitution
