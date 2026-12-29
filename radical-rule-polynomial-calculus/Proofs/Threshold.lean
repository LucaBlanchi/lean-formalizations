module
public import Proofs.ReadProof
public import Proofs.ShortProducts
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

theorem sharp_transfer [CharZero K] (hd : 2 ≤ D) (ht : 0 < t) (hl : 0 < L) (hL : ¬ Long D t L) :
    ¬ Derives ({X () + 1} : Set (MvPolynomial Unit K)) false (D/t) 1 ∧
    Derives (withBool J T (fun _ : Unit => (0:K)) {X () + 1}) false D 1 := by
  constructor
  · intro h
    have e := sound h (fun _ => -1) (by intro Q hQ _; obtain rfl := Set.mem_singleton_iff.mp hQ; simp)
    simp at e
  unfold Long at hL
  have fit : t ≤ D := by
    split at hL <;> omega
  let z (i : J) (k : T) : MvPolynomial (Unit × J × T) K := X ((),i,k)
  let F := withBool J T (fun _ : Unit => (0:K)) {X () + 1}
  have lin (i : J) (k : T) : (z i k).totalDegree ≤ 1 := (totalDegree_X _).le
  have boole (i : J) (k : T) : Derives F false D (z i k ^ 2 - z i k) := by
    refine .input (.inr ⟨((),i,k),rfl⟩) ((totalDegree_sub ..).trans ?_)
    rw [deg_square]
    have := lin i k
    omega
  have e : blockSum K J T () = ∑ i, ∏ k, z i k := by
    apply sum_congr rfl
    intro i _
    simpa [aeval_X_left,z] using (map_single_row (T := T)
      (X : _ → MvPolynomial (Unit × J × T) K) () i)
  have g : Derives F false D (blockSum K J T () + 1) := by
    refine .input (.inl ⟨X () + 1,rfl,?_⟩) ((totalDegree_add ..).trans
      (max_le ((block_bound _).trans fit) (by simp)))
    rw [map_add,map_one,subst_X,map_zero,zero_add]
  rw [e] at g
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp ht
  by_cases he : t = 1
  · have hh : ∀ b : T, b = k := by
      obtain ⟨w,hw⟩ := Fintype.card_eq_one_iff.mp he
      exact fun b => (hw b).trans (hw k).symm
    have u : (univ : Finset T) = {k} := by ext b; simp [hh b]
    simp only [u,prod_singleton] at g
    rw [ite_eq_left he] at hL
    refine short_linear (fun i => z i k) (fun i => lin i k) (fun i => boole i k)
      L univ 1 rfl (by rw [totalDegree_one];omega) 1 (by decide) ?_
    simpa [rel] using g
  rw [ite_eq_right he] at hL
  simpa [miss] using short_products z lin boole (by omega) g ∅ (fun _ => k)

end RadicalPC.Substitution
