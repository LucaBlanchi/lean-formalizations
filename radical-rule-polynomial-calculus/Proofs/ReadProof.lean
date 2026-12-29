module
public import Proofs.ReadAxiom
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
variable {M : Type} [DecidableEq M] [Fintype M]
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ
local notation "Y" => MvPolynomial M K
local notation "Family₁" => M → ℕ → Vec (J × T) K
variable (a : M → K) (D : ℕ) (p : M → ℕ → Vec (J × T) K)
open Function

variable {F : Set (MvPolynomial M K)}
theorem read_proof (room : Enough K J T D) (h : ∀ i, Good D 0 (p i))
    (P : R) (der : Derives (withBool J T a F) false D P) :
    Derives F false (D/t) (project a D p P) := by
  induction der generalizing p with
  | @input P hf hd =>
    rcases hf with ⟨G,hG,rfl⟩|⟨x,rfl⟩
    · have hp : 0 < L := by
        have := room.long
        unfold Long at this
        split at this <;> omega
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp hp
      rw [exact_degree a j room.pos] at hd
      rw [read_subst a D p h room.pos G hd]
      exact (Derives.input hG ((Nat.le_div_iff_mul_le room.pos).mpr hd)).scale _
    · rw [project_bool];exact .zero
  | zero => rw [map_zero]; exact .zero
  | add _ _ u v => rw [map_add]; exact (u p h).add (v p h)
  | scale c _ u => rw [map_smul];exact (u p h).scale _
  | root he => cases he
  | @var P x _ hd ih =>
    rcases x with ⟨i,x⟩
    by_cases hz : P = 0
    · rw [hz,zero_mul,map_zero]; exact .zero
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hd
    obtain ⟨f,g,hf,hg,hgi,eq⟩ := project_insert a D p room h i x P hd
    rw [eq]
    apply (ih f hf).add
    by_cases hn : project a D g P = 0
    · rw [hn,zero_mul]; exact .zero
    exact (ih g hg).times _ ((Nat.add_le_add_left ((totalDegree_sub_C_le ..).trans
      (totalDegree_X _).le) _).trans (project_budget a D g hg room.pos i hgi P hd hn))

theorem transfer (room : Enough K J T D) (P : Y) (hd : P.totalDegree ≤ D/t) :
    Derives F false (D/t) P ↔ Derives (withBool J T a F) false D (substBlocks J T a P) := by
  refine ⟨forward a D room.pos P,fun der => ?_⟩
  obtain ⟨u,hu,e⟩ := tower room (base _ _) (by
    intro I _
    apply sum_eq_zero
    intro j _
    have ne : I ∪ row T j ≠ ∅ := by
      have h := card_le_card (subset_union_right (s₁ := I) (s₂ := row T j))
      rw [row_card] at h
      exact card_pos.mp (room.pos.trans_le h) |>.ne_empty
    simp [base,ne])
  have ok := read_proof a D (fun _ => u) room (fun _ => hu) _ der
  rw [read_subst a D _ (fun _ => hu) room.pos P ((Nat.le_div_iff_mul_le room.pos).mp hd)] at ok
  simpa [e,base] using ok

end RadicalPC.Substitution
