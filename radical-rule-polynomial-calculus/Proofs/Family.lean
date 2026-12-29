module
public import Proofs.Variable

@[expose] public section
noncomputable section
namespace RadicalPC
open Finset
variable {K J T : Type} [Field K] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
local notation "t" => Fintype.card T
local notation "L" => Fintype.card J
open MvPolynomial
variable {M : Type} [DecidableEq M] [Fintype M] {D : ℕ}
local notation "R" => MvPolynomial (M × J × T) K
local notation "Expn" => (M × J × T) →₀ ℕ

def family (K M J T : Type) [Field K] [Fintype M] [Fintype J] [Fintype T] :
    Set (MvPolynomial (M × J × T) K) :=
  {P | (∃ x, P = X x ^ 2 - X x) ∨ (∃ i : M, P = (blockSum K J T i)^2) ∨
    P = (∑ i : M, blockSum K J T i) - 1}

theorem projected (room : Room K J T D) (fit : 2*t ≤ D)
    (many : 2*(D/t) ≤ Fintype.card M + 1) (P : R)
    (h : Derives (family K M J T) false D P) :
    ∀ p : M → Pair J T K, (∀ i, Valid D 0 (p i)) → Good (D/t) (proj p P) := by
  induction h with
  | input hf _ =>
    intro p hp
    rcases hf with ⟨x,rfl⟩|⟨i,rfl⟩|rfl
    · rw [proj_bool]; exact good_zero
    · rw [proj_square p hp i fit]; exact good_zero
    rw [proj_relation p hp room.fit]
    exact ⟨_,proj_base_below p hp room.pos room.fit,rfl⟩
  | zero => intro p _; rw [map_zero]; exact good_zero
  | add _ _ u v => intro p hp; rw [map_add]; exact (u p hp).add (v p hp)
  | scale c _ u => intro p hp; rw [map_smul]; exact (u p hp).smul c
  | @var P x _ hd u =>
    intro p hp
    by_cases hz : P = 0
    · simp [hz]; exact good_zero
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hd
    obtain ⟨i,x⟩ := x
    obtain ⟨a,b,ha,hb,hc,e⟩ := proj_variable p room hp i x P hd
    rw [e]
    exact (u a ha).add (Good.shift_mul room.safe many (u b hb) hc i)
  | root h => contradiction

theorem lower (room : Room K J T D) (fit : 2*t ≤ D)
    (many : 2*(D/t) ≤ Fintype.card M + 1) :
    ¬Derives (family K M J T) false D 1 := by
  intro h
  obtain ⟨p,hp,e⟩ := canonical room
  have hh := projected room fit many 1 h (fun _ => p) (fun _ => hp)
  rw [proj_one _ room.pos (fun _ => hp)] at hh
  exact not_good room.safe many (by simpa [e] using hh)

omit [DecidableEq M] [DecidableEq J] [DecidableEq T] in
theorem bool_family : Boolean (family K M J T) := fun x => Or.inl ⟨x,rfl⟩

omit [DecidableEq M] [DecidableEq J] [DecidableEq T] in
theorem radical_family (fit : 2*t ≤ D) : Derives (family K M J T) true D 1 := by
  classical
  have hs (i : M) : Derives (family K M J T) true D (blockSum K J T i) := by
    refine .root rfl (.input (.inr (.inl ⟨i,rfl⟩)) ?_)
    rw [deg_square]
    exact (Nat.mul_le_mul_left 2 (block_bound _)).trans fit
  have he : Derives (family K M J T) true D ((∑ i : M, blockSum K J T i)-1) := by
    refine .input (.inr (.inr rfl)) ((totalDegree_sub ..).trans (max_le ?_ ?_))
    · exact (totalDegree_finsetSum_le fun i _ => block_bound i).trans (by omega)
    simp
  simpa using (Derives.sum univ (blockSum K J T) (fun i _ => hs i)).sub he

end RadicalPC
