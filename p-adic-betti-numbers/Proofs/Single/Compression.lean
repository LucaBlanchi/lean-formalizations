module

public import Proofs.Single.Weights

public import Proofs.Single.Pairing

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical Module Covers Finset
variable {Q K X I D T : Type} [Group Q] [Field K] [Fintype Q] [Group D]

variable (P : Panel Q X I) (ρ : T → D) (keep : I → Prop) (f : D × Q → K)

variable (S : Set (Expr X T)) [Fintype X] [Fintype I]

variable [Fintype D] [Fintype T] [Fintype S] [NeZero (Nat.card Q : K)]

theorem column_codim (hρ : Function.Surjective (FreeGroup.lift ρ)) (K : Type) [Field K]
    [NeZero (Nat.card Q : K)] :
    finrank K (action K (mark ρ keep) (check P S)).range +
      finrank K (pack P ρ keep S K).range = Fintype.card (D × Q) := by
  apply orth_rank
  intro f
  rw [← decode,← check_iff _ _ _ _ _ hρ,test]
  exact ⟨fun h i => funext fun ⟨d,q⟩ => congrFun (h i d) q,
    fun h i d => funext fun q => congrFun (h i) (d,q)⟩

variable {p r : ℕ} [hp : Fact p.Prime]

def factor (p r : ℕ) := (p-1)*p^(2*r+1)

theorem encoded (u : ℕ) (hu : u < p^(2*r+1)) :
    ∃ k : Digits p r → Prop, ∀ (X K D T : Type) [Fintype X] [Field K] [Group D]
      [Fintype D] [Fintype T] [NeZero (Nat.card (Aux p r) : K)]
      (b : X ↪ Fin (p^(r+1))) (S : Set (Expr X T)) [Fintype S] (ρ : T → D),
      Function.Surjective (FreeGroup.lift ρ) →
      finrank K (action K (mark ρ k) (check (device b) S)).range +
        (factor p r * finrank K (Expr.sol S (Expr.trans K ρ)) + (1 + (p-1)*u)) =
          Fintype.card (D × Aux p r) := by
  obtain ⟨k,hk⟩ := digits hp.out.one_lt u hu
  refine ⟨k,?_⟩
  intro X K D T _ _ _ _ _ _ b S _ ρ hρ
  have hc := column_codim (device b) ρ k S hρ K
  rw [weight] at hc
  have ht : finrank K ((device b).Cell K) = factor p r := by
    rw [Panel.Cell,Slice.rank]
    exact high_index (by omega)
  have he (i : Digits p r) : finrank K ((device b).Bit K (some i)) = (p-1)*p^i.1.val := by
    rw [Panel.Bit,Panel.aux,Slice.rank]
    exact low_index i.1.isLt i.2.val
  simp only [ht, he] at hc
  unfold mass at hk
  rw [hk] at hc
  exact hc

end PadicBetti.Single
