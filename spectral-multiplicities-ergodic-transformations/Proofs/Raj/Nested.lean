module
public import Proofs.Raj.Stage

@[expose] public noncomputable section
namespace SpectralMultiplicity.Raj
open Function Finset Filter
open scoped Classical

open MeasureTheory Measure Metric AddCircle
open scoped ENNReal NNReal Topology

abbrev Test (L : AddSubgroup Torus) :=
  Σ k : ℕ, {p : (Fin k → ℤ) × Fin k // p.1 p.2 ≠ 0} × L × ℕ

variable {L : AddSubgroup Torus}
def err (m : ℕ) : ℝ := 1/((m:ℝ)+1)
lemma epos (m : ℕ) : 0 < err m := by unfold err; positivity
lemma less (m : ℕ) : err (m+1) < err m :=
  one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)

def Pass (A : Test L) (K : Set Torus) := Clear A.2.1.val.1 A.2.2.1.val (err A.2.2.2) K

lemma nest (u : ℕ → Test L) :
    ∃ S : ℕ → Stage, Antitone (fun i => (S i).K) ∧ (∀ i, Pass (u i) (S (i+1)).K) ∧
      ∀ i j, i ≤ j → ∀ n, ‖coeff (S j).μ n‖ ≤ ‖coeff (S i).μ n‖ + 2 * err i := by
  have step (i : ℕ) (s : Stage) :
      ∃ s' : Stage, s'.K ⊆ s.K ∧ Pass (u i) s'.K ∧
        ∀ n, ‖coeff s'.μ n‖ ≤ ‖coeff s.μ n‖ + 2*(err i - err (i+1)) :=
    advance s _ _ (u i).2.1.property _ (epos _) (sub_pos.mpr (less i))
  let S : ℕ → Stage := Nat.rec init fun i s => (step i s).choose
  have aux (i : ℕ) : (S (i+1)).K ⊆ (S i).K ∧ Pass (u i) (S (i+1)).K ∧
      ∀ n, ‖coeff (S (i+1)).μ n‖ ≤ ‖coeff (S i).μ n‖ + 2*(err i - err (i+1)) :=
    (step i (S i)).choose_spec
  refine ⟨S,antitone_nat_of_succ_le (fun i => (aux i).1),fun i => (aux i).2.1,?_⟩
  intro i j hij n
  have anti := antitone_nat_of_succ_le (f:=fun i => ‖coeff (S i).μ n‖ + 2*err i)
    (fun i => by linarith [(aux i).2.2 n])
  linarith [anti hij,epos j]

end SpectralMultiplicity.Raj
